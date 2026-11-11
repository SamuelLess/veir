import Veir.Interpreter
import Veir.Input

/-!
  Tests for the models of `linalg.pack` and `linalg.unpack` (`Linalg.interpretPack`,
  `Linalg.interpretUnpack`): the layout of the packed tensor, the padding, the outer
  permutation, and the partial tile that `linalg.unpack` drops.
-/

open Veir
open Veir.Input

private def i32Val (n : Int) : RuntimeValue := .int 32 (.val (BitVec.ofInt 32 n))

private def tensorVal (shape : Array Nat) (elems : List Int) : RuntimeValue :=
  .tensor shape (elems.map i32Val).toArray

/-- A function whose first operation is `OP`, on the arguments `%x : SRC`, `%d : DST`, `%pad`. -/
private def template : String := r#""builtin.module"() ({
  "func.func"() <{function_type = (SRC, DST, i32) -> DST, sym_name = "f"}> ({
  ^bb0(%x: SRC, %d: DST, %pad: i32):
    %0 = OP
    "func.return"(%0) : (DST) -> ()
  }) : () -> ()
}) : () -> ()"#

private def packProgram (src dst props : String) (padded : Bool) : String :=
  let op := if padded then
      s!"\"linalg.pack\"(%x, %d, %pad) <\{{props}, operandSegmentSizes = array<i32: 1, 1, 1, 0>}> : ({src}, {dst}, i32) -> {dst}"
    else
      s!"\"linalg.pack\"(%x, %d) <\{{props}, operandSegmentSizes = array<i32: 1, 1, 0, 0>}> : ({src}, {dst}) -> {dst}"
  ((template.replace "OP" op).replace "SRC" src).replace "DST" dst

private def unpackProgram (src dst props : String) : String :=
  ((template.replace "OP"
    s!"\"linalg.unpack\"(%x, %d) <\{{props}}> : ({src}, {dst}) -> {dst}").replace "SRC" src).replace
    "DST" dst

/-- The first operation of the first function of `source`. -/
private def firstOp (source : String) : Option (IRContext OpCode × OperationPtr) := do
  let (ctx, moduleOp, _) ← (parseSourceString source.toUTF8).toOption
  let func ← (moduleOp.getRegion! ctx.raw 0).getFirstBlock! ctx.raw >>= (·.getFirstOp! ctx.raw)
  let op ← (func.getRegion! ctx.raw 0).getFirstBlock! ctx.raw >>= (·.getFirstOp! ctx.raw)
  return (ctx.raw, op)

private def interpretFirstPack (source : String) (operands : Array RuntimeValue) :
    Option (Interp (Array RuntimeValue)) := do
  let (ctx, op) ← firstOp source
  return Linalg.interpretPack (op.getProperties! ctx (OpCode.linalg .pack))
    (op.getResultTypes! ctx) (op.getOperandTypes! ctx) operands

private def interpretFirstUnpack (source : String) (operands : Array RuntimeValue) :
    Option (Interp (Array RuntimeValue)) := do
  let (ctx, op) ← firstOp source
  return Linalg.interpretUnpack (op.getProperties! ctx (OpCode.linalg .unpack))
    (op.getResultTypes! ctx) operands

private def tile2 : String := "inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>"

private def isOk (shape : Array Nat) (expected : List Int) :
    Option (Interp (Array RuntimeValue)) → Bool
  | some (.ok results) => results = #[tensorVal shape expected]
  | _ => false

private def isFail : Option (Interp (Array RuntimeValue)) → Bool
  | some (.fail _) => true
  | _ => false

-- Packing tiles the source; the partial tile is filled with the padding value. The contents of
-- the destination do not matter.
#guard isOk #[3, 2] [1, 2, 3, 4, 5, 9] <|
  interpretFirstPack (packProgram "tensor<5xi32>" "tensor<3x2xi32>" tile2 true)
    #[tensorVal #[5] [1, 2, 3, 4, 5], tensorVal #[3, 2] [7, 7, 7, 7, 7, 7], i32Val 9]

-- A padding value that is not needed is not used.
#guard isOk #[2, 2] [1, 2, 3, 4] <|
  interpretFirstPack (packProgram "tensor<4xi32>" "tensor<2x2xi32>" tile2 true)
    #[tensorVal #[4] [1, 2, 3, 4], tensorVal #[2, 2] [7, 7, 7, 7], i32Val 9]

-- Without a padding value, only full tiles can be packed.
#guard isOk #[2, 2] [1, 2, 3, 4] <|
  interpretFirstPack (packProgram "tensor<4xi32>" "tensor<2x2xi32>" tile2 false)
    #[tensorVal #[4] [1, 2, 3, 4], tensorVal #[2, 2] [7, 7, 7, 7]]

-- The verifier rejects a pack of partial tiles without a padding value; the model fails on it.
#guard
  match firstOp (packProgram "tensor<5xi32>" "tensor<3x2xi32>" tile2 true) with
  | some (ctx, op) =>
    let props := op.getProperties! ctx (OpCode.linalg .pack)
    match Linalg.interpretPack { props with hasPaddingValue := false } (op.getResultTypes! ctx)
        (op.getOperandTypes! ctx)
        #[tensorVal #[5] [1, 2, 3, 4, 5], tensorVal #[3, 2] [7, 7, 7, 7, 7, 7]] with
    | .fail _ => true
    | _ => false
  | none => false

-- The source value has the shape of the source type.
#guard isFail <|
  interpretFirstPack (packProgram "tensor<5xi32>" "tensor<3x2xi32>" tile2 true)
    #[tensorVal #[4] [1, 2, 3, 4], tensorVal #[3, 2] [7, 7, 7, 7, 7, 7], i32Val 9]

-- It also has one element per entry of that shape.
#guard isFail <|
  interpretFirstPack (packProgram "tensor<5xi32>" "tensor<3x2xi32>" tile2 true)
    #[tensorVal #[5] [1, 2, 3, 4], tensorVal #[3, 2] [7, 7, 7, 7, 7, 7], i32Val 9]

-- The tiled dimension moves to the end: `packed[i, j, k] = source[i, 2 * j + k]`.
#guard isOk #[2, 2, 2] [1, 2, 3, 4, 5, 6, 7, 8] <|
  interpretFirstPack
    (packProgram "tensor<2x4xi32>" "tensor<2x2x2xi32>"
      "inner_dims_pos = array<i64: 1>, static_inner_tiles = array<i64: 2>" false)
    #[tensorVal #[2, 4] [1, 2, 3, 4, 5, 6, 7, 8], tensorVal #[2, 2, 2] [0, 0, 0, 0, 0, 0, 0, 0]]

-- With `outer_dims_perm = [1, 0]`: `packed[j, i, k] = source[i, 2 * j + k]`.
#guard isOk #[2, 2, 2] [1, 2, 5, 6, 3, 4, 7, 8] <|
  interpretFirstPack
    (packProgram "tensor<2x4xi32>" "tensor<2x2x2xi32>"
      ("inner_dims_pos = array<i64: 1>, outer_dims_perm = array<i64: 1, 0>, " ++
        "static_inner_tiles = array<i64: 2>") false)
    #[tensorVal #[2, 4] [1, 2, 3, 4, 5, 6, 7, 8], tensorVal #[2, 2, 2] [0, 0, 0, 0, 0, 0, 0, 0]]

-- Tiling the first dimension of a matrix: `packed[i, j, k] = source[2 * i + k, j]`.
#guard isOk #[2, 2, 2] [1, 3, 2, 4, 5, 9, 6, 9] <|
  interpretFirstPack (packProgram "tensor<3x2xi32>" "tensor<2x2x2xi32>" tile2 true)
    #[tensorVal #[3, 2] [1, 2, 3, 4, 5, 6], tensorVal #[2, 2, 2] [0, 0, 0, 0, 0, 0, 0, 0],
      i32Val 9]

-- Unpacking inverts packing, and drops the padding.
#guard isOk #[5] [1, 2, 3, 4, 5] <|
  interpretFirstUnpack (unpackProgram "tensor<3x2xi32>" "tensor<5xi32>" tile2)
    #[tensorVal #[3, 2] [1, 2, 3, 4, 5, 9], tensorVal #[5] [7, 7, 7, 7, 7]]

#guard isOk #[3, 2] [1, 2, 3, 4, 5, 6] <|
  interpretFirstUnpack (unpackProgram "tensor<2x2x2xi32>" "tensor<3x2xi32>" tile2)
    #[tensorVal #[2, 2, 2] [1, 3, 2, 4, 5, 9, 6, 9], tensorVal #[3, 2] [0, 0, 0, 0, 0, 0]]

#guard isOk #[2, 4] [1, 2, 3, 4, 5, 6, 7, 8] <|
  interpretFirstUnpack
    (unpackProgram "tensor<2x2x2xi32>" "tensor<2x4xi32>"
      ("inner_dims_pos = array<i64: 1>, outer_dims_perm = array<i64: 1, 0>, " ++
        "static_inner_tiles = array<i64: 2>"))
    #[tensorVal #[2, 2, 2] [1, 2, 5, 6, 3, 4, 7, 8], tensorVal #[2, 4] [0, 0, 0, 0, 0, 0, 0, 0]]

-- The source of an unpack has the packed shape of its destination.
#guard isFail <|
  interpretFirstUnpack (unpackProgram "tensor<3x2xi32>" "tensor<5xi32>" tile2)
    #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[5] [7, 7, 7, 7, 7]]

-- It also has one element per entry of that shape.
#guard isFail <|
  interpretFirstUnpack (unpackProgram "tensor<3x2xi32>" "tensor<5xi32>" tile2)
    #[tensorVal #[3, 2] [1, 2, 3, 4], tensorVal #[5] [7, 7, 7, 7, 7]]

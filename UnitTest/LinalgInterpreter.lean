import Veir.Interpreter
import Veir.Input

/-!
  Tests for the pure model of `linalg.generic` with a projection body
  (`Linalg.interpretGeneric`) and with a body program (`Linalg.interpretGenericProgram`), and for
  the summaries `OperationPtr.bodyProjection?` and `OperationPtr.bodyProgram?` that connect them
  to the CTree semantics.
-/

open Veir
open Veir.Input

private def i32Val (n : Int) : RuntimeValue := .int 32 (.val (BitVec.ofInt 32 n))

private def tensorVal (shape : Array Nat) (elems : List Int) : RuntimeValue :=
  .tensor shape (elems.map i32Val).toArray

/--
  A function whose first operation is a `linalg.generic` with both indexing maps `MAP`, operands
  of types `IN` and `OUT`, and a body `BODY` that ends in `linalg.yield`.
-/
private def genericTemplate : String := r#""builtin.module"() ({
  "func.func"() <{function_type = (IN, OUT) -> OUT, sym_name = "f"}> ({
  ^bb0(%arg0: IN, %arg1: OUT):
    %0 = "linalg.generic"(%arg0, %arg1) <{indexing_maps = [MAP, MAP], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
    ^bb0(%arg2: i32, %arg3: i32):
      BODY
    }) : (IN, OUT) -> OUT
    "func.return"(%0) : (OUT) -> ()
  }) : () -> ()
}) : () -> ()"#

private def genericProgram (inType outType map body : String) : String :=
  ((((genericTemplate.replace "IN" inType).replace "OUT" outType).replace "MAP" map).replace
    "BODY" body)

private def yieldOf (value : String) : String :=
  s!"\"linalg.yield\"({value}) : (i32) -> ()"

/--
  Parse `source`, and interpret its first `linalg.generic` (the first operation of the first
  function) with the pure model, for the summary `bodyProjection?` of its region.
-/
private def interpretFirstGeneric (source : String) (operands : Array RuntimeValue) :
    Option (Option (Array Nat) × Interp (Array RuntimeValue)) := do
  let (ctx, moduleOp, _) ← (parseSourceString source.toUTF8).toOption
  let func ← (moduleOp.getRegion! ctx.raw 0).getFirstBlock! ctx.raw >>= (·.getFirstOp! ctx.raw)
  let op ← (func.getRegion! ctx.raw 0).getFirstBlock! ctx.raw >>= (·.getFirstOp! ctx.raw)
  let ks? := op.bodyProjection? ctx.raw
  let result := match ks? with
    | some ks => Linalg.interpretGeneric (op.getProperties! ctx.raw (OpCode.linalg .generic))
        (op.getResultTypes! ctx.raw) (op.getOperandTypes! ctx.raw) ks operands
    | none => .fail none
  return (ks?, result)

-- An identity generic returns its input.
#guard
  match interpretFirstGeneric
      (genericProgram "tensor<2x2xi32>" "tensor<2x2xi32>" "affine_map<(d0, d1) -> (d1, d0)>"
        (yieldOf "%arg2"))
      #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[2, 2] [0, 0, 0, 0]] with
  | some (some ks, .ok results) => ks = #[0] && results = #[tensorVal #[2, 2] [1, 2, 3, 4]]
  | _ => false

-- A generic that yields its init returns its init.
#guard
  match interpretFirstGeneric
      (genericProgram "tensor<2x2xi32>" "tensor<2x2xi32>" "affine_map<(d0, d1) -> (d0, d1)>"
        (yieldOf "%arg3"))
      #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[2, 2] [5, 6, 7, 8]] with
  | some (some ks, .ok results) => ks = #[1] && results = #[tensorVal #[2, 2] [5, 6, 7, 8]]
  | _ => false

-- A body that computes is not summarized as a projection.
#guard
  match interpretFirstGeneric
      (genericProgram "tensor<2x2xi32>" "tensor<2x2xi32>" "affine_map<(d0, d1) -> (d0, d1)>"
        ("%4 = \"arith.addi\"(%arg2, %arg3) : (i32, i32) -> i32\n      " ++ yieldOf "%4"))
      #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[2, 2] [5, 6, 7, 8]] with
  | some (none, _) => true
  | _ => false

private def ty (shape : Array Nat) : TypeAttr :=
  TypeAttr.of TensorType { shape, elementType := .integerType (IntegerType.signless 32) }

private def transposeProps : LinalgGenericProperties := {
  indexingMaps := #[⟨2, #[.dim 1, .dim 0]⟩, ⟨2, #[.dim 0, .dim 1]⟩]
  iteratorTypes := #[.parallel, .parallel]
  numInputs := 1
  numOutputs := 1 }

-- A transpose, with different input and output maps.
#guard
  match Linalg.interpretGeneric transposeProps #[ty #[3, 2]] #[ty #[2, 3], ty #[3, 2]] #[0]
      #[tensorVal #[2, 3] [0, 1, 2, 3, 4, 5], tensorVal #[3, 2] [0, 0, 0, 0, 0, 0]] with
  | .ok results => results = #[tensorVal #[3, 2] [0, 3, 1, 4, 2, 5]]
  | _ => false

-- Yielding more values than there are outputs fails.
#guard
  match Linalg.interpretGeneric transposeProps #[ty #[3, 2]] #[ty #[2, 3], ty #[3, 2]] #[0, 1]
      #[tensorVal #[2, 3] [0, 1, 2, 3, 4, 5], tensorVal #[3, 2] [0, 0, 0, 0, 0, 0]] with
  | .fail _ => true
  | _ => false

-- Yielding a value that is not a block argument fails.
#guard
  match Linalg.interpretGeneric transposeProps #[ty #[3, 2]] #[ty #[2, 3], ty #[3, 2]] #[2]
      #[tensorVal #[2, 3] [0, 1, 2, 3, 4, 5], tensorVal #[3, 2] [0, 0, 0, 0, 0, 0]] with
  | .fail _ => true
  | _ => false

-- An access out of bounds is UB: the loop bounds come from the input, and the output has a
-- dimension of size 0, which the verifier does not check.
#guard
  match Linalg.interpretGeneric
      { transposeProps with indexingMaps := #[⟨2, #[.dim 0, .dim 1]⟩, ⟨2, #[.dim 0, .dim 1]⟩] }
      #[ty #[0, 3]] #[ty #[3, 3], ty #[0, 3]] #[0]
      #[tensorVal #[3, 3] [0, 0, 0, 0, 0, 0, 0, 0, 0], tensorVal #[0, 3] []] with
  | .ub _ => true
  | _ => false

-- The pure interpreter does not run regions, so it fails on `linalg.generic`.
#guard
  match interpretOp' (.linalg .generic) default #[] #[] #[] MemoryState.empty with
  | .fail _ => true
  | _ => false

/-!
  ## Body programs

  The region runner of the interpreter is proved to agree with the summary of a projection body
  only. For a body with operations, these tests pin the program that `OperationPtr.bodyProgram?`
  extracts and the results of its pure model.
-/

/-- As `genericTemplate`, with an operation `OUTER` before the `linalg.generic`. -/
private def genericProgramAfter (outer type body : String) : String :=
  ((genericProgram type type "affine_map<(d0, d1) -> (d0, d1)>" body).replace
    "    %0 = \"linalg.generic\"" (s!"    {outer}\n    %0 = \"linalg.generic\""))

/--
  The body program of a `linalg.generic` `op`, as Puddle summarizes it: the projection that
  `OperationPtr.bodyProjection?` finds, or else the program that `OperationPtr.bodyProgram?`
  extracts, unless that program is a projection.
-/
private def bodyProgramOf (op : OperationPtr) (ctx : IRContext OpCode) : Option BodyProgram :=
  if op.getOpType! ctx = OpCode.linalg .generic then
    match op.bodyProjection? ctx with
    | some ks => some (.projection ks)
    | none => (op.bodyProgram? ctx).filter (·.projection?.isNone)
  else none

/--
  Parse `source`, and interpret its last `linalg.generic` of the first function (among its
  first three operations) with the pure model, for the summary `bodyProgramOf` of its region.
-/
private def interpretGenericProgram (source : String) (operands : Array RuntimeValue) :
    Option (Option BodyProgram × Interp (Array RuntimeValue)) := do
  let (ctx, moduleOp, _) ← (parseSourceString source.toUTF8).toOption
  let func ← (moduleOp.getRegion! ctx.raw 0).getFirstBlock! ctx.raw >>= (·.getFirstOp! ctx.raw)
  let first ← (func.getRegion! ctx.raw 0).getFirstBlock! ctx.raw >>= (·.getFirstOp! ctx.raw)
  let op ← [some first, first.getNextOp! ctx.raw,
    first.getNextOp! ctx.raw >>= (·.getNextOp! ctx.raw)].filterMap id |>.find?
      (fun op => op.getOpType! ctx.raw = OpCode.linalg .generic)
  let p? := bodyProgramOf op ctx.raw
  let result := match p? with
    | some p => Linalg.interpretGenericProgram (op.getProperties! ctx.raw (OpCode.linalg .generic))
        (op.getResultTypes! ctx.raw) (op.getOperandTypes! ctx.raw) p operands
    | none => .fail none
  return (p?, result)

private def i32Type : TypeAttr := TypeAttr.of IntegerType (IntegerType.signless 32)

private def idMap : String := "affine_map<(d0, d1) -> (d0, d1)>"

-- A projection body is the program of the projection.
#guard
  match interpretGenericProgram
      (genericProgram "tensor<2x2xi32>" "tensor<2x2xi32>" idMap (yieldOf "%arg2"))
      #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[2, 2] [0, 0, 0, 0]] with
  | some (some p, .ok results) =>
    p = BodyProgram.projection #[0] && results = #[tensorVal #[2, 2] [1, 2, 3, 4]]
  | _ => false

-- A body that adds its block arguments computes the elementwise sum.
#guard
  match interpretGenericProgram
      (genericProgram "tensor<2x2xi32>" "tensor<2x2xi32>" idMap
        ("%4 = \"arith.addi\"(%arg2, %arg3) : (i32, i32) -> i32\n      " ++ yieldOf "%4"))
      #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[2, 2] [5, 6, 7, 8]] with
  | some (some p, .ok results) =>
    p.ops.size = 1 && p.ops[0]!.kind.1 = .arith .addi &&
      p.ops[0]!.operands = #[.arg 0, .arg 1] && p.yields = #[.res 0 0] &&
      results = #[tensorVal #[2, 2] [6, 8, 10, 12]]
  | _ => false

-- Operations of the body use earlier results: `(a + b) * a`.
#guard
  match interpretGenericProgram
      (genericProgram "tensor<2x2xi32>" "tensor<2x2xi32>" idMap
        ("%4 = \"arith.addi\"(%arg2, %arg3) : (i32, i32) -> i32\n      " ++
         "%5 = \"arith.muli\"(%4, %arg2) : (i32, i32) -> i32\n      " ++ yieldOf "%5"))
      #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[2, 2] [5, 6, 7, 8]] with
  | some (some p, .ok results) =>
    p.ops.size = 2 && p.ops[1]!.operands = #[.res 0 0, .arg 0] && p.yields = #[.res 1 0] &&
      results = #[tensorVal #[2, 2] [6, 16, 30, 48]]
  | _ => false

-- A constant in the body.
#guard
  match interpretGenericProgram
      (genericProgram "tensor<2x2xi32>" "tensor<2x2xi32>" idMap
        ("%4 = \"arith.constant\"() <{value = 10 : i32}> : () -> i32\n      " ++
         "%5 = \"arith.addi\"(%arg2, %4) : (i32, i32) -> i32\n      " ++ yieldOf "%5"))
      #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[2, 2] [0, 0, 0, 0]] with
  | some (some p, .ok results) =>
    p.ops.size = 2 && results = #[tensorVal #[2, 2] [11, 12, 13, 14]]
  | _ => false

-- A constant defined outside of the body is rematerialized at the start of the program.
#guard
  match interpretGenericProgram
      (genericProgramAfter "%c = \"arith.constant\"() <{value = 10 : i32}> : () -> i32"
        "tensor<2x2xi32>"
        ("%5 = \"arith.addi\"(%arg2, %c) : (i32, i32) -> i32\n      " ++ yieldOf "%5"))
      #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[2, 2] [0, 0, 0, 0]] with
  | some (some p, .ok results) =>
    p.ops.size = 2 && p.ops[0]!.kind.1 = .arith .constant && p.ops[0]!.operands = #[] &&
      p.ops[1]!.operands = #[.arg 0, .res 0 0] && results = #[tensorVal #[2, 2] [11, 12, 13, 14]]
  | _ => false

-- A body that only yields a constant defined outside is a program, not a projection.
#guard
  match interpretGenericProgram
      (genericProgramAfter "%c = \"arith.constant\"() <{value = 7 : i32}> : () -> i32"
        "tensor<2x2xi32>" (yieldOf "%c"))
      #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[2, 2] [0, 0, 0, 0]] with
  | some (some p, .ok results) =>
    p.projection? = none && p.yields = #[.res 0 0] && results = #[tensorVal #[2, 2] [7, 7, 7, 7]]
  | _ => false

-- A body that uses any other value defined outside (here the result of an operation with
-- operands) is not summarized.
#guard
  match interpretGenericProgram
      (genericProgramAfter
        ("%k = \"arith.constant\"() <{value = 10 : i32}> : () -> i32\n    " ++
         "%c = \"arith.addi\"(%k, %k) : (i32, i32) -> i32")
        "tensor<2x2xi32>"
        ("%5 = \"arith.addi\"(%arg2, %c) : (i32, i32) -> i32\n      " ++ yieldOf "%5"))
      #[tensorVal #[2, 2] [1, 2, 3, 4], tensorVal #[2, 2] [0, 0, 0, 0]] with
  | some (none, _) => true
  | _ => false

-- The model of a program whose operation has UB at a point has UB: a division by zero.
#guard
  match Linalg.interpretGenericProgram
      { transposeProps with indexingMaps := #[⟨2, #[.dim 0, .dim 1]⟩, ⟨2, #[.dim 0, .dim 1]⟩] }
      #[ty #[1, 2]] #[ty #[1, 2], ty #[1, 2]]
      { ops := #[⟨⟨.arith .divsi, default⟩, #[i32Type], #[.arg 0, .arg 1]⟩],
        yields := #[.res 0 0] }
      #[tensorVal #[1, 2] [4, 6], tensorVal #[1, 2] [2, 0]] with
  | .ub _ => true
  | _ => false

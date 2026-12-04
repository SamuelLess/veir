import Veir.Interpreter
import Veir.Input

/-!
  Tests for the pure model of `linalg.generic` with a projection body
  (`Linalg.interpretGeneric`), and for the summary `OperationPtr.bodyProjection?` that
  connects it to the CTree semantics.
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

module

public import Veir.Dialects.Linalg.OpInfo
public import Veir.Dialects.Linalg.Model
public import Veir.Interpreter.RuntimeValue
public import Veir.Interpreter.Interp
public import Veir.Interpreter.OpRegions

public section

/-!
  # Semantics of `linalg.generic`

  `linalg.generic` is interpreted with the reference model `Linalg.Model.genericM`, on the
  operands as tensors of the model (`Linalg.operandTensor`), with the operand shapes given by
  the operand types. Both interpreters below share the code around the loop nest
  (`Linalg.genericLoop`, `Linalg.genericResults`) and differ only in the body:

  * `Linalg.interpretGenericCTree` runs the region of the operation at every iteration point,
    through the context-free effect `callOpRegion` (see `Veir.Interpreter.OpRegions`), and
    threads the memory through the region calls. This is the semantics used by the CTree
    interpreter.
  * `Linalg.interpretGeneric` is a pure function for a region that yields its block arguments
    `ks` (see `OperationPtr.bodyProjection?`). It is what the CTree semantics computes when the
    region calls are handled by `OpRegionE.projectionHandler ks`.

  The pure interpreter `Veir.interpretOp'` does not interpret `linalg`, as it cannot run
  regions.
-/

namespace Veir

open Veir.Data

/--
  The operand of a `linalg.generic` of type `type` and value `value`, as a tensor of
  `Linalg.Model`: a tensor value is the `tensor` of its shape and of its elements in row-major
  order, and a scalar is a rank-0 tensor. Fails if a tensor value does not have the shape of
  its type, or does not have one element per entry of its shape.
-/
@[expose]
def Linalg.operandTensor (type : TypeAttr) (value : RuntimeValue) :
    Option (Data.Tensor RuntimeValue) :=
  match type.val, value with
  | .tensorType t, .tensor shape elements =>
    if shape = t.shape ∧ elements.size = t.numElements then
      some (Data.Tensor.ofArray t.shape.toList elements)
    else none
  | .tensorType _, _ => none
  | _, value => some ⟨[], fun _ => value⟩

/--
  The operand tensor of a value `v` of a tensor type `t`: `v` is the `tensor` of the shape
  `t.shape` and of the row-major elements `e` of a tensor of that shape, which `operandTensor`
  reads, and writing the elements of the tensor back as an array gives `e` again.
-/
theorem Linalg.operandTensor_of_conforms {ty : TypeAttr} {t : TensorType} {v : RuntimeValue}
    (hty : ty.val = .tensorType t) (hv : v.Conforms ty) :
    ∃ e, v = .tensor t.shape e ∧ e.size = t.numElements ∧
      Linalg.operandTensor ty v = some (Data.Tensor.ofArray t.shape.toList e) ∧
      (Data.Tensor.ofArray t.shape.toList e).toList.toArray = e := by
  obtain ⟨e, rfl, hsize, -⟩ :=
    RuntimeValue.Conforms.tensorType.mp (TypeAttr.eq_of_val_eq_tensorType hty ▸ hv)
  refine ⟨e, rfl, hsize, ?_, ?_⟩
  · unfold Linalg.operandTensor
    rw [hty]
    simp only [hsize, and_self, ite_true]
  · rw [Data.Tensor.toList_ofArray (by rw [hsize, TensorType.numElements_eq_numElems])]

/-- The static shapes of operands of types `operandTypes`, with `#[]` for a scalar. -/
@[expose]
def Linalg.operandShapes (operandTypes : Array TypeAttr) : Array (Array Nat) :=
  operandTypes.map fun type => (Linalg.operandShapeAndElementType type.val).1

/--
  The loop bounds and operand tensors of a `linalg.generic` with properties `props` on
  `operands` of types `operandTypes`.

  The loop bounds are inferred from the operand shapes by `loopBounds`. As `loopBounds`
  does not check operand dimensions of size 0, an access may be out of bounds even in a
  verified operation, which is UB.
-/
@[expose]
def Linalg.genericLoop (props : LinalgGenericProperties) (operandTypes : Array TypeAttr)
    (operands : Array RuntimeValue) : Interp (List Nat × Array (Data.Tensor RuntimeValue)) :=
  if operandTypes.size ≠ operands.size ∨ operands.size < props.numInputs then .fail none
  else
    let shapes := Linalg.operandShapes operandTypes
    let tensors? := (operandTypes.zip operands).mapM fun (type, value) =>
      Linalg.operandTensor type value
    match props.loopBounds shapes, tensors? with
    | some bounds, some tensors =>
      if Model.AccessesInBounds props.indexingMaps bounds (shapes.map (·.toList)) then
        .ok (bounds, tensors)
      else .ub none
    | _, _ => .fail none

/--
  The results of a `linalg.generic` with outputs `outputs`, as tensor values. Checking that
  they conform to the result types holds for a verified operation; it is checked so that a
  successful interpretation always returns values of the result types.
-/
@[expose]
def Linalg.genericResults (resultTypes : Array TypeAttr)
    (outputs : Array (Data.Tensor RuntimeValue)) : Interp (Array RuntimeValue) :=
  let results := outputs.map fun t => RuntimeValue.tensor t.shape.toArray t.toList.toArray
  if RuntimeValue.ArrayConforms results resultTypes then .ok results else .fail none

/-- The values yielded by the body, checked to be one per output. -/
@[expose]
def Linalg.checkYield (numOutputs : Nat) (results : Array RuntimeValue) :
    Interp (Array RuntimeValue) :=
  if results.size = numOutputs then .ok results else .fail none

/-- The body of a `linalg.generic` that yields its block arguments `ks`. -/
@[expose]
def Linalg.projectionBody (ks : Array Nat) (args : Array RuntimeValue) :
    Interp (Array RuntimeValue) :=
  if ks.all (· < args.size) then .ok (ks.map (args[·]!)) else .fail none

/--
  Interpret a `linalg.generic` with the properties `props`, whose body computes the pure
  function `body` of its block arguments, on the operands `operands` of types `operandTypes`.
  The results are the outputs as tensor values.

  `Linalg.interpretGeneric ks` is the instance of a body that yields its block arguments `ks`.
  For a body program `p` (`BodyProgram`), `body` is its evaluation `p.eval`.
-/
@[expose]
def Linalg.interpretGenericWith (props : LinalgGenericProperties) (resultTypes : Array TypeAttr)
    (operandTypes : Array TypeAttr) (body : Array RuntimeValue → Interp (Array RuntimeValue))
    (operands : Array RuntimeValue) : Interp (Array RuntimeValue) := do
  let (bounds, tensors) ← Linalg.genericLoop props operandTypes operands
  let outputs ← Model.genericM props.indexingMaps props.numInputs bounds
    (fun _ args => do
      let results ← body args
      Linalg.checkYield (operands.size - props.numInputs) results) tensors
  Linalg.genericResults resultTypes outputs

/--
  Interpret a `linalg.generic` with the properties `props`, whose body yields its block
  arguments `ks`, on the operands `operands` of types `operandTypes`. The results are the
  outputs as tensor values.
-/
@[expose]
def Linalg.interpretGeneric (props : LinalgGenericProperties) (resultTypes : Array TypeAttr)
    (operandTypes : Array TypeAttr) (ks : Array Nat) (operands : Array RuntimeValue) :
    Interp (Array RuntimeValue) :=
  Linalg.interpretGenericWith props resultTypes operandTypes (Linalg.projectionBody ks) operands

/-- The model of a body that yields its block arguments is the model of that pure body. -/
theorem Linalg.interpretGeneric_eq_interpretGenericWith (props : LinalgGenericProperties)
    (resultTypes operandTypes : Array TypeAttr) (ks : Array Nat) (operands : Array RuntimeValue) :
    Linalg.interpretGeneric props resultTypes operandTypes ks operands =
      Linalg.interpretGenericWith props resultTypes operandTypes (Linalg.projectionBody ks)
        operands := rfl

/--
  The body of a `linalg.generic` that runs region `0` of the operation on the block
  arguments `args`, with the current memory.
-/
@[expose]
def Linalg.regionBody (numOutputs : Nat) (args : Array RuntimeValue) :
    StateT MemoryState OpRegionTree (Array RuntimeValue) := fun memory => do
  let (memory, results) ← callOpRegion 0 args memory
  let results ← monadLift (Linalg.checkYield numOutputs results)
  pure (results, memory)

/--
  Interpret a `linalg.generic` with properties `props` on `operands` of types `operandTypes`,
  running region `0` (through `callOpRegion`) once per iteration point with the elements of
  the operands at that point, and threading the memory through the region calls.
  Returns the outputs, the final memory and no control flow action.
-/
@[expose]
def Linalg.interpretGenericCTree (props : LinalgGenericProperties)
    (resultTypes operandTypes : Array TypeAttr) (operands : Array RuntimeValue)
    (memory : MemoryState) :
    OpRegionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) := do
  let run : StateT MemoryState OpRegionTree (Array RuntimeValue) := do
    let (bounds, tensors) ← monadLift (Linalg.genericLoop props operandTypes operands)
    let outputs ← Model.genericM props.indexingMaps props.numInputs bounds
      (fun _ args => Linalg.regionBody (operands.size - props.numInputs) args) tensors
    monadLift (Linalg.genericResults resultTypes outputs)
  let (results, memory) ← run.run memory
  pure (results, memory, none)

end Veir

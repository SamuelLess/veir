module

public import Veir.Rewriter.WfRewriter.Basic
public import Veir.Rewriter.WfRewriter.InBounds
public import Veir.GlobalOpInfo
public import Veir.Interpreter.BodyProgram

public section

/-!
  # Building a `linalg.generic` with a body program

  `Linalg.createProgramGeneric` creates a detached `linalg.generic` together with its body: a new
  region holding a single block, with the operations of a `BodyProgram` in order, followed by a
  `linalg.yield` of the values that the program yields.

  VeIR has no operation to clone or move a region, so a rewrite that changes the operands of a
  `linalg.generic`, and hence the arguments of its body, builds the new body from scratch.

  The builder is meant to be the inverse of the summary `OperationPtr.bodyProgram?`: the summary
  of the body that it builds from `p` is `p`. This is not proved here. Puddle checks it each time
  it creates such an operation (`Puddle.CreateDecl.run`), so its soundness does not depend on it.
-/

namespace Veir

/--
  The value that a reference denotes in the block `block`, whose body operations created so far
  are `created`.
-/
def BodyRef.toValue? (block : BlockPtr) (created : Array OperationPtr) : BodyRef → Option ValuePtr
  | .arg i => some (.blockArgument (block.getArgument i))
  | .res op i => created[op]?.map fun op => .opResult (op.getResult i)

/--
  Create the body operations `ops` in order at the end of `block`, after the body operations
  `created`, resolving their operands with `BodyRef.toValue?`. Returns the new context and all
  created body operations. Returns `none` if an operand or the block is out of bounds.
-/
def Linalg.createBodyOps (block : BlockPtr) :
    (ctx : WfIRContext OpCode) → (ops : List BodyOp) → (created : Array OperationPtr) →
    Option (WfIRContext OpCode × Array OperationPtr)
  | ctx, [], created => some (ctx, created)
  | ctx, bodyOp :: ops, created =>
    match bodyOp.operands.mapM (BodyRef.toValue? block created) with
    | none => none
    | some operands =>
      if hoperands : ∀ v ∈ operands, v.InBounds ctx.raw then
        if hblock : block.InBounds ctx.raw then
          match WfRewriter.createOp ctx bodyOp.kind.1 bodyOp.resultTypes operands #[] #[]
              bodyOp.kind.2 (some (.atEnd block)) hoperands (by grind) (by grind)
              (by simpa [InsertPoint.inBounds_atEnd] using hblock) with
          | none => none
          | some (ctx', op) => Linalg.createBodyOps block ctx' ops (created.push op)
        else none
      else none

/--
  The type of the block argument of the body of a `linalg.generic` for an operand of type `type`:
  the element type of a tensor, and the type itself for a scalar.
-/
def Linalg.bodyArgType? (type : TypeAttr) : Option TypeAttr :=
  match type.val with
  | .tensorType tensor =>
    if h : tensor.elementType.isType then some (tensor.elementType.asType h) else none
  | _ => some type

/--
  Create a detached `linalg.generic` with the properties `props`, the result types `resultTypes`
  and the operands `operands`, whose body is a single block with arguments of types `argTypes`,
  holding the operations of the program `p`, in order, followed by a `linalg.yield` of the values
  that `p` yields.

  Returns `none` if an operand is out of bounds or if a reference of `p` does not denote a
  block argument or a result of an earlier operation.
-/
def Linalg.createProgramGeneric (ctx : WfIRContext OpCode) (props : LinalgGenericProperties)
    (resultTypes : Array TypeAttr) (operands : Array ValuePtr) (argTypes : Array TypeAttr)
    (p : BodyProgram) : Option (WfIRContext OpCode × OperationPtr) :=
  rlet h₁ : (ctx₁, region) ← WfRewriter.createRegion ctx
  rlet h₂ : (ctx₂, block) ← WfRewriter.createBlock ctx₁ argTypes none (by grind)
  if hins : block.InBounds ctx₂.raw ∧ (BlockInsertPoint.atEnd region).InBounds ctx₂.raw then
  rlet h₃ : ctx₃ ← WfRewriter.insertBlock ctx₂ block (.atEnd region) hins.1 hins.2
  rlet h₄ : (ctx₄, created) ← Linalg.createBodyOps block ctx₃ p.ops.toList #[]
  match p.yields.mapM (BodyRef.toValue? block created) with
  | none => none
  | some yieldOperands =>
    if hyield : ∀ v ∈ yieldOperands, v.InBounds ctx₄.raw then
      if hblock : block.InBounds ctx₄.raw then
        rlet h₅ : (ctx₅, _yieldOp) ← WfRewriter.createOp ctx₄ Linalg.yield #[] yieldOperands
          #[] #[] () (some (.atEnd block)) hyield (by grind) (by grind)
          (by simpa [InsertPoint.inBounds_atEnd] using hblock)
        if hin : region.InBounds ctx₅.raw ∧ ∀ v ∈ operands, v.InBounds ctx₅.raw then
          WfRewriter.createOp ctx₅ Linalg.generic resultTypes operands #[] #[region] props
            none hin.2 (by grind) (by grind) (by grind)
        else none
      else none
    else none
  else none

end Veir

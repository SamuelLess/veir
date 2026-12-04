module

public import Veir.Interpreter.Basic
public import Veir.Interpreter.OpRegions

public section

open CTree

/-!
  # Body programs

  The region of an operation such as `linalg.generic` is run once per iteration point. Puddle
  does not match into regions; it summarizes the region of a matched operation
  (`OpStaticInfo.bodyProgram?`) and describes the region of a created one by a `BodyProgram`: a
  pure straight-line program over the block arguments of the region.

  * `BodyProgram.eval` is the pure function that a program computes. It interprets every
    operation with the pure interpreter `interpretOp'`.
  * `OpRegionE.programHandler p` handles the region calls of an operation whose region is
    summarized by `p`, with `p.eval` (`OpRegionE.bodyHandler`).
  * `OperationPtr.bodyProgram?` computes the summary of a region from the IR.
  * A body that only yields block arguments (`OperationPtr.bodyProjection?`) is the program
    `BodyProgram.projection ks`, without operations.

  **Values defined outside of the region.** Upstream MLIR lets the body of a `linalg.generic` use
  any value that dominates the operation. The handler of a region call only gets the block
  arguments, so a summary can only depend on a value defined outside of the region if that value
  is known statically. `OperationPtr.bodyProgram?` therefore accepts exactly the outside values
  that are results of a body operation without operands (`OpCode.isBodyOp`, e.g. an
  `arith.constant`), and rematerializes that operation at the start of the program. Any other
  outside value (e.g. a function argument) is not summarized: `bodyProgram? = none`.
-/

namespace Veir

/-- A value used in a body program. -/
inductive BodyRef where
  /-- The block argument `i` of the body. -/
  | arg (i : Nat)
  /-- The result `i` of the operation `op` of the program, counting from its first operation. -/
  | res (op i : Nat)
deriving Inhabited, Repr, DecidableEq

/-- An operation of a body program. -/
structure BodyOp where
  /-- The opcode and properties of the operation. -/
  kind : OpKind OpCode
  /-- The types of the results of the operation. -/
  resultTypes : Array TypeAttr
  /-- The operands of the operation, which are defined earlier in the program. -/
  operands : Array BodyRef
deriving Repr, DecidableEq

instance : Inhabited BodyOp where
  default := ⟨⟨default, default⟩, #[], #[]⟩

/--
  The body of an operation as a pure straight-line program: its operations in order, and the
  values that it yields.
-/
structure BodyProgram where
  /-- The operations of the body, in order. -/
  ops : Array BodyOp := #[]
  /-- The values that the body yields. -/
  yields : Array BodyRef := #[]
deriving Inhabited, Repr, DecidableEq

/--
  Opcodes of the operations of a body program: they are interpreted by the pure interpreter
  `interpretOp'` without reading or writing the memory, are deterministic, and have no regions
  or successors. The CTree interpreter interprets them as the pure one does
  (`Puddle.LiftsPureInterpretation`).
-/
@[expose]
def OpCode.isBodyOp : OpCode → Bool
  | .arith _ => true
  | _ => false

namespace BodyRef

/--
  The value of a reference, given the block arguments `args` and the results `results` of the
  operations of the program evaluated so far. Fails if the reference is out of bounds.
-/
@[expose]
def eval (args : Array RuntimeValue) (results : Array (Array RuntimeValue)) :
    BodyRef → Interp RuntimeValue
  | .arg i =>
    match args[i]? with
    | some value => .ok value
    | none => .fail none
  | .res op i =>
    match results[op]? with
    | some values =>
      match values[i]? with
      | some value => .ok value
      | none => .fail none
    | none => .fail none

/-- The block argument that a reference denotes, if any. -/
@[expose]
def arg? : BodyRef → Option Nat
  | .arg i => some i
  | .res _ _ => none

end BodyRef

/--
  The results of an operation of a body program, given the block arguments `args` and the
  results `results` of the operations before it: its pure interpretation on the values of its
  operands. Fails if the operation returns a control flow action.
-/
@[expose]
def BodyOp.eval (op : BodyOp) (args : Array RuntimeValue) (results : Array (Array RuntimeValue)) :
    Interp (Array RuntimeValue) := do
  let operands ← op.operands.toList.mapM (BodyRef.eval args results)
  let (values, _, action) ←
    interpretOp' op.kind.1 op.kind.2 op.resultTypes operands.toArray #[] MemoryState.empty
  if action.isSome then .fail none else .ok values

namespace BodyProgram

/-- The results of the operations `ops`, evaluated in order after `results`. -/
@[expose]
def evalOps (ops : List BodyOp) (args : Array RuntimeValue)
    (results : Array (Array RuntimeValue)) : Interp (Array (Array RuntimeValue)) :=
  ops.foldlM (fun results op => do return results.push (← op.eval args results)) results

/--
  The pure function that a body program computes: the values that it yields on the block
  arguments `args`. It fails or has UB if one of its operations does.
-/
@[expose]
def eval (p : BodyProgram) (args : Array RuntimeValue) : Interp (Array RuntimeValue) := do
  let results ← evalOps p.ops.toList args #[]
  let yielded ← p.yields.toList.mapM (BodyRef.eval args results)
  return yielded.toArray

/-- The program of a body that only yields its block arguments `ks`. -/
@[expose]
def projection (ks : Array Nat) : BodyProgram where
  yields := ks.map .arg

/-- The block arguments `ks` that a program yields, if it has no operations. -/
@[expose]
def projection? (p : BodyProgram) : Option (Array Nat) :=
  if p.ops.isEmpty then
    (p.yields.toList.mapM BodyRef.arg?).map List.toArray
  else none

end BodyProgram

/--
  The handler of the region calls of an operation whose only region is summarized by the body
  program `p`: calling region `0` with `values` returns `p.eval values` and leaves the memory
  unchanged. Any other call is an error.
-/
@[expose]
def OpRegionE.programHandler (p : BodyProgram) :
    (call : OpRegionEIn) → FunctionTree (OpRegionE call) :=
  OpRegionE.bodyHandler p.eval

/-!
  ## The body program of a region
-/

/--
  The value `value` used in the block `block`, as a reference into the body program whose
  operations so far are `defined`, if it is an argument of `block` or a result of one of
  `defined`.
-/
@[expose]
def ValuePtr.bodyRef? (value : ValuePtr) (ctx : IRContext OpCode) (block : BlockPtr)
    (defined : Array OperationPtr) : Option BodyRef :=
  match value with
  | .blockArgument arg =>
    if arg.block = block ∧ arg.index < block.getNumArguments! ctx then some (.arg arg.index)
    else none
  | .opResult res => do
    let i ← defined.idxOf? res.op
    if res.index < res.op.getNumResults! ctx then some (.res i res.index) else none

/--
  The body program of the operations of a block from `op` on, where `ops` is the program of
  the operations `defined` before `op`. `fuel` bounds the number of operations visited. The
  body ends with a `linalg.yield`, which must be the last operation of the block.
-/
@[expose]
def OperationPtr.bodyProgramFrom? (ctx : IRContext OpCode) (block : BlockPtr) :
    (fuel : Nat) → (op : OperationPtr) → (ops : Array BodyOp) → (defined : Array OperationPtr) →
    Option BodyProgram
  | 0, _, _, _ => none
  | fuel + 1, op, ops, defined => do
    let opType := op.getOpType! ctx
    if opType = Linalg.yield then
      guard (block.getLastOp! ctx = some op)
      let yields ← (op.getOperands! ctx).mapM (·.bodyRef? ctx block defined)
      return { ops, yields }
    guard opType.isBodyOp
    guard (op.getNumRegions! ctx = 0 ∧ op.getNumSuccessors! ctx = 0)
    let operands ← (op.getOperands! ctx).mapM (·.bodyRef? ctx block defined)
    let bodyOp : BodyOp :=
      { kind := ⟨opType, op.getProperties! ctx opType⟩, resultTypes := op.getResultTypes! ctx,
        operands }
    let next ← op.getNextOp! ctx
    OperationPtr.bodyProgramFrom? ctx block fuel next (ops.push bodyOp) (defined.push op)

/--
  The operation that defines `value`, if `value`, used in the block `block`, is captured from
  outside of `block` and can be rematerialized in it: it is a result of a body operation
  (`OpCode.isBodyOp`) without operands, regions nor successors, e.g. an `arith.constant`, that
  is not in `block`.
-/
@[expose]
def ValuePtr.capturedOp? (value : ValuePtr) (ctx : IRContext OpCode) (block : BlockPtr) :
    Option OperationPtr :=
  match value with
  | .blockArgument _ => none
  | .opResult res =>
    if res.op.getParent! ctx ≠ some block ∧ (res.op.getOpType! ctx).isBodyOp ∧
        res.op.getNumOperands! ctx = 0 ∧ res.op.getNumRegions! ctx = 0 ∧
        res.op.getNumSuccessors! ctx = 0 then
      some res.op
    else none

/-- Add the operation captured by `value` (see `ValuePtr.capturedOp?`), if any, to `caps`. -/
@[expose]
def ValuePtr.addCaptured (ctx : IRContext OpCode) (block : BlockPtr)
    (caps : Array OperationPtr) (value : ValuePtr) : Array OperationPtr :=
  match value.capturedOp? ctx block with
  | some op => if op ∈ caps then caps else caps.push op
  | none => caps

/--
  The operations captured by the operations of `block` from `op` on, up to the first
  `linalg.yield` included, appended to `caps` in the order of their first use (see
  `ValuePtr.capturedOp?`). `fuel` bounds the number of operations visited.
-/
@[expose]
def OperationPtr.bodyCapturesFrom? (ctx : IRContext OpCode) (block : BlockPtr) :
    (fuel : Nat) → (op : OperationPtr) → (caps : Array OperationPtr) →
    Option (Array OperationPtr)
  | 0, _, _ => none
  | fuel + 1, op, caps =>
    let caps := (op.getOperands! ctx).foldl (ValuePtr.addCaptured ctx block) caps
    if op.getOpType! ctx = Linalg.yield then some caps
    else match op.getNextOp! ctx with
      | some next => OperationPtr.bodyCapturesFrom? ctx block fuel next caps
      | none => none

/--
  The body operation that rematerializes the captured operation `op` (see
  `ValuePtr.capturedOp?`) in a body program: it has the opcode, properties and result types of
  `op`, and no operands.
-/
@[expose]
def OperationPtr.rematBodyOp (ctx : IRContext OpCode) (op : OperationPtr) : BodyOp :=
  { kind := ⟨op.getOpType! ctx, op.getProperties! ctx (op.getOpType! ctx)⟩,
    resultTypes := op.getResultTypes! ctx, operands := #[] }

/--
  The body of `op` as a `BodyProgram`: `some p` if `op` has exactly one region, the region is a
  single block of body operations (`OpCode.isBodyOp`) followed by a `linalg.yield`, and every
  operand in the block is an argument of the block, a result of an earlier operation of the
  block, or a result of a body operation without operands defined outside of the block. The
  operations captured from outside of the block are rematerialized at the start of the program,
  in the order of their first use, followed by the operations of the block. This does not check
  the opcode of `op`.

  An operation captured from outside dominates `op` in a verified program and has no operands,
  so it is interpreted before `op`, with the result that its rematerialization computes.

  This is a static summary used by Puddle; the interpreter runs the region instead.
-/
@[expose]
def OperationPtr.bodyProgram? (op : OperationPtr) (ctx : IRContext OpCode) :
    Option BodyProgram := do
  guard (op.getNumRegions! ctx = 1)
  let region := op.getRegion! ctx 0
  let block ← region.getFirstBlock! ctx
  guard (region.getLastBlock! ctx = some block)
  let first ← block.getFirstOp! ctx
  let caps ← OperationPtr.bodyCapturesFrom? ctx block ctx.operations.size first #[]
  OperationPtr.bodyProgramFrom? ctx block ctx.operations.size first
    (caps.map (OperationPtr.rematBodyOp ctx)) caps

end Veir

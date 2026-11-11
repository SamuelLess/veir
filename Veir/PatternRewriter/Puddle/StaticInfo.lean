module

public import Veir.GlobalOpInfo
public import Veir.Interpreter.OpRegions
public import Veir.Dialects.Linalg.Interpreter
public import Veir.Dialects.Linalg.BodyProgramLemmas
public import Veir.Dialects.Linalg.Builder

public section

open CTree

/-!
  # Static information of matched operations

  Puddle matches an operation by its opcode, operands, result types and properties, and gives it
  semantics with its interpretation. Some operations, such as `linalg.generic`, also run their own
  regions, which Puddle does not match into. `OpStaticInfo` is a *Puddle-side* summary of what such
  an operation's interpretation depends on besides its properties and operands, e.g. the pure
  program that its body computes (`OperationPtr.bodyProgram?`).

  The interpreter does not use `OpStaticInfo`: it runs the regions. Puddle binds the static
  information of a matched operation (`MatchDecl.staticInfo`), and creates an operation with given
  static information (`CreateDecl.operationWithInfo`), checking at run time that the created
  operation has it.
-/

namespace Veir

/-- Static information about an operation that its Puddle semantics may depend on. -/
structure OpStaticInfo where
  /-- The types of the operands, e.g. for the shape of a tensor operand. -/
  operandTypes : Array TypeAttr := #[]
  /--
    For a `linalg.generic` whose body is a single block of pure operations followed by a
    `linalg.yield`, that body as a `BodyProgram` (see `OperationPtr.staticInfo!`). `none`
    otherwise, and for every other operation.
  -/
  bodyProgram? : Option BodyProgram := none
deriving Inhabited, Repr, DecidableEq

/--
  For a `linalg.generic` whose body only forwards block arguments, the block argument that
  each output yields: the body program has no operations and yields the block arguments `ks`
  (`BodyProgram.projection ks`). `none` otherwise, and for every other operation.
-/
@[expose]
def OpStaticInfo.bodyProjection? (info : OpStaticInfo) : Option (Array Nat) :=
  info.bodyProgram?.bind BodyProgram.projection?

/-- The static information of an operation whose body is the program of a projection. -/
@[simp]
theorem OpStaticInfo.bodyProjection?_mk_projection (operandTypes : Array TypeAttr)
    (ks : Array Nat) :
    (OpStaticInfo.mk operandTypes (some (.projection ks))).bodyProjection? = some ks := by
  simp [OpStaticInfo.bodyProjection?]

/--
  The static information of `op` in `ctx`.

  The body program of a `linalg.generic` is `BodyProgram.projection ks` if its body only yields
  its block arguments `ks` (`OperationPtr.bodyProjection?`), and otherwise the program that
  `OperationPtr.bodyProgram?` extracts, unless that program is a projection. So the information
  summarizes a body as a projection (`OpStaticInfo.bodyProjection?`) exactly when
  `OperationPtr.bodyProjection?` does (`OperationPtr.staticInfo!_bodyProjection?`), which is the
  case that the bridge to the interpreter covers.
-/
@[expose]
def OperationPtr.staticInfo! (op : OperationPtr) (ctx : IRContext OpCode) : OpStaticInfo where
  operandTypes := op.getOperandTypes! ctx
  bodyProgram? :=
    if op.getOpType! ctx = Linalg.generic then
      match op.bodyProjection? ctx with
      | some ks => some (.projection ks)
      | none => (op.bodyProgram? ctx).filter (·.projection?.isNone)
    else none

/--
  The static information of `op` summarizes its body as a projection only if `op` is a
  `linalg.generic` whose body `OperationPtr.bodyProjection?` summarizes as that projection.
-/
theorem OperationPtr.staticInfo!_bodyProjection? {op : OperationPtr} {ctx : IRContext OpCode}
    {ks : Array Nat} (h : (op.staticInfo! ctx).bodyProjection? = some ks) :
    op.getOpType! ctx = Linalg.generic ∧ op.bodyProjection? ctx = some ks := by
  simp only [OpStaticInfo.bodyProjection?, OperationPtr.staticInfo!,
    Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, hks⟩ := h
  split at hp
  · next hgen =>
    refine ⟨hgen, ?_⟩
    split at hp
    · next ks' hks' =>
      cases hp
      rw [BodyProgram.projection?_projection] at hks
      cases hks
      exact hks'
    · simp only [Option.filter_eq_some_iff] at hp
      simp [hks] at hp
  · cases hp

/--
  Create a detached operation with the static information `info`.

  Without a body program, this is an operation without regions. With a body program `p`, the
  operation must be a `linalg.generic`, which is created with a body built from `p`
  (`Linalg.createProgramGeneric`), whose block arguments have the element types of the operand
  types of `info` (`Linalg.bodyArgType?`). Returns `none` if an operand is out of bounds, or if
  another operation is given a body program.

  The created operation is meant to have the static information `info`
  (`OperationPtr.staticInfo!`). This is not proved: `Puddle.CreateDecl.run` checks it.
-/
def OpStaticInfo.createOp (ctx : WfIRContext OpCode) (opCode : OpCode)
    (resultTypes : Array TypeAttr) (operands : Array ValuePtr) (properties : propertiesOf opCode)
    (info : OpStaticInfo) : Option (WfIRContext OpCode × OperationPtr) :=
  match info.bodyProgram? with
  | none =>
    if hoper : ∀ operand ∈ operands, operand.InBounds ctx.raw then
      WfRewriter.createOp ctx opCode resultTypes operands #[] #[] properties none hoper
    else none
  | some p =>
    match opCode, properties with
    | .linalg .generic, props =>
      match info.operandTypes.mapM Linalg.bodyArgType? with
      | some argTypes => Linalg.createProgramGeneric ctx props resultTypes operands argTypes p
      | none => none
    | _, _ => none

/--
  Opcode sets whose operations have static information. Puddle's execution is generic over
  the opcode set while `OperationPtr.staticInfo!` is specific to `OpCode`, so Puddle requires
  this class only where it computes the static information of a matched operation, or creates
  an operation with given static information.
-/
class HasStaticInfo (OpInfo : Type) [HasOpInfo OpInfo] where
  /-- The static information of an operation in a context. -/
  staticInfo : IRContext OpInfo → OperationPtr → OpStaticInfo
  /-- Create a detached operation that is meant to have the given static information. -/
  createOp : WfIRContext OpInfo → (opCode : OpInfo) → Array TypeAttr → Array ValuePtr →
    propertiesOf opCode → OpStaticInfo → Option (WfIRContext OpInfo × OperationPtr)

instance : HasStaticInfo OpCode where
  staticInfo ctx op := op.staticInfo! ctx
  createOp := OpStaticInfo.createOp

/-!
  ## Region semantics

  Puddle interprets an operation that runs its regions (`linalg.generic`) by handling its region
  calls (`OpRegionE`) with a summary of its body (see `Puddle.CTree.opSemantics`).
-/

/--
The handler of the region calls of an operation with the static information `info`: if its body
yields its block arguments `ks`, a call of its first region returns them
(`OpRegionE.projectionHandler ks`). Any other call is an error, e.g. every call of an operation
without regions, as for the real interpreter.
-/
@[expose]
def OpStaticInfo.regionHandler (info : OpStaticInfo) :
    (call : OpRegionEIn) → FunctionTree (OpRegionE call) :=
  match info.bodyProjection? with
  | some ks => OpRegionE.projectionHandler ks
  | none => fun _ => fail

/-- Opcodes whose interpretation runs their own regions. -/
@[expose]
def OpCode.runsRegions : OpCode → Bool
  | .linalg .generic => true
  | _ => false

/--
Puddle can interpret the operation `opCode` with the static information `info`: it does not run
its regions, or its body is summarized as yielding its block arguments.
-/
@[expose]
def OpStaticInfo.interprets (info : OpStaticInfo) (opCode : OpCode) : Bool :=
  !opCode.runsRegions || info.bodyProjection?.isSome

end Veir

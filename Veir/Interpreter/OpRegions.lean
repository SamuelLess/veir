module

public import Veir.Interpreter.CTree
public import Veir.Dialects.Linalg.OpInfo
public import Veir.Interpreter.Memory

public section

open CTree

/-!
  # Interface: CTree interpretation of operations that run their own regions

  An operation such as `linalg.generic` runs its region once per iteration point. Its
  dialect interpreter does not see the IR context, so it calls the `index`-th region of
  the *operation itself* through the context-free effect `OpRegionE`. The context-aware
  interpreter (`Veir.CTree.interpretOp`) handles `OpRegionE` by running
  `op.getRegion index` (`runRegion`). Puddle instead handles it with a *summary* of the
  region (`OpRegionE.projectionHandler ks`), and the bridge lemma relates the two for a
  region that `OperationPtr.bodyProjection?` summarizes as `some ks`.

  `Linalg.interpretGenericCTree` is implemented in `Veir.Dialects.Linalg.Interpreter`, the
  lemmas relating it to the summary are in `Veir.Dialects.Linalg.InterpreterCTreeLemmas` and
  `Veir.Dialects.Linalg.Bridge`.
-/

namespace Veir

/-- A call of the `index`-th region of the interpreted operation (input type). -/
structure OpRegionEIn where
  index : Nat
  values : Array RuntimeValue
  memory : MemoryState

/-- A region call returns the final memory and the values yielded by the region. -/
abbrev OpRegionE (_ : OpRegionEIn) : Type := MemoryState × Array RuntimeValue

/-- Trees of an operation that may call its own regions. -/
abbrev OpRegionTree (α : Type) :=
  CTree (OpRegionE ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) FreezeC α

/-- Call the `index`-th region of the interpreted operation. -/
def callOpRegion (index : Nat) (values : Array RuntimeValue) (memory : MemoryState) :
    OpRegionTree (MemoryState × Array RuntimeValue) :=
  CTree.trigger (SubE := OpRegionE) ⟨index, values, memory⟩

/--
  Handle the region calls of `t` with `h`, keeping its other effects `E`, such as the function
  calls, errors and UB of an `OpRegionTree`, as effects.
  For example, `OpRegionTree.handle (OpRegionE.projectionHandler ks) t` is a `FunctionTree`.
-/
@[expose]
def OpRegionTree.handle {EIn FIn} {E : EIn → Type} {F : FIn → Type} [E -< F]
    (h : (call : OpRegionEIn) → CTree F FreezeC (OpRegionE call)) {α : Type}
    (t : CTree (OpRegionE ⊕ₑ E) FreezeC α) : CTree F FreezeC α :=
  CTree.interp (fun
    | .inl call => h call
    | .inr e => CTree.trigger (SubE := E) e) t

/--
  The handler of the region calls of an operation whose only region yields its block
  arguments `ks` (as summarized by `OperationPtr.bodyProjection?`): calling region `0`
  with `values` returns `ks.map (values[·])` and leaves the memory unchanged. Any other
  call is an error.
-/
@[expose]
def OpRegionE.projectionHandler (ks : Array Nat) :
    (call : OpRegionEIn) → FunctionTree (OpRegionE call)
  | ⟨0, values, memory⟩ =>
    if ks.all (· < values.size) then pure (memory, ks.map (values[·]!)) else fail
  | _ => fail

/--
  The handler of the region calls of an operation whose only region computes the pure function
  `body` of its block arguments: calling region `0` with `values` returns `body values` and
  leaves the memory unchanged, with the failures and UB of `body`. Any other call is an error.

  `OpRegionE.projectionHandler ks` is the instance of a body that yields its block arguments
  (`Linalg.projectionHandler_eq_bodyHandler`), and the handler of a body program
  (`BodyProgram`) is the instance of its evaluation (`OpRegionE.programHandler`).
-/
@[expose]
def OpRegionE.bodyHandler (body : Array RuntimeValue → Interp (Array RuntimeValue)) :
    (call : OpRegionEIn) → FunctionTree (OpRegionE call)
  | ⟨0, values, memory⟩ => monadLift ((body values).map (memory, ·))
  | _ => fail

/-- Two trees have the same behaviors: each simulates the other, with equal results. -/
@[expose]
def CTree.Equiv {EIn CIn} {E : EIn → Type} {C : CIn → Type} [HasUB EIn] {α : Type}
    (t u : CTree E C α) : Prop :=
  Sim Eq t u ∧ Sim Eq u t

/--
  The block arguments that the body of `op` yields: `some ks` iff `op` has exactly one
  region, the region is a single block holding only a `linalg.yield`, and its `j`-th operand
  is the block argument `ks[j]` of that block. This does not check the opcode of `op`.

  This is a static summary used by Puddle; the interpreter runs the region instead.
-/
@[expose]
def OperationPtr.bodyProjection? (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (Array Nat) := do
  guard (op.getNumRegions! ctx = 1)
  let region := op.getRegion! ctx 0
  let block ← region.getFirstBlock! ctx
  guard (region.getLastBlock! ctx = some block)
  let yieldOp ← block.getFirstOp! ctx
  guard (block.getLastOp! ctx = some yieldOp)
  guard (yieldOp.getOpType! ctx = Linalg.yield)
  (yieldOp.getOperands! ctx).mapM fun
    | .blockArgument arg =>
      if arg.block = block ∧ arg.index < block.getNumArguments! ctx then some arg.index
      else none
    | .opResult _ => none

end Veir

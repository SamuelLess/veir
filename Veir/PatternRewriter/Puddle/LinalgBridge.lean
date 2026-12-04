module

public import Veir.PatternRewriter.Puddle.CTreeSemantics
public import Veir.Dialects.Linalg.Bridge

/-!
  # Puddle's semantics of a `linalg.generic` and the interpreter

  Puddle interprets a matched `linalg.generic` whose body yields its block arguments `ks` with
  its CTree interpretation, its region calls handled by `OpRegionE.projectionHandler ks`
  (`Puddle.CTree.opSemantics`). The real interpreter runs the region instead.

  For the root of a pattern, lifting `Puddle.CTree.Pattern.Valid` to the interpreter needs that
  the real interpreter has all behaviors of Puddle's semantics: the target refines Puddle's
  source, which then refines the real source (`CTree.Sim.trans_rel`). This file proves that
  direction for the static information that a run binds (`OperationPtr.staticInfo!`):
  `Puddle.CTree.opSemantics_sim_interpretOp`. On a region call whose block arguments cannot be
  set, the real interpreter fails where the summary returns; this direction admits it, as a
  failing source admits any target.

  The converse direction, needed for a *created* `linalg.generic`, is open: it needs that the
  block arguments can be set at every iteration point (`Linalg.interpretOp_generic_equiv`).
  No lifting statement covers roots with regions yet (`Pattern.compileKeepOp`).
-/

open CTree

namespace Veir.Puddle.CTree

public section

/--
  **Bridge, refinement direction.** Let `op` be a `linalg.generic` whose static information
  summarizes its body as yielding the block arguments `ks`, and whose `linalg.yield` has no
  results (as the verifier ensures). Then the real interpreter has all behaviors of Puddle's
  semantics of `op`, with its results set in the variables of `state`: it does the same, or
  fails.
-/
theorem opSemantics_sim_interpretOp {ctx : WfIRContext OpCode} {op : OperationPtr}
    (hop : op.InBounds ctx.raw) (hgen : op.getOpType! ctx.raw = .linalg .generic)
    {ks : Array Nat} (hks : (op.staticInfo! ctx.raw).bodyProjection? = some ks)
    (hres : ∀ block yieldOp, Linalg.ProjectionBody ctx.raw op ks block yieldOp →
      yieldOp.getNumResults! ctx.raw = 0)
    {state : InterpreterState ctx} {operands : Array RuntimeValue}
    (hops : state.variables.getOperandValues op = some operands) :
    Sim Eq
      (opSemantics (.linalg .generic) (op.getProperties! ctx.raw (OpCode.linalg .generic))
          (op.staticInfo! ctx.raw) (op.getResultTypes! ctx.raw) operands state.memory >>=
        fun (results, mem, action) =>
          match state.variables.setResultValues? op results hop with
          | some variables => (pure (⟨variables, mem⟩, action) : FunctionTree _)
          | none => fail)
      (interp_mrec (CTree.interpretRegion.handler @CTree.interpretRegionOp')
        (CTree.interpretOp @CTree.interpretRegionOp' op state hop)) := by
  obtain ⟨block, yieldOp, hpb⟩ :=
    Linalg.bodyProjection?_eq_some (OperationPtr.staticInfo!_bodyProjection? hks).2
  have hsummary := Linalg.interpretOp_generic_sim hpb hop (hres _ _ hpb) hgen hops
  have hequiv := (opSemantics_generic_equiv hks (props := op.getProperties! ctx.raw
    (OpCode.linalg .generic)) (op.getResultTypes! ctx.raw) operands state.memory).1
  refine sim_trans (RS := Eq) (RT := Eq) ?_ hsummary fun _ _ _ h h' => h.trans h'
  unfold Linalg.genericSummary
  exact Veir.Sim.bind' hequiv fun _ => Sim.refl Eq (fun _ => rfl) _

end

end Veir.Puddle.CTree

module

public import Veir.Dialects.Linalg.InterpreterCTreeLemmas
public import Veir.Interpreter.CTreeInterpreter
public import Veir.Interpreter.Lemmas
import all Veir.Interpreter.CTree
import all Veir.Interpreter.OpRegions
import all Veir.IR.OpCode
import all Veir.Interpreter.VariableState
import all Veir.Interpreter.CTreeInterpreter

public section

/-!
  # Bridge: running a projection region is the projection summary

  For an operation whose region `OperationPtr.bodyProjection?` summarizes as yielding the
  block arguments `ks`, running the region with the CTree interpreter returns the arguments
  `ks` (`interpretRegion_of_projectionBody`). Hence the region calls of a `linalg.generic`
  under the real interpreter behave like `OpRegionE.projectionHandler ks`, and its real
  semantics agrees with the pure model `Linalg.interpretGeneric ks`.
-/

open CTree

namespace Veir.Linalg

/-- The structure of the region of `op` that `bodyProjection? = some ks` summarizes. -/
structure ProjectionBody (ctx : IRContext OpCode) (op : OperationPtr) (ks : Array Nat)
    (block : BlockPtr) (yieldOp : OperationPtr) : Prop where
  numRegions : op.getNumRegions! ctx = 1
  firstBlock : (op.getRegion! ctx 0).getFirstBlock! ctx = some block
  firstOp : block.getFirstOp! ctx = some yieldOp
  opType : yieldOp.getOpType! ctx = .linalg .yield
  operands : yieldOp.getOperands! ctx = ks.map fun k => .blockArgument ⟨block, k⟩
  lt : ∀ k ∈ ks, k < block.getNumArguments! ctx

private theorem mapM_projection {block : BlockPtr} {n : Nat} :
    ∀ (l : List ValuePtr) (ks : List Nat), l.mapM (fun
      | .blockArgument arg =>
        if arg.block = block ∧ arg.index < n then some arg.index else none
      | .opResult _ => none) = some ks →
    l = ks.map (fun k => .blockArgument ⟨block, k⟩) ∧ ∀ k ∈ ks, k < n
  | [], ks, h => by simp at h; subst h; simp
  | v :: l, ks, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨k, hk, ks', hks', rfl⟩ := h
    obtain ⟨ih1, ih2⟩ := mapM_projection l ks' hks'
    rcases v with _ | ⟨b, i⟩
    · simp at hk
    · simp only at hk
      split at hk
      · next hb =>
        cases hk
        obtain ⟨rfl, hi⟩ := hb
        refine ⟨by simp [ih1], ?_⟩
        intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact hi
        · exact ih2 k hk
      · cases hk

theorem bodyProjection?_eq_some {ctx : IRContext OpCode} {op : OperationPtr} {ks : Array Nat}
    (h : op.bodyProjection? ctx = some ks) :
    ∃ block yieldOp, ProjectionBody ctx op ks block yieldOp := by
  simp only [OperationPtr.bodyProjection?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    guard] at h
  obtain ⟨_, h1, block, hb, _, _, yieldOp, hy, _, _, _, h4, hm⟩ := h
  split at h1 <;> try cases h1
  split at h4 <;> try cases h4
  rw [Array.mapM_eq_mapM_toList] at hm
  simp only [Functor.map, Option.map_eq_some_iff] at hm
  obtain ⟨ks', hks', rfl⟩ := hm
  obtain ⟨hops, hlt⟩ := mapM_projection _ _ hks'
  rename_i hn ht
  refine ⟨block, yieldOp, ⟨hn, hb, hy, ht.trans rfl, ?_, ?_⟩⟩
  · apply Array.ext'
    simp [hops]
  · simpa using hlt

/-- The yield of a projection region reads the block arguments `ks`. -/
theorem getOperandValues_of_projectionBody {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    {vs vs' : VariableState ctx} {values : Array RuntimeValue} {hb : block.InBounds ctx.raw}
    (hset : vs.setArgumentValues? block values hb = some vs') :
    vs'.getOperandValues yieldOp = some (ks.map (values[·]!)) := by
  simp only [VariableState.getOperandValues, hpb.operands, Array.mapM_eq_mapM_toList,
    Array.toList_map]
  have : ∀ l : List Nat, (∀ k ∈ l, k < block.getNumArguments! ctx.raw) →
      (l.map fun k => ValuePtr.blockArgument ⟨block, k⟩).mapM vs'.getVar? =
        some (l.map (values[·]!)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons k l ih =>
      have hk := VariableState.getVar?_getArgument_of_setArgumentValues?
        (hl k (by simp)) hset
      simp only [BlockPtr.getArgument_def] at hk
      simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
      rw [show ValuePtr.blockArgument ⟨block, k⟩ = ((⟨block, k⟩ : BlockArgumentPtr) : ValuePtr)
        from rfl, hk, ih (fun k' hk' => hl k' (by simp [hk']))]
      rfl
  rw [this _ (fun k hk => hpb.lt k (by simpa using hk))]
  simp only [Functor.map, Option.map_some, Option.some.injEq]
  apply Array.ext'
  simp

/-- `linalg.yield` returns its operands. -/
theorem interpretRegionOp'_yield {opType : OpCode} (h : opType = .linalg .yield)
    (properties : IsOpCode.propertiesOf opType) (resultTypes operandTypes : Array TypeAttr)
    (operands : Array RuntimeValue) (blockOperands : Array BlockPtr) (mem : MemoryState)
    (regions : Array RegionPtr) :
    CTree.interpretRegionOp' opType properties resultTypes operandTypes operands blockOperands
      mem regions = pure (#[], mem, some (.return operands)) := by
  subst h
  simp [CTree.interpretRegionOp', CTree.interpretOp']

theorem setResultValues?_of_numResults_eq_zero {ctx : WfIRContext OpCode} {op : OperationPtr}
    {vs : VariableState ctx} {hin : op.InBounds ctx.raw} (h : op.getNumResults! ctx.raw = 0) :
    vs.setResultValues? op #[] hin = some vs := by
  have loop : ∀ i (hi : i ≤ op.getNumResults! ctx.raw) (hs : (#[] : Array RuntimeValue).size =
      op.getNumResults! ctx.raw), i = 0 →
      VariableState.setResultValues?_loop vs op #[] i hin hi hs = some vs := by
    rintro i hi hs rfl
    rfl
  unfold VariableState.setResultValues?
  split
  · exact loop _ _ _ h
  · simp_all

@[simp]
theorem handle_pure {FIn : Type} {F : FIn → Type} [(CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) -< F]
    (h : (call : OpRegionEIn) → CTree F FreezeC (OpRegionE call)) {α : Type} (a : α) :
    OpRegionTree.handle h (pure a : OpRegionTree α) = pure a :=
  interp_pure _ a

/-- A `linalg.yield` without results returns its operands and keeps the state. -/
theorem interpretOp_yield {ctx : WfIRContext OpCode} {yieldOp : OperationPtr}
    (hy : yieldOp.InBounds ctx.raw) (htype : yieldOp.getOpType! ctx.raw = .linalg .yield)
    (hres : yieldOp.getNumResults! ctx.raw = 0) {state : InterpreterState ctx}
    {operands : Array RuntimeValue}
    (hops : state.variables.getOperandValues yieldOp = some operands) :
    CTree.interpretOp @CTree.interpretRegionOp' yieldOp state hy =
      pure (state, some (.return operands)) := by
  have htype' : yieldOp.getOpType ctx.raw hy = .linalg .yield := by
    rw [← OperationPtr.getOpType!_eq_getOpType]
    exact htype
  unfold CTree.interpretOp
  simp only [hops, interpretRegionOp'_yield htype', handle_pure, interp_pure, LawfulMonad.pure_bind,
    setResultValues?_of_numResults_eq_zero hres]

theorem ProjectionBody.region_inBounds {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) : (op.getRegion! ctx.raw 0).InBounds ctx.raw := by
  have := hpb.numRegions
  grind

theorem ProjectionBody.block_inBounds {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) : block.InBounds ctx.raw := by
  have := hpb.region_inBounds hop
  have := hpb.firstBlock
  grind

theorem ProjectionBody.yield_inBounds {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) : yieldOp.InBounds ctx.raw := by
  have := hpb.block_inBounds hop
  have := hpb.firstOp
  grind

theorem interpretCFG.iter_entry {ctx : WfIRContext OpCode} {block : BlockPtr}
    {yieldOp : OperationPtr} (hb : block.InBounds ctx.raw)
    (hfirst : block.getFirstOp! ctx.raw = some yieldOp) (hy : yieldOp.InBounds ctx.raw)
    (values : Array RuntimeValue) (state : InterpreterState ctx) :
    CTree.interpretCFG.iter @CTree.interpretRegionOp' (.inl (⟨block, hb⟩, values)) state =
      match state.variables.setArgumentValues? block values hb with
      | some vars => pure (.inl (.inr ⟨yieldOp, hy⟩, ⟨vars, state.memory⟩))
      | none => fail := by
  rw [BlockPtr.getFirstOp!_eq_getFirstOp hb] at hfirst
  unfold CTree.interpretCFG.iter
  simp only
  by_cases hsize : values.size = block.getNumArguments ctx.raw
  · simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ite_false]
    cases hset : state.variables.setArgumentValues? block values hb with
    | none => simp
    | some vars =>
      simp only
      split
      · next firstOp hfirst' =>
        rw [hfirst] at hfirst'
        cases hfirst'
        rfl
      · next hfirst' => simp_all
  · have hnone : state.variables.setArgumentValues? block values hb = none := by
      unfold VariableState.setArgumentValues?
      rw [← BlockPtr.getNumArguments!_eq_getNumArguments hb] at hsize
      simp [hsize]
    have : (values.size != block.getNumArguments ctx.raw) = true := by simpa using hsize
    simp only [this, ite_true, hnone]

theorem interpretCFG.iter_yield {ctx : WfIRContext OpCode} {yieldOp : OperationPtr}
    (hy : yieldOp.InBounds ctx.raw) (htype : yieldOp.getOpType! ctx.raw = .linalg .yield)
    (hres : yieldOp.getNumResults! ctx.raw = 0) {state : InterpreterState ctx}
    {operands : Array RuntimeValue}
    (hops : state.variables.getOperandValues yieldOp = some operands) :
    CTree.interpretCFG.iter @CTree.interpretRegionOp' (.inr ⟨yieldOp, hy⟩) state =
      pure (.inr (state, operands)) := by
  unfold CTree.interpretCFG.iter
  simp only [interpretOp_yield hy htype hres hops, LawfulMonad.pure_bind]

/--
  Running the CFG of a projection region with the block arguments `values` returns the
  arguments `ks`, with the block arguments set, if they can be set.
-/
theorem interpretCFG_of_projectionBody {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) (hres : yieldOp.getNumResults! ctx.raw = 0)
    (values : Array RuntimeValue) (state : InterpreterState ctx) :
    CTree.interpretCFG @CTree.interpretRegionOp' (op.getRegion! ctx.raw 0) values state
        (hpb.region_inBounds hop) =
      match state.variables.setArgumentValues? block values (hpb.block_inBounds hop) with
      | some vars => CTree.tau1 (pure (⟨vars, state.memory⟩, ks.map (values[·]!)))
      | none => fail := by
  unfold CTree.interpretCFG
  split
  · next firstBlock hfirst =>
    have : firstBlock = block := by
      have := hpb.firstBlock
      rw [RegionPtr.getFirstBlock!_eq_getFirstBlock (hpb.region_inBounds hop), hfirst] at this
      exact Option.some.inj this
    subst this
    rw [iter_unfold]
    simp only
    rw [interpretCFG.iter_entry _ hpb.firstOp (hpb.yield_inBounds hop)]
    cases hset : state.variables.setArgumentValues? firstBlock values (hpb.block_inBounds hop) with
    | none => simp
    | some vars =>
      simp only [LawfulMonad.pure_bind]
      rw [iter_unfold]
      simp only
      rw [interpretCFG.iter_yield (hpb.yield_inBounds hop) hpb.opType hres
        (getOperandValues_of_projectionBody hpb hset)]
      simp only [LawfulMonad.pure_bind]
  · next hfirst =>
    have := hpb.firstBlock
    rw [RegionPtr.getFirstBlock!_eq_getFirstBlock (hpb.region_inBounds hop)] at this
    simp_all

/--
  Running a projection region with the block arguments `values` returns the arguments `ks`,
  with the block arguments set (`vars`) and unchanged memory.
-/
theorem interpretRegion_of_projectionBody {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) (hres : yieldOp.getNumResults! ctx.raw = 0)
    {values : Array RuntimeValue} {state : InterpreterState ctx} {vars : VariableState ctx}
    (hset : state.variables.setArgumentValues? block values (hpb.block_inBounds hop) = some vars) :
    CTree.Equiv (CTree.interpretRegion @CTree.interpretRegionOp' (op.getRegion! ctx.raw 0) values
        state (hpb.region_inBounds hop))
      (pure (⟨vars, state.memory⟩, ks.map (values[·]!))) := by
  simp only [CTree.interpretRegion, mrec_eq, CTree.interpretRegion.handler,
    interpretCFG_of_projectionBody hpb hop hres, hset, interp_mrec_tau1, interp_mrec_pure]
  exact CTree.Equiv.tau1_left (CTree.Equiv.tau1_left (CTree.Equiv.refl _))

/--
  The region calls of `op` as `CTree.interpretOp` handles them, before the regions are run:
  a call of a region of `op` runs that region with the variables `variables`. Like
  `CTree.interpretOp`, this is generic in the effects `E` of the operation interpreter.
-/
@[expose]
def handleOpRegions {EIn : Type} {E : EIn → Type} [ErrorE -< E] {ctx : WfIRContext OpCode}
    (op : OperationPtr) (inBounds : op.InBounds ctx.raw) (variables : VariableState ctx)
    {α : Type} (t : CTree (OpRegionE ⊕ₑ E) FreezeC α) :
    RegionTree E ctx (InterpreterState ctx) α :=
  CTree.interp (CTree.withVariables variables)
    (OpRegionTree.handle (CTree.opRegionHandler op inBounds) t)

/-- The real interpretation of the region calls of `op` in the CTree interpreter. -/
@[expose]
def runOpRegions {ctx : WfIRContext OpCode} (op : OperationPtr) (inBounds : op.InBounds ctx.raw)
    (variables : VariableState ctx) {α : Type} (t : OpRegionTree α) : FunctionTree α :=
  CTree.interp_mrec (CTree.interpretRegion.handler @CTree.interpretRegionOp')
    (handleOpRegions op inBounds variables t)

private theorem runOpRegions_callOpRegion_eq {ctx : WfIRContext OpCode}
    {op yieldOp : OperationPtr} {block : BlockPtr} {ks : Array Nat}
    (hpb : ProjectionBody ctx.raw op ks block yieldOp) (hop : op.InBounds ctx.raw)
    (variables : VariableState ctx) (args : Array RuntimeValue) (mem : MemoryState) :
    runOpRegions op hop variables (callOpRegion 0 args mem) =
      CTree.tau1 (interp_mrec (CTree.interpretRegion.handler @CTree.interpretRegionOp')
        (CTree.interpretCFG @CTree.interpretRegionOp' (op.getRegion! ctx.raw 0) args
          ⟨variables, mem⟩ (hpb.region_inBounds hop)) >>= fun x =>
        CTree.tau1 (CTree.tau1 (CTree.tau1 (CTree.tau1 (CTree.tau1 (CTree.tau1
          (pure (x.1.memory, x.2)))))))) := by
  simp only [runOpRegions, handleOpRegions, Linalg.handle_callOpRegion, CTree.opRegionHandler, hpb.numRegions,
    Nat.zero_lt_one, dite_true, runRegion, interp_bind, CTree.withVariables,
    Subeffect.mapEff_eq_inl, Subeffect.mapEff_eq_self, Subeffect.mapCont, Subeffect.map_eq_inl,
    Subeffect.map_eq_self, interp_pure, interp_tau1, LawfulMonad.pure_bind, interp_mrec_bind,
    CTree.trigger_def, interp_mrec_vis_inl, CTree.interpretRegion.handler, CTree.ret_pure,
    interp_mrec_tau1, interp_mrec_pure, id, interp_vis, _root_.bind_pure, tau1_bind,
    LawfulMonad.bind_assoc]

/--
  Under the real interpreter, a call of the projection region with block arguments `args`
  that can be set returns the arguments `ks`, with unchanged memory.
-/
theorem runOpRegions_callOpRegion {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) (hres : yieldOp.getNumResults! ctx.raw = 0)
    (variables : VariableState ctx) (args : Array RuntimeValue) (mem : MemoryState)
    {vars : VariableState ctx}
    (hset : variables.setArgumentValues? block args (hpb.block_inBounds hop) = some vars) :
    CTree.Equiv (runOpRegions op hop variables (callOpRegion 0 args mem))
      (pure (mem, ks.map (args[·]!))) := by
  rw [runOpRegions_callOpRegion_eq hpb hop]
  simp only [interpretCFG_of_projectionBody hpb hop hres, hset, interp_mrec_tau1,
    interp_mrec_pure, tau1_bind, LawfulMonad.pure_bind]
  repeat apply CTree.Equiv.tau1_left
  exact CTree.Equiv.refl _

/-- Under the real interpreter, a call of the projection region whose arguments cannot be set
  fails. -/
theorem runOpRegions_callOpRegion_of_none {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) (hres : yieldOp.getNumResults! ctx.raw = 0)
    (variables : VariableState ctx) (args : Array RuntimeValue) (mem : MemoryState)
    (hset : variables.setArgumentValues? block args (hpb.block_inBounds hop) = none)
    (u : FunctionTree (MemoryState × Array RuntimeValue)) :
    Sim Eq u (runOpRegions op hop variables (callOpRegion 0 args mem)) := by
  rw [runOpRegions_callOpRegion_eq hpb hop]
  simp only [interpretCFG_of_projectionBody hpb hop hres, hset,
    (CTreeMorphism.interp_mrec (CTree.interpretRegion.handler @CTree.interpretRegionOp')).fail,
    fail_bind]
  exact Sim.tau1_right (sim_fail _ _)

/-- Setting the block arguments of a block needs one value per block argument. -/
theorem VariableState.size_eq_of_setArgumentValues?_eq_some {ctx : WfIRContext OpCode}
    {variables vars : VariableState ctx} {block : BlockPtr} {args : Array RuntimeValue}
    {hb : block.InBounds ctx.raw} (h : variables.setArgumentValues? block args hb = some vars) :
    args.size = block.getNumArguments! ctx.raw := by
  unfold VariableState.setArgumentValues? at h
  split at h
  · assumption
  · cases h

/-- On block arguments that can be set, the projection handler returns the arguments `ks`. -/
theorem ProjectionBody.projectionHandler_of_setArgumentValues? {ctx : WfIRContext OpCode}
    {op yieldOp : OperationPtr} {block : BlockPtr} {ks : Array Nat}
    (hpb : ProjectionBody ctx.raw op ks block yieldOp) (hop : op.InBounds ctx.raw)
    {variables vars : VariableState ctx} {args : Array RuntimeValue} {mem : MemoryState}
    (hset : variables.setArgumentValues? block args (hpb.block_inBounds hop) = some vars) :
    OpRegionE.projectionHandler ks ⟨0, args, mem⟩ = pure (mem, ks.map (args[·]!)) := by
  have hsize := VariableState.size_eq_of_setArgumentValues?_eq_some hset
  have hall : (ks.all (· < args.size)) = true := by
    rw [Array.all_eq_true]
    intro i hi
    simpa [hsize] using hpb.lt _ (Array.getElem_mem hi)
  simp only [OpRegionE.projectionHandler, hall, ite_true]

/--
  Under the real interpreter, the region calls of an operation with a projection region are
  refined by `OpRegionE.projectionHandler ks`: they return the same, or fail.
-/
theorem projectionHandler_sim_runOpRegions {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) (hres : yieldOp.getNumResults! ctx.raw = 0)
    (variables : VariableState ctx) (args : Array RuntimeValue) (mem : MemoryState) :
    Sim Eq (OpRegionE.projectionHandler ks ⟨0, args, mem⟩)
      (runOpRegions op hop variables (callOpRegion 0 args mem)) := by
  cases hset : variables.setArgumentValues? block args (hpb.block_inBounds hop) with
  | none => exact runOpRegions_callOpRegion_of_none hpb hop hres variables args mem hset _
  | some vars =>
    rw [hpb.projectionHandler_of_setArgumentValues? hop hset]
    exact (runOpRegions_callOpRegion hpb hop hres variables args mem hset).2

/--
  Under the real interpreter, the region calls of an operation with a projection region with
  block arguments that can be set are equivalent to `OpRegionE.projectionHandler ks`.
-/
theorem runOpRegions_equiv_projectionHandler {ctx : WfIRContext OpCode}
    {op yieldOp : OperationPtr} {block : BlockPtr} {ks : Array Nat}
    (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) (hres : yieldOp.getNumResults! ctx.raw = 0)
    (variables : VariableState ctx) (args : Array RuntimeValue) (mem : MemoryState)
    (hset : (variables.setArgumentValues? block args (hpb.block_inBounds hop)).isSome) :
    CTree.Equiv (runOpRegions op hop variables (callOpRegion 0 args mem))
      (OpRegionE.projectionHandler ks ⟨0, args, mem⟩) := by
  obtain ⟨vars, hvars⟩ := Option.isSome_iff_exists.mp hset
  rw [hpb.projectionHandler_of_setArgumentValues? hop hvars]
  exact runOpRegions_callOpRegion hpb hop hres variables args mem hvars

/-! ## The real semantics of a `linalg.generic` with a projection region -/

/-- `runOpRegions` is a morphism. -/
theorem runOpRegions_morphism {ctx : WfIRContext OpCode} (op : OperationPtr)
    (hop : op.InBounds ctx.raw) (variables : VariableState ctx) :
    CTreeMorphism (OpRegionE ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))
      (fun t => runOpRegions op hop variables t) :=
  (CTreeMorphism.handle (E₂ := RunRegionE ctx MemoryState) _).comp
    ((CTreeMorphism.interp (CTree.withVariables variables)
      (fun k => by
        show CTree.withVariables variables (Sum.inr (Sum.inr (Sum.inl ErrorEIn.mk))) >>= k = _
        simp only [CTree.withVariables, CTree.trigger_def, bind_vis]
        exact (fail_eq_vis (G := RunRegionE ctx (InterpreterState ctx) ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) _).symm)
      (fun k => by
        show CTree.withVariables variables (Sum.inr (Sum.inr (Sum.inr UBEIn.mk))) >>= k = _
        simp only [CTree.withVariables, CTree.trigger_def, bind_vis]
        exact (ub_eq_vis (G := RunRegionE ctx (InterpreterState ctx) ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) _).symm)).comp
      (CTreeMorphism.interp_mrec (CTree.interpretRegion.handler @CTree.interpretRegionOp')))

private theorem interpretRegionOp'_getProperties {ctx : IRContext OpCode} {op : OperationPtr}
    (hop : op.InBounds ctx) (c : OpCode) (h : c = OpCode.linalg .generic)
    (hc : op.getOpType! ctx = c) (resultTypes operandTypes : Array TypeAttr)
    (operands : Array RuntimeValue) (blockOperands : Array BlockPtr) (mem : MemoryState)
    (regions : Array RegionPtr) :
    CTree.interpretRegionOp' c (op.getProperties ctx c hop hc) resultTypes operandTypes operands
      blockOperands mem regions =
      Linalg.interpretGenericCTree (op.getProperties! ctx (OpCode.linalg .generic)) resultTypes
        operandTypes operands mem := by
  subst h
  rw [OperationPtr.getProperties!_eq_getProperties (opCode := OpCode.linalg .generic) hop
    ((ofDialect_hasDialectRefl OpCode _).symm ▸ hc)]
  rfl

/--
  The real semantics of a `linalg.generic` whose region yields its block arguments `ks` is
  related by `S` to the pure model `interpretGeneric ks`, if the real region calls are related
  to `OpRegionE.projectionHandler ks` by `S` on the block arguments that satisfy `P`, and `P`
  holds at every iteration point, by an invariant `Inv` of the loop (`LoopInv`, see
  `interpretGenericCTree_rel_body`).
-/
theorem interpretOp_generic_rel {S : ∀ {α : Type}, FunctionTree α → FunctionTree α → Prop} (hS : TreeRel S)
    {ctx : WfIRContext OpCode} {op : OperationPtr} {ks : Array Nat}
    (hop : op.InBounds ctx.raw) (hgen : op.getOpType! ctx.raw = OpCode.linalg .generic)
    {state : InterpreterState ctx} {operands : Array RuntimeValue}
    (hops : state.variables.getOperandValues op = some operands)
    (P : Array RuntimeValue → Prop) (Inv : Array (Data.Tensor RuntimeValue) → Prop)
    (hcall : ∀ args mem, P args →
      S (runOpRegions op hop state.variables (callOpRegion 0 args mem))
        (OpRegionE.projectionHandler ks ⟨0, args, mem⟩))
    (hinv : LoopInv (op.getProperties! ctx.raw (OpCode.linalg .generic))
      (op.getOperandTypes! ctx.raw) operands (projectionBody ks) P Inv) :
    S (interp_mrec (CTree.interpretRegion.handler @CTree.interpretRegionOp')
        (CTree.interpretOp @CTree.interpretRegionOp' op state hop))
      (monadLift ((Linalg.interpretGeneric (op.getProperties! ctx.raw (OpCode.linalg .generic))
          (op.getResultTypes! ctx.raw) (op.getOperandTypes! ctx.raw) ks operands).map
          (·, state.memory, none)) >>= fun (results, mem, action) =>
        match state.variables.setResultValues? op results hop with
        | some variables => pure (⟨variables, mem⟩, action)
        | none => fail) := by
  have hgen' : op.getOpType ctx.raw hop = OpCode.linalg .generic := by
    rw [← OperationPtr.getOpType!_eq_getOpType]
    exact hgen
  unfold CTree.interpretOp
  simp only [hops]
  erw [interpretRegionOp'_getProperties hop _ hgen']
  rw [
    ← OperationPtr.getResultTypes!_eq_getResultTypes hop,
    ← OperationPtr.getOperandTypes!_eq_getOperandTypes hop,
    (CTreeMorphism.interp_mrec (CTree.interpretRegion.handler @CTree.interpretRegionOp')).bind]
  simp only [projectionHandler_eq_bodyHandler] at hcall
  refine hS.bind (interpretGenericCTree_rel_body hS (runOpRegions_morphism op hop state.variables)
    P Inv hcall hinv) fun ⟨results, mem, action⟩ => ?_
  simp only
  cases state.variables.setResultValues? op results hop with
  | some vars =>
    simp only [interp_mrec_pure]
    exact hS.refl _
  | none =>
    simp only
      [(CTreeMorphism.interp_mrec (CTree.interpretRegion.handler @CTree.interpretRegionOp')).fail]
    exact hS.refl _

/--
  The result of a `linalg.generic` according to the pure model `interpretGeneric ks`, given its
  operand values `operands`: its results are set in the variables of `state`.
-/
@[expose]
def genericSummary {ctx : WfIRContext OpCode} (op : OperationPtr) (hop : op.InBounds ctx.raw)
    (ks : Array Nat) (state : InterpreterState ctx) (operands : Array RuntimeValue) :
    FunctionTree (InterpreterState ctx × Option ControlFlowAction) :=
  monadLift ((Linalg.interpretGeneric (op.getProperties! ctx.raw (OpCode.linalg .generic))
      (op.getResultTypes! ctx.raw) (op.getOperandTypes! ctx.raw) ks operands).map
      (·, state.memory, none)) >>= fun (results, mem, action) =>
    match state.variables.setResultValues? op results hop with
    | some variables => pure (⟨variables, mem⟩, action)
    | none => fail

/--
  **Bridge, refinement direction.** The real semantics of a `linalg.generic` whose region
  yields its block arguments `ks` (`ProjectionBody`, see `bodyProjection?_eq_some`) has all
  behaviors of the pure model `interpretGeneric ks`: it returns the same, or fails (when
  the block arguments do not conform to the types of the block, which a verified operation
  rules out).
-/
theorem interpretOp_generic_sim {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) (hres : yieldOp.getNumResults! ctx.raw = 0)
    (hgen : op.getOpType! ctx.raw = OpCode.linalg .generic)
    {state : InterpreterState ctx} {operands : Array RuntimeValue}
    (hops : state.variables.getOperandValues op = some operands) :
    Sim Eq (genericSummary op hop ks state operands)
      (interp_mrec (CTree.interpretRegion.handler @CTree.interpretRegionOp')
        (CTree.interpretOp @CTree.interpretRegionOp' op state hop)) :=
  interpretOp_generic_rel (S := fun t u => Sim Eq u t) TreeRel.sim_flip hop hgen hops
    (fun _ => True) (fun _ => True)
    (fun args mem _ => projectionHandler_sim_runOpRegions hpb hop hres state.variables args mem)
    LoopInv.trivial

/--
  **Bridge, equivalence.** The real semantics of a `linalg.generic` whose region yields its
  block arguments `ks` is equivalent to the pure model `interpretGeneric ks`, provided that the
  block arguments can be set at every iteration point: this is shown by an invariant `Inv` of
  the loop state of `interpretGeneric ks` (`LoopInv`).
-/
theorem interpretOp_generic_equiv {ctx : WfIRContext OpCode} {op yieldOp : OperationPtr}
    {block : BlockPtr} {ks : Array Nat} (hpb : ProjectionBody ctx.raw op ks block yieldOp)
    (hop : op.InBounds ctx.raw) (hres : yieldOp.getNumResults! ctx.raw = 0)
    (hgen : op.getOpType! ctx.raw = OpCode.linalg .generic)
    {state : InterpreterState ctx} {operands : Array RuntimeValue}
    (hops : state.variables.getOperandValues op = some operands)
    (Inv : Array (Data.Tensor RuntimeValue) → Prop)
    (hinv : LoopInv (op.getProperties! ctx.raw (OpCode.linalg .generic))
      (op.getOperandTypes! ctx.raw) operands (projectionBody ks)
      (fun args => (state.variables.setArgumentValues? block args (hpb.block_inBounds hop)).isSome)
      Inv) :
    CTree.Equiv (interp_mrec (CTree.interpretRegion.handler @CTree.interpretRegionOp')
        (CTree.interpretOp @CTree.interpretRegionOp' op state hop))
      (genericSummary op hop ks state operands) :=
  interpretOp_generic_rel TreeRel.equiv hop hgen hops
    (fun args => (state.variables.setArgumentValues? block args (hpb.block_inBounds hop)).isSome)
    Inv (fun args mem hset => runOpRegions_equiv_projectionHandler hpb hop hres state.variables
      args mem hset) hinv

end Veir.Linalg

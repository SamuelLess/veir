module

public import Veir.Dialects.Linalg.Interpreter
public import Veir.Interpreter.CTreeMorphism
import all Veir.Interpreter.OpRegions

public section

/-!
  # The CTree semantics of `linalg.generic` and its pure model

  `Linalg.interpretGenericCTree` runs region `0` of the operation at every iteration point,
  through `callOpRegion`, and `Linalg.interpretGeneric ks` is the same loop nest with a body
  that yields the block arguments `ks`. This file relates the CTree semantics to
  `Linalg.interpretGenericWith body` for any interpretation `Φ` of the region calls (a
  `CTreeMorphism`), provided that `Φ` behaves like `OpRegionE.bodyHandler body` on every region
  call (`interpretGenericCTree_rel_body`); `interpretGeneric ks` is the instance of
  `Linalg.projectionBody ks`.

  For `Φ` the projection handler itself, the two are equivalent
  (`interpretGenericCTree_handle_projection`). The bridge to the real region interpreter is
  in `Veir.Dialects.Linalg.Bridge`.
-/

open CTree

namespace Veir.Linalg

open Veir.Data

variable {S : ∀ {α : Type}, FunctionTree α → FunctionTree α → Prop}
  {Φ : ∀ {α : Type}, OpRegionTree α → FunctionTree α}

/--
  The stateful tree `x`, run from memory `mem` and interpreted with `Φ`, is related by `S` to
  the pure computation `y`, which leaves the memory unchanged.
-/
@[expose]
def Corr (S : ∀ {α : Type}, FunctionTree α → FunctionTree α → Prop)
    (Φ : ∀ {α : Type}, OpRegionTree α → FunctionTree α) {α : Type}
    (x : StateT MemoryState OpRegionTree α) (y : Interp α) (mem : MemoryState) : Prop :=
  S (Φ (x.run mem)) (monadLift (y.map (·, mem)))

section Corr

variable (hS : TreeRel S) (hΦ : CTreeMorphism (OpRegionE ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) (CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) Φ)
include hS hΦ

theorem corr_pure {α : Type} (a : α) (mem : MemoryState) :
    Corr S Φ (pure a) (pure a) mem := by
  unfold Corr
  dsimp only
  simp only [StateT.run_pure, hΦ.pure, Interp.pure_eq, Interp.map_ok,
    monadLift_interp_ok]
  exact hS.refl _

theorem corr_lift {α : Type} (y : Interp α) (mem : MemoryState) :
    Corr S Φ (monadLift y) y mem := by
  unfold Corr
  dsimp only
  simp only [StateT.run_monadLift, hΦ.bind, hΦ.lift, hΦ.pure]
  cases y <;> simpa using hS.refl _

theorem corr_bind {α β : Type} {x : StateT MemoryState OpRegionTree α}
    {f : α → StateT MemoryState OpRegionTree β} {y : Interp α} {g : α → Interp β}
    {mem : MemoryState} (hx : Corr S Φ x y mem)
    (hf : ∀ a, y = .ok a → Corr S Φ (f a) (g a) mem) :
    Corr S Φ (x >>= f) (y >>= g) mem := by
  classical
  unfold Corr at *
  dsimp only at *
  rw [StateT.run_bind, hΦ.bind]
  have key : (monadLift ((y >>= g).map (·, mem)) : FunctionTree (β × MemoryState)) =
      (monadLift (y.map (·, mem)) : FunctionTree (α × MemoryState)) >>= fun p =>
        if y = .ok p.1 ∧ p.2 = mem then monadLift ((g p.1).map (·, mem))
        else Φ ((f p.1).run p.2) := by
    cases y <;> simp
  rw [key]
  refine hS.bind hx fun p => ?_
  split
  · next hp => simpa [hp.2] using hf p.1 hp.1
  · exact hS.refl _

/-- A loop whose steps correspond, as long as an invariant `Inv` holds, corresponds. -/
theorem corr_foldlM {β γ : Type} (Inv : β → Prop) {l : List γ}
    {fx : β → γ → StateT MemoryState OpRegionTree β} {fy : β → γ → Interp β}
    (hstep : ∀ c ∈ l, ∀ b, Inv b → ∀ mem, Corr S Φ (fx b c) (fy b c) mem)
    (hinv : ∀ c ∈ l, ∀ b b', Inv b → fy b c = .ok b' → Inv b') :
    ∀ b, Inv b → ∀ mem, Corr S Φ (l.foldlM fx b) (l.foldlM fy b) mem := by
  induction l with
  | nil => exact fun b _ mem => corr_pure hS hΦ b mem
  | cons c l ih =>
    intro b hb mem
    simp only [List.foldlM_cons]
    refine corr_bind hS hΦ (hstep c (by simp) b hb mem) fun b' hb' => ?_
    exact ih (fun c' hc' => hstep c' (by simp [hc'])) (fun c' hc' => hinv c' (by simp [hc']))
      b' (hinv c (by simp) b b' hb hb') mem

end Corr

/-- The pure body `body` of a `linalg.generic` with `numOutputs` outputs. -/
@[expose]
def bodyChecked (body : Array RuntimeValue → Interp (Array RuntimeValue)) (numOutputs : Nat)
    (args : Array RuntimeValue) : Interp (Array RuntimeValue) := do
  let results ← body args
  Linalg.checkYield numOutputs results

/-- The handler of a body that yields its block arguments is the handler of that pure body. -/
theorem projectionHandler_eq_bodyHandler (ks : Array Nat) :
    OpRegionE.projectionHandler ks = OpRegionE.bodyHandler (Linalg.projectionBody ks) := by
  funext call
  obtain ⟨index, values, memory⟩ := call
  cases index with
  | zero =>
    simp only [OpRegionE.projectionHandler, OpRegionE.bodyHandler, Linalg.projectionBody]
    split <;> simp
  | succ n => rfl

/-- A region call that `Φ` interprets like `OpRegionE.bodyHandler body`. -/
theorem corr_bodyHandler (hS : TreeRel S)
    (hΦ : CTreeMorphism (OpRegionE ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) (CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) Φ)
    {body : Array RuntimeValue → Interp (Array RuntimeValue)} {numOutputs : Nat}
    {args : Array RuntimeValue} {mem : MemoryState}
    (hcall : S (Φ (callOpRegion 0 args mem)) (OpRegionE.bodyHandler body ⟨0, args, mem⟩)) :
    Corr S Φ (Linalg.regionBody numOutputs args) (bodyChecked body numOutputs args) mem := by
  classical
  unfold Corr
  dsimp only at *
  simp only [Linalg.regionBody, StateT.run, hΦ.bind, hΦ.lift, hΦ.pure]
  simp only [OpRegionE.bodyHandler] at hcall
  simp only [bodyChecked]
  have key : (monadLift ((body args >>= fun r => Linalg.checkYield numOutputs r).map (·, mem)) :
      FunctionTree (Array RuntimeValue × MemoryState)) =
      (monadLift ((body args).map (mem, ·)) : FunctionTree _) >>= fun p =>
        if body args = .ok p.2 ∧ p.1 = mem then
          monadLift ((Linalg.checkYield numOutputs p.2).map (·, mem))
        else
          monadLift (Linalg.checkYield numOutputs p.2) >>= fun r => pure (r, p.1) := by
    cases body args <;> simp
  rw [key]
  refine hS.bind hcall fun p => ?_
  split
  · next hp =>
    rw [hp.2]
    unfold Linalg.checkYield
    split <;> simpa using hS.refl _
  · exact hS.refl _

/--
  An invariant `Inv` of the loop state of `interpretGenericWith body` that implies `P` for the
  block arguments at every iteration point.
-/
structure LoopInv (props : LinalgGenericProperties) (operandTypes : Array TypeAttr)
    (operands : Array RuntimeValue) (body : Array RuntimeValue → Interp (Array RuntimeValue))
    (P : Array RuntimeValue → Prop) (Inv : Array (Data.Tensor RuntimeValue) → Prop) : Prop where
  init : ∀ bounds tensors,
    Linalg.genericLoop props operandTypes operands = .ok (bounds, tensors) → Inv tensors
  args : ∀ bounds tensors,
    Linalg.genericLoop props operandTypes operands = .ok (bounds, tensors) →
    ∀ idx ∈ Data.Tensor.indices bounds, ∀ ts, Inv ts →
      P (Model.readArgs props.indexingMaps ts idx)
  step : ∀ bounds tensors,
    Linalg.genericLoop props operandTypes operands = .ok (bounds, tensors) →
    ∀ idx ∈ Data.Tensor.indices bounds, ∀ ts results, Inv ts →
      bodyChecked body (operands.size - props.numInputs)
        (Model.readArgs props.indexingMaps ts idx) = .ok results →
      Inv (Model.writeResults props.indexingMaps props.numInputs ts idx results)

/-- The trivial invariant, for calls that are related on all block arguments. -/
theorem LoopInv.trivial {props : LinalgGenericProperties} {operandTypes : Array TypeAttr}
    {operands : Array RuntimeValue} {body : Array RuntimeValue → Interp (Array RuntimeValue)} :
    LoopInv props operandTypes operands body (fun _ => True) (fun _ => True) :=
  ⟨fun _ _ _ => ⟨⟩, fun _ _ _ _ _ _ _ => ⟨⟩, fun _ _ _ _ _ _ _ _ _ => ⟨⟩⟩

/--
  `interpretGenericCTree`, with its region calls interpreted by `Φ`, is related by `S` to
  `interpretGenericWith body`, if `Φ` interprets every region call like
  `OpRegionE.bodyHandler body` up to `S`.

  The calls need only be related on arguments that satisfy `P`, if `P` holds for the block
  arguments at every iteration point, which is shown by an invariant `Inv` of the loop state
  of `interpretGenericWith body` (`LoopInv`).
-/
theorem interpretGenericCTree_rel_body (hS : TreeRel S)
    (hΦ : CTreeMorphism (OpRegionE ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) (CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) Φ)
    {props : LinalgGenericProperties} {resultTypes operandTypes : Array TypeAttr}
    {body : Array RuntimeValue → Interp (Array RuntimeValue)} {operands : Array RuntimeValue} {mem : MemoryState}
    (P : Array RuntimeValue → Prop) (Inv : Array (Data.Tensor RuntimeValue) → Prop)
    (hcall : ∀ args mem, P args →
      S (Φ (callOpRegion 0 args mem)) (OpRegionE.bodyHandler body ⟨0, args, mem⟩))
    (hinv : LoopInv props operandTypes operands body P Inv) :
    S (Φ (Linalg.interpretGenericCTree props resultTypes operandTypes operands mem))
      (monadLift ((Linalg.interpretGenericWith props resultTypes operandTypes body operands).map
        (·, mem, none))) := by
  have hcorr : Corr S Φ
      (do
        let (bounds, tensors) ← monadLift (Linalg.genericLoop props operandTypes operands)
        let outputs ← Model.genericM props.indexingMaps props.numInputs bounds
          (fun _ args => Linalg.regionBody (operands.size - props.numInputs) args) tensors
        monadLift (Linalg.genericResults resultTypes outputs))
      (Linalg.interpretGenericWith props resultTypes operandTypes body operands) mem := by
    refine corr_bind hS hΦ (corr_lift hS hΦ _ mem) fun ⟨bounds, tensors⟩ hloop => ?_
    refine corr_bind hS hΦ ?_ fun _ _ => corr_lift hS hΦ _ mem
    refine corr_bind hS hΦ ?_ fun _ _ => corr_pure hS hΦ _ mem
    refine corr_foldlM hS hΦ Inv (fun idx hidx ts hts mem => ?_)
      (fun idx hidx ts ts' hts h => ?_) tensors (hinv.init _ _ hloop) mem
    · refine corr_bind hS hΦ ?_ fun _ _ => corr_pure hS hΦ _ mem
      exact corr_bodyHandler hS hΦ (hcall _ _ (hinv.args _ _ hloop idx hidx ts hts))
    · cases hres : bodyChecked body (operands.size - props.numInputs)
          (Model.readArgs props.indexingMaps ts idx) with
      | ok results =>
        have : ts' = Model.writeResults props.indexingMaps props.numInputs ts idx results := by
          simp only [bodyChecked] at hres
          simp only [hres, Interp.bind_ok, Interp.pure_eq] at h
          cases h
          rfl
        exact this ▸ hinv.step _ _ hloop idx hidx ts results hts hres
      | fail _ => simp [bodyChecked] at hres; simp [hres] at h
      | ub _ => simp [bodyChecked] at hres; simp [hres] at h
  unfold Corr at hcorr
  dsimp only at *
  have key : (monadLift ((Linalg.interpretGenericWith props resultTypes operandTypes body
      operands).map (·, mem, none)) : FunctionTree _) =
      (monadLift ((Linalg.interpretGenericWith props resultTypes operandTypes body operands).map
        (·, mem)) : FunctionTree _) >>= fun p => pure (p.1, p.2, (none : Option ControlFlowAction)) := by
    cases Linalg.interpretGenericWith props resultTypes operandTypes body operands <;> simp
  rw [key, Linalg.interpretGenericCTree, hΦ.bind]
  refine hS.bind hcorr fun p => ?_
  simpa [hΦ.pure] using hS.refl _

/-! ## Handling the region calls with the body handler -/

theorem handle_callOpRegion {FIn : Type} {F : FIn → Type} [(CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) -< F]
    (h : (call : OpRegionEIn) → CTree F FreezeC (OpRegionE call)) (index : Nat)
    (values : Array RuntimeValue) (mem : MemoryState) :
    OpRegionTree.handle h (callOpRegion index values mem) =
      h ⟨index, values, mem⟩ >>= fun o => CTree.tau1 (pure o) := by
  simp only [callOpRegion, OpRegionTree.handle, interp_trigger]
  rfl

/--
  Handling the region calls of `interpretGenericCTree` with the summary
  `OpRegionE.bodyHandler body` gives the pure model `interpretGenericWith body`.
-/
theorem interpretGenericCTree_handle_body {props : LinalgGenericProperties}
    {resultTypes operandTypes : Array TypeAttr} {body : Array RuntimeValue → Interp (Array RuntimeValue)}
    {operands : Array RuntimeValue} {mem : MemoryState} :
    CTree.Equiv
      (OpRegionTree.handle (OpRegionE.bodyHandler body)
        (Linalg.interpretGenericCTree props resultTypes operandTypes operands mem))
      (monadLift ((Linalg.interpretGenericWith props resultTypes operandTypes body operands).map
        (·, mem, none))) :=
  interpretGenericCTree_rel_body TreeRel.equiv (CTreeMorphism.handle_functionTree _) (fun _ => True)
    (fun _ => True)
    (fun args mem _ => by
      rw [handle_callOpRegion]
      exact CTree.Equiv.bind_tau1_pure _)
    LoopInv.trivial

/-! ## Handling the region calls with the projection handler -/

/--
  Handling the region calls of `interpretGenericCTree` with the summary
  `OpRegionE.projectionHandler ks` gives the pure model `interpretGeneric ks`.
-/
theorem interpretGenericCTree_handle_projection {props : LinalgGenericProperties}
    {resultTypes operandTypes : Array TypeAttr} {ks : Array Nat}
    {operands : Array RuntimeValue} {mem : MemoryState} :
    CTree.Equiv
      (OpRegionTree.handle (OpRegionE.projectionHandler ks)
        (Linalg.interpretGenericCTree props resultTypes operandTypes operands mem))
      (monadLift ((Linalg.interpretGeneric props resultTypes operandTypes ks operands).map
        (·, mem, none))) := by
  rw [projectionHandler_eq_bodyHandler]
  exact interpretGenericCTree_handle_body

end Veir.Linalg

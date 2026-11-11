module

public import Veir.Interpreter.CTreeLemmas
public import Veir.Interpreter.OpRegions
import all Veir.Interpreter.CTree

public section

/-!
  # Interpretations of CTrees that preserve the monad structure

  `CTreeMorphism Φ` says that `Φ` maps `pure`, `bind`, failure and UB of one tree type to
  those of another, on the nose. Interpreting effects (`CTree.interp`) with a handler that
  keeps errors and UB, and resolving recursive calls (`CTree.interp_mrec`), are such morphisms,
  and morphisms compose. This lets a proof about a program that is written in the monad of one
  tree type, such as an interpreter, be transported to any of its interpretations.

  `TreeRel S` says that `S` is a reflexive relation on trees that is a congruence for `bind`,
  such as `Sim Eq`, its converse, and `CTree.Equiv`.
-/

open CTree

namespace Veir

variable {EIn FIn GIn : Type} {E : EIn → Type} {F : FIn → Type} {G : GIn → Type}

/-! ## Simulations -/

theorem Sim.tau1_left [HasUB EIn] {CIn C'In} {C : CIn → Type} {C' : C'In → Type} {α β}
    {RR : α → β → Prop} {t : CTree E C α} {u : CTree E C' β} (h : Sim RR t u) :
    Sim RR (CTree.tau1 t) u := by
  rw [CTree.tau1_def, CTree.Sim.tau_l]
  exact fun _ => h

theorem Sim.tau1_right [HasUB EIn] {CIn C'In} {C : CIn → Type} {C' : C'In → Type} {α β}
    {RR : α → β → Prop} {t : CTree E C α} {u : CTree E C' β} (h : Sim RR t u) :
    Sim RR t (CTree.tau1 u) := by
  rw [CTree.tau1_def]
  exact CTree.Sim.tau_r RR _ t _ PUnit.unit h

theorem Sim.bind' [HasUB EIn] {CIn} {C : CIn → Type} {α β} {t u : CTree E C α}
    {k k' : α → CTree E C β} (ht : Sim Eq t u) (hk : ∀ x, Sim Eq (k x) (k' x)) :
    Sim Eq (t >>= k) (u >>= k') :=
  CTree.Sim.bind t u k k' ht fun x _ hxy => hxy ▸ hk x

namespace CTree.Equiv

variable [HasUB EIn] {CIn} {C : CIn → Type} {α β : Type}

theorem refl (t : CTree E C α) : CTree.Equiv t t :=
  ⟨CTree.Sim.refl Eq (fun _ => rfl) t, CTree.Sim.refl Eq (fun _ => rfl) t⟩

theorem symm {t u : CTree E C α} (h : CTree.Equiv t u) : CTree.Equiv u t := ⟨h.2, h.1⟩

theorem bind {t u : CTree E C α} {k k' : α → CTree E C β} (ht : CTree.Equiv t u)
    (hk : ∀ x, CTree.Equiv (k x) (k' x)) : CTree.Equiv (t >>= k) (u >>= k') :=
  ⟨Sim.bind' ht.1 fun x => (hk x).1, Sim.bind' ht.2 fun x => (hk x).2⟩

theorem tau1_left {t u : CTree E C α} (h : CTree.Equiv t u) :
    CTree.Equiv (CTree.tau1 t) u :=
  ⟨Sim.tau1_left h.1, Sim.tau1_right h.2⟩

theorem tau1_right {t u : CTree E C α} (h : CTree.Equiv t u) :
    CTree.Equiv t (CTree.tau1 u) :=
  (tau1_left h.symm).symm

/-- Appending a `tau1` to every result does not change the behaviors of a tree. -/
theorem bind_tau1_pure (t : CTree E C α) :
    CTree.Equiv (t >>= fun x => CTree.tau1 (pure x)) t := by
  conv => rhs; rw [← _root_.bind_pure t]
  exact bind (refl t) fun x => tau1_left (refl _)

end CTree.Equiv

/-! ## Relations on trees -/

/-- A reflexive relation on trees that is a congruence for `bind`. -/
structure TreeRel {EIn : Type} {E : EIn → Type} {CIn : Type} {C : CIn → Type}
    (S : ∀ {α : Type}, CTree E C α → CTree E C α → Prop) : Prop where
  refl : ∀ {α : Type} (t : CTree E C α), S t t
  bind : ∀ {α β : Type} {t u : CTree E C α} {k k' : α → CTree E C β},
    S t u → (∀ x, S (k x) (k' x)) → S (t >>= k) (u >>= k')

theorem TreeRel.sim [HasUB EIn] {CIn} {C : CIn → Type} :
    TreeRel (E := E) (C := C) (Sim Eq) :=
  ⟨fun t => CTree.Sim.refl Eq (fun _ => rfl) t, Sim.bind'⟩

theorem TreeRel.sim_flip [HasUB EIn] {CIn} {C : CIn → Type} :
    TreeRel (E := E) (C := C) (fun t u => Sim Eq u t) :=
  ⟨fun t => CTree.Sim.refl Eq (fun _ => rfl) t, Sim.bind'⟩

theorem TreeRel.equiv [HasUB EIn] {CIn} {C : CIn → Type} :
    TreeRel (E := E) (C := C) CTree.Equiv :=
  ⟨CTree.Equiv.refl, CTree.Equiv.bind⟩

/-! ## Morphisms of trees -/

section MonadLift

variable [ErrorE -< E] [UBE -< E] {α : Type}

@[simp]
theorem monadLift_interp_ok (a : α) :
    (monadLift (Interp.ok a) : CTree E FreezeC α) = pure a := rfl

@[simp]
theorem monadLift_interp_fail (op : Option OperationPtr) :
    (monadLift (Interp.fail op : Interp α) : CTree E FreezeC α) = fail := rfl

@[simp]
theorem monadLift_interp_ub (op : Option OperationPtr) :
    (monadLift (Interp.ub op : Interp α) : CTree E FreezeC α) = ub := rfl

omit [UBE -< E] in
@[simp]
theorem fail_bind {CIn} {C : CIn → Type} {β : Type} (k : α → CTree E C β) :
    (fail : CTree E C α) >>= k = fail :=
  bind_fail k

omit [ErrorE -< E] in
@[simp]
theorem ub_bind {CIn} {C : CIn → Type} {β : Type} (k : α → CTree E C β) :
    (ub : CTree E C α) >>= k = ub :=
  bind_ub k

omit [UBE -< E] in
@[simp]
theorem fail_map {CIn} {C : CIn → Type} {β : Type} (f : α → β) :
    f <$> (fail : CTree E C α) = fail := by
  simp only [map_eq_pure_bind, fail_bind]

omit [ErrorE -< E] in
@[simp]
theorem ub_map {CIn} {C : CIn → Type} {β : Type} (f : α → β) :
    f <$> (ub : CTree E C α) = ub := by
  simp only [map_eq_pure_bind, ub_bind]

end MonadLift

/-- `Φ` maps `pure`, `bind`, failure and UB of trees with effects `E` to those with `F`. -/
structure CTreeMorphism (E : EIn → Type) (F : FIn → Type)
    [ErrorE -< E] [UBE -< E] [ErrorE -< F] [UBE -< F]
    (Φ : ∀ {α : Type}, CTree E FreezeC α → CTree F FreezeC α) : Prop where
  pure : ∀ {α : Type} (a : α), Φ (pure a) = pure a
  bind : ∀ {α β : Type} (t : CTree E FreezeC α) (k : α → CTree E FreezeC β),
    Φ (t >>= k) = Φ t >>= fun a => Φ (k a)
  fail : ∀ {α : Type}, Φ (fail : CTree E FreezeC α) = fail
  ub : ∀ {α : Type}, Φ (ub : CTree E FreezeC α) = ub

/-- A tree whose next node is an error is equal to any other such tree. -/
theorem vis_error_eq {CIn} {C : CIn → Type} [ErrorE -< G] {α : Type}
    (k k' : G (Subeffect.mapEff ErrorE G ErrorEIn.mk) → CTree G C α) :
    CTree.vis (Subeffect.mapEff ErrorE G ErrorEIn.mk) k =
      CTree.vis (Subeffect.mapEff ErrorE G ErrorEIn.mk) k' := by
  congr 1
  funext x
  exact nomatch Subeffect.mapCont ErrorE G ErrorEIn.mk x

/-- A tree whose next node is UB is equal to any other such tree. -/
theorem vis_ub_eq {CIn} {C : CIn → Type} [UBE -< G] {α : Type}
    (k k' : G (Subeffect.mapEff UBE G UBEIn.mk) → CTree G C α) :
    CTree.vis (Subeffect.mapEff UBE G UBEIn.mk) k =
      CTree.vis (Subeffect.mapEff UBE G UBEIn.mk) k' := by
  congr 1
  funext x
  exact nomatch Subeffect.mapCont UBE G UBEIn.mk x

theorem fail_eq_vis {CIn} {C : CIn → Type} [ErrorE -< G] {α : Type}
    (k : G (Subeffect.mapEff ErrorE G ErrorEIn.mk) → CTree G C α) :
    (fail : CTree G C α) = CTree.vis (Subeffect.mapEff ErrorE G ErrorEIn.mk) k := by
  simp only [Veir.fail, CTree.trigger_def, bind_vis]
  exact vis_error_eq _ _

theorem ub_eq_vis {CIn} {C : CIn → Type} [UBE -< G] {α : Type}
    (k : G (Subeffect.mapEff UBE G UBEIn.mk) → CTree G C α) :
    (ub : CTree G C α) = CTree.vis (Subeffect.mapEff UBE G UBEIn.mk) k := by
  simp only [Veir.ub, CTree.trigger_def, bind_vis]
  exact vis_ub_eq _ _

namespace CTreeMorphism

variable [ErrorE -< E] [UBE -< E] [ErrorE -< F] [UBE -< F] [ErrorE -< G] [UBE -< G]

theorem lift {Φ : ∀ {α : Type}, CTree E FreezeC α → CTree F FreezeC α}
    (hΦ : CTreeMorphism E F Φ) {α : Type} (x : Interp α) :
    Φ (monadLift x) = monadLift x := by
  cases x <;> simp [hΦ.pure, hΦ.fail, hΦ.ub]

theorem comp {Φ : ∀ {α : Type}, CTree E FreezeC α → CTree F FreezeC α}
    {Ψ : ∀ {α : Type}, CTree F FreezeC α → CTree G FreezeC α}
    (hΦ : CTreeMorphism E F Φ) (hΨ : CTreeMorphism F G Ψ) :
    CTreeMorphism E G (fun t => Ψ (Φ t)) where
  pure a := by simp [hΦ.pure, hΨ.pure]
  bind t k := by simp [hΦ.bind, hΨ.bind]
  fail := by simp [hΦ.fail, hΨ.fail]
  ub := by simp [hΦ.ub, hΨ.ub]

/--
  Interpreting the effects of a tree with a handler `h` that maps errors and UB to errors and
  UB is a morphism.
-/
theorem interp (h : (e : EIn) → CTree F FreezeC (E e))
    (hfail : ∀ {α : Type} (k : E (Subeffect.mapEff ErrorE E ErrorEIn.mk) → CTree F FreezeC α),
      h (Subeffect.mapEff ErrorE E ErrorEIn.mk) >>= k = Veir.fail)
    (hub : ∀ {α : Type} (k : E (Subeffect.mapEff UBE E UBEIn.mk) → CTree F FreezeC α),
      h (Subeffect.mapEff UBE E UBEIn.mk) >>= k = Veir.ub) :
    CTreeMorphism E F (fun t => CTree.interp h t) where
  pure a := interp_pure h a
  bind t k := interp_bind h t k
  fail := by
    simp only [Veir.fail, interp_bind, interp_trigger, CTree.bind_assoc]
    exact hfail _
  ub := by
    simp only [Veir.ub, interp_bind, interp_trigger, CTree.bind_assoc]
    exact hub _

/-- `OpRegionTree.handle` into `FunctionTree` is a morphism. -/
theorem handle_functionTree (h : (call : OpRegionEIn) → FunctionTree (OpRegionE call)) :
    CTreeMorphism (OpRegionE ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))
      (fun t => OpRegionTree.handle h t) :=
  interp _
    (fun k => by
      show CTree.trigger (SubE := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) (Sum.inr (Sum.inl ErrorEIn.mk)) >>= k = _
      simp only [CTree.trigger_def, bind_vis]
      exact (fail_eq_vis (G := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) _).symm)
    (fun k => by
      show CTree.trigger (SubE := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) (Sum.inr (Sum.inr UBEIn.mk)) >>= k = _
      simp only [CTree.trigger_def, bind_vis]
      exact (ub_eq_vis (G := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) _).symm)

/--
  `OpRegionTree.handle` into trees with more effects `E₂` is a morphism, for any kept effects
  `E'` (as in `CTree.interpretOp`).
-/
theorem handle {E'In E₂In : Type} {E' : E'In → Type} {E₂ : E₂In → Type}
    [ErrorE -< E'] [UBE -< E']
    (h : (call : OpRegionEIn) → CTree (E₂ ⊕ₑ E') FreezeC (OpRegionE call)) :
    CTreeMorphism (OpRegionE ⊕ₑ E') (E₂ ⊕ₑ E') (fun t => OpRegionTree.handle h t) :=
  interp _
    (fun k => by
      show CTree.trigger (SubE := E') (Subeffect.mapEff ErrorE E' ErrorEIn.mk) >>= k = _
      simp only [CTree.trigger_def, bind_vis]
      exact (fail_eq_vis (G := E₂ ⊕ₑ E') _).symm)
    (fun k => by
      show CTree.trigger (SubE := E') (Subeffect.mapEff UBE E' UBEIn.mk) >>= k = _
      simp only [CTree.trigger_def, bind_vis]
      exact (ub_eq_vis (G := E₂ ⊕ₑ E') _).symm)

/-- Resolving the recursive calls `E₁` of a tree with `interp_mrec` is a morphism. -/
theorem interp_mrec {E₁In : Type} {E₁ : E₁In → Type}
    (h : (e : E₁In) → CTree (E₁ ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) FreezeC (E₁ e)) :
    CTreeMorphism (E₁ ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) (CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) (fun t => CTree.interp_mrec h t) where
  pure a := interp_mrec_pure h a
  bind t k := interp_mrec_bind h t k
  fail := by
    intro α
    rw [fail_eq_vis (G := E₁ ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) (fun x => nomatch Subeffect.mapCont ErrorE _ ErrorEIn.mk x)]
    exact (interp_mrec_vis_inr h _ _).trans (fail_eq_vis (G := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) _).symm
  ub := by
    intro α
    rw [ub_eq_vis (G := E₁ ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) (fun x => nomatch Subeffect.mapCont UBE _ UBEIn.mk x)]
    exact (interp_mrec_vis_inr h _ _).trans (ub_eq_vis (G := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) _).symm

end CTreeMorphism

end Veir

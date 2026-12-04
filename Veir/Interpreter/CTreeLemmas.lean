module

public import Veir.Interpreter.CTree
import all CTree.Defs
import all CTree.Iter
import all CTree.Interp

public section

/-!
  # Generic lemmas about CTrees

  Equations for `iter`, `interp` and `interp_mrec`, including that both interpretations
  distribute over `bind`, and lemmas about `Sim` and `CTree.Equiv`-style relations that
  are derived from the axioms of the CTree library.

  The equations about `bind` are equalities of coinductive values. They are proven by
  comparing the approximations of both sides at every depth (`bind_approx_congr`).
-/

namespace CTree

open Coinductive

variable {EIn FIn CIn : Type} {E : EIn → Type} {F : FIn → Type} {C : CIn → Type}
  {X Y Z : Type}

/-! ## Basic equations -/

theorem iter_unfold (body : X → CTree E C (X ⊕ Y)) (i : X) :
    iter body i = body i >>= fun
      | .inl i => .tau1 (iter body i)
      | .inr r => pure r := by
  rw [iter]
  rfl

@[simp]
theorem tau1_bind (t : CTree E C X) (k : X → CTree E C Y) :
    CTree.tau1 t >>= k = CTree.tau1 (t >>= k) := by
  simp [CTree.tau1_def]

@[simp]
theorem interp_pure (h : (i : EIn) → CTree F C (E i)) (r : X) :
    interp h (pure r : CTree E C X) = pure r := by
  rw [interp, iter_unfold]
  simp

@[simp]
theorem interp_tauG (h : (i : EIn) → CTree F C (E i)) (c : C1In ⊕ CIn)
    (k : (C1 ⊕ₑ C) c → CTree E C X) :
    interp h (CTree.tauG c k) = CTree.tauG c fun x => CTree.tau1 (interp h (k x)) := by
  rw [interp, iter_unfold]
  simp

@[simp]
theorem interp_vis (h : (i : EIn) → CTree F C (E i)) (e : EIn) (k : E e → CTree E C X) :
    interp h (CTree.vis e k) = h e >>= fun o => CTree.tau1 (interp h (k o)) := by
  rw [interp, iter_unfold]
  simp only [unfold_vis, bind_pure_comp, bind_map_left]

@[simp]
theorem interp_mrec_pure {E' : EIn → Type} {E'In' : Type} {E'' : E'In' → Type}
    (h : (i : EIn) → CTree (E' ⊕ₑ E'') C (E' i)) (r : X) :
    interp_mrec h (pure r : CTree (E' ⊕ₑ E'') C X) = pure r := by
  rw [interp_mrec, iter_unfold]
  simp

@[simp]
theorem interp_mrec_tauG {E' : EIn → Type} {E'In' : Type} {E'' : E'In' → Type}
    (h : (i : EIn) → CTree (E' ⊕ₑ E'') C (E' i)) (c : C1In ⊕ CIn)
    (k : (C1 ⊕ₑ C) c → CTree (E' ⊕ₑ E'') C X) :
    interp_mrec h (CTree.tauG c k) = CTree.tauG c fun x => CTree.tau1 (interp_mrec h (k x)) := by
  rw [interp_mrec, iter_unfold]
  simp

@[simp]
theorem interp_mrec_vis_inl {E' : EIn → Type} {E'In' : Type} {E'' : E'In' → Type}
    (h : (i : EIn) → CTree (E' ⊕ₑ E'') C (E' i)) (i : EIn)
    (k : E' i → CTree (E' ⊕ₑ E'') C X) :
    interp_mrec h (CTree.vis (.inl i) k) = CTree.tau1 (interp_mrec h (h i >>= k)) := by
  rw [interp_mrec, iter_unfold]
  simp

@[simp]
theorem interp_mrec_vis_inr {E' : EIn → Type} {E'In' : Type} {E'' : E'In' → Type}
    (h : (i : EIn) → CTree (E' ⊕ₑ E'') C (E' i)) (i : E'In')
    (k : E'' i → CTree (E' ⊕ₑ E'') C X) :
    interp_mrec h (CTree.vis (.inr i) k) = CTree.vis i fun x => CTree.tau1 (interp_mrec h (k x)) := by
  rw [interp_mrec, iter_unfold]
  simp

theorem mrec_eq {E' : EIn → Type} {E'In' : Type} {E'' : E'In' → Type}
    (h : (i : EIn) → CTree (E' ⊕ₑ E'') C (E' i)) (i : EIn) :
    mrec h i = interp_mrec h (h i) := by
  rw [mrec]

@[simp]
theorem interp_tau1 (h : (i : EIn) → CTree F C (E i)) (t : CTree E C X) :
    interp h (CTree.tau1 t) = CTree.tau1 (CTree.tau1 (interp h t)) := by
  simp only [CTree.tau1_def, interp_tauG]

@[simp]
theorem interp_mrec_tau1 {E' : EIn → Type} {E'In' : Type} {E'' : E'In' → Type}
    (h : (i : EIn) → CTree (E' ⊕ₑ E'') C (E' i)) (t : CTree (E' ⊕ₑ E'') C X) :
    interp_mrec h (CTree.tau1 t) = CTree.tau1 (CTree.tau1 (interp_mrec h t)) := by
  simp only [CTree.tau1_def, interp_mrec_tauG]

/-! ## Distributing over `bind` -/

/-- The approximations of a bind only depend on the approximations of the continuation. -/
theorem bind_approx_congr {n : Nat} (t : CTree E C X) {k k' : X → CTree E C Y}
    (h : ∀ m ≤ n, ∀ x, (k x).approx m = (k' x).approx m) :
    (t >>= k).approx n = (t >>= k').approx n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | ret r => simpa using h (n + 1) (Nat.le_refl _) r
    | tau c k'' =>
      simp only [bind_tau, approx_tau_succ]
      congr 1
      funext x
      exact ih _ fun m hm x => h m (by omega) x
    | vis e k'' =>
      simp only [bind_vis, approx_vis_succ]
      congr 1
      funext x
      exact ih _ fun m hm x => h m (by omega) x

/-- Two `tau1` nodes agree up to depth `m` if their children agree up to depth `m - 1`. -/
theorem tau1_approx_congr {t u : CTree E C X} {m : Nat}
    (h : ∀ m', m' + 1 = m → t.approx m' = u.approx m') :
    (CTree.tau1 t).approx m = (CTree.tau1 u).approx m := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [CTree.tau1_def, approx_tau_succ]
    congr 1
    funext _
    exact h m rfl

/-- Proving the equality of two families of trees by strong induction on the depth. -/
theorem eq_of_approx_induction {ι : Type} {f g : ι → CTree E C X}
    (step : ∀ n, (∀ m < n, ∀ i, (f i).approx m = (g i).approx m) →
      ∀ i, (f i).approx n = (g i).approx n) (i : ι) : f i = g i := by
  ext n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih => exact step n (fun m hm i => ih m hm i) i

theorem interp_bind (h : (i : EIn) → CTree F C (E i)) (t : CTree E C X)
    (k : X → CTree E C Y) :
    interp h (t >>= k) = interp h t >>= fun x => interp h (k x) := by
  refine eq_of_approx_induction (f := fun t => interp h (t >>= k))
    (g := fun t => interp h t >>= fun x => interp h (k x)) (fun n ih t => ?_) t
  cases n with
  | zero => rfl
  | succ n =>
    cases t with
    | ret r => simp
    | tau c k' =>
      simp only [bind_tau, interp_tauG, approx_tau_succ, tau1_bind]
      congr 1
      funext x
      exact tau1_approx_congr fun m' hm' => ih m' (by omega) (k' x)
    | vis e k' =>
      simp only [bind_vis, interp_vis, bind_assoc, tau1_bind]
      apply bind_approx_congr
      intro m hm o
      exact tau1_approx_congr fun m' hm' => ih m' (by omega) (k' o)

theorem interp_mrec_bind {E' : EIn → Type} {E'In' : Type} {E'' : E'In' → Type}
    (h : (i : EIn) → CTree (E' ⊕ₑ E'') C (E' i)) (t : CTree (E' ⊕ₑ E'') C X)
    (k : X → CTree (E' ⊕ₑ E'') C Y) :
    interp_mrec h (t >>= k) = interp_mrec h t >>= fun x => interp_mrec h (k x) := by
  refine eq_of_approx_induction (f := fun t => interp_mrec h (t >>= k))
    (g := fun t => interp_mrec h t >>= fun x => interp_mrec h (k x)) (fun n ih t => ?_) t
  cases n with
  | zero => rfl
  | succ n =>
    cases t with
    | ret r => simp
    | tau c k' =>
      simp only [bind_tau, interp_mrec_tauG, approx_tau_succ, tau1_bind]
      congr 1
      funext x
      exact tau1_approx_congr fun m' hm' => ih m' (by omega) (k' x)
    | vis e k' =>
      cases e with
      | inl i =>
        simp only [bind_vis, interp_mrec_vis_inl, tau1_bind]
        refine tau1_approx_congr fun m' hm' => ?_
        have := ih m' (by omega) (h i >>= k')
        rw [bind_assoc] at this
        exact this
      | inr i =>
        simp only [bind_vis, interp_mrec_vis_inr, approx_vis_succ]
        congr 1
        funext x
        rw [tau1_bind]
        exact tau1_approx_congr fun m' hm' => ih m' (by omega) (k' x)

theorem interp_map (h : (i : EIn) → CTree F C (E i)) (t : CTree E C X) (f : X → Y) :
    interp h (f <$> t) = f <$> interp h t := by
  simp only [map_eq_pure_bind, interp_bind, interp_pure]

theorem interp_trigger {SubEIn : Type} {SubE : SubEIn → Type} [SubE -< E]
    (h : (i : EIn) → CTree F C (E i)) (i : SubEIn) :
    interp h (CTree.trigger (C := C) (SubE := SubE) i) =
      h (Subeffect.mapEff SubE E i) >>= fun o =>
        CTree.tau1 (pure (Subeffect.mapCont SubE E i o)) := by
  simp [CTree.trigger_def]

end CTree

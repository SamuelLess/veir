module

public import Veir.Interpreter.BodyProgramRename
public import Veir.Dialects.Linalg.BodyProgramLemmas
public import Veir.Dialects.Linalg.InterpreterLemmas

public section

/-!
  # Removing a dead input of a `linalg.generic`

  An input of a `linalg.generic` whose block argument the body does not use is dead: the
  operation without that input (`LinalgGenericProperties.dropInput`), whose body is the body
  without that block argument (`BodyProgram.dropArg`), computes the same results. This is the
  dead-input part of upstream MLIR's `DeduplicateAndRemoveDeadOperandsAndResults`.

  * `Linalg.Model.genericM_eraseIdx`: the loop nest without the input runs the same body on the
    remaining operands, in any lawful monad.
  * `Linalg.interpretGenericProgram_dropInput`: if the model of the operation succeeds, the
    model of the operation without the input succeeds with the same results, provided both
    have the same loop bounds.

  **Loop bounds.** The size of a loop is taken from the first operand dimension that it indexes
  (`LinalgGenericProperties.loopBounds`), which may belong to the removed input. Upstream only
  requires the remaining indexing maps to still define every loop
  (`canOpOperandsBeDroppedImpl`): in a verified operation with static shapes all operand
  dimensions indexed by a loop agree, unless one of them has size 0. The model does not know that
  the operation is verified, so the statement requires the bounds to be unchanged, which implies
  upstream's condition when the operation has bounds.

  The statement is about a successful model only. Removing the input can remove an out-of-bounds
  access (UB) of the original operation, which is a refinement but not an equality.
-/

namespace Veir

open Veir.Data

/-! ## Arrays -/

theorem _root_.List.eraseIdx_zip (l : List α) (l' : List β) (j : Nat) :
    (l.zip l').eraseIdx j = (l.eraseIdx j).zip (l'.eraseIdx j) := by
  induction l generalizing l' j with
  | nil => simp
  | cons a l ih =>
    cases l' with
    | nil => simp
    | cons b l' =>
      cases j with
      | zero => simp
      | succ j => simp [ih]

theorem _root_.List.mapM_option_eraseIdx {f : α → Option β} {l : List α} {r : List β} (j : Nat)
    (h : l.mapM f = some r) : (l.eraseIdx j).mapM f = some (r.eraseIdx j) := by
  induction l generalizing r j with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases j with
    | zero => simpa using hbs
    | succ j => simp [List.mapM_cons, hb, ih j hbs]

theorem _root_.Array.eraseIdxIfInBounds_zip (j : Nat) (xs : Array α) (ys : Array β) :
    (xs.zip ys).eraseIdxIfInBounds j =
      (xs.eraseIdxIfInBounds j).zip (ys.eraseIdxIfInBounds j) := by
  apply Array.toList_inj.mp
  simp [List.eraseIdx_zip]

theorem _root_.Array.mapM_option_eraseIdxIfInBounds {f : α → Option β} {xs : Array α}
    {r : Array β} (j : Nat) (h : xs.mapM f = some r) :
    (xs.eraseIdxIfInBounds j).mapM f = some (r.eraseIdxIfInBounds j) := by
  rw [Array.mapM_eq_mapM_toList] at h ⊢
  simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  simp [List.mapM_option_eraseIdx j hl]

theorem _root_.Array.eraseIdxIfInBounds_extract {j n : Nat} (xs : Array α) (h : j < n) :
    (xs.eraseIdxIfInBounds j).extract (n - 1) = xs.extract n := by
  apply Array.ext_getElem?
  intro k
  by_cases hj : j < xs.size
  · simp only [Array.getElem?_extract, Array.getElem?_eraseIdxIfInBounds,
      Array.size_eraseIdxIfInBounds hj]
    have h1 : ¬ n - 1 + k < j := by omega
    have h2 : n - 1 + k + 1 = n + k := by omega
    simp only [h1, ite_false, h2]
    congr 1
    simp only [eq_iff_iff]
    omega
  · have : xs.eraseIdxIfInBounds j = xs := by
      simp [Array.eraseIdxIfInBounds_eq, hj]
    rw [this]
    simp only [Array.getElem?_extract]
    have h1 : ¬ k < xs.size - (n - 1) := by omega
    have h2 : ¬ k < xs.size - n := by omega
    simp [h1, h2]

/-! ## The loop nest -/

namespace Linalg.Model

theorem readArgs_eraseIdx (j : Nat) (maps : Array AffineMapAttr) (operands : Array (Data.Tensor α))
    (idx : List Nat) :
    readArgs (maps.eraseIdxIfInBounds j) (operands.eraseIdxIfInBounds j) idx =
      (readArgs maps operands idx).eraseIdxIfInBounds j := by
  apply Array.ext_getElem?
  intro k
  simp only [readArgs, Array.getElem?_mapIdx, Array.getElem?_eraseIdxIfInBounds,
    Array.getElem!_eraseIdxIfInBounds]
  by_cases h : k < j <;> simp [h]

theorem writeResults_eraseIdx {j numInputs : Nat} (hj : j < numInputs) (maps : Array AffineMapAttr)
    (operands : Array (Data.Tensor α)) (idx : List Nat) (results : Array α) :
    writeResults (maps.eraseIdxIfInBounds j) (numInputs - 1) (operands.eraseIdxIfInBounds j) idx
        results =
      (writeResults maps numInputs operands idx results).eraseIdxIfInBounds j := by
  apply Array.ext_getElem?
  intro k
  simp only [writeResults, Array.getElem?_mapIdx, Array.getElem?_eraseIdxIfInBounds,
    Array.getElem!_eraseIdxIfInBounds]
  by_cases h : k < j
  · have h1 : ¬ numInputs - 1 ≤ k := by omega
    have h2 : ¬ numInputs ≤ k := by omega
    simp [h, h1, h2]
  · by_cases hc : numInputs ≤ k + 1
    · have h1 : numInputs - 1 ≤ k := by omega
      have h2 : k - (numInputs - 1) = k + 1 - numInputs := by omega
      simp [h, hc, h1, h2]
    · have h1 : ¬ numInputs - 1 ≤ k := by omega
      simp [h, hc, h1]

private theorem foldlM_map_state [Monad m] [LawfulMonad m] (g : σ → τ) (f : σ → ι → m σ)
    (f' : τ → ι → m τ) (h : ∀ s x, f' (g s) x = g <$> f s x) (l : List ι) (s : σ) :
    l.foldlM f' (g s) = g <$> l.foldlM f s := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldlM_cons, h, map_bind, bind_map_left]
    exact bind_congr fun s' => ih s'

/--
  The loop nest without the input `j` computes the same outputs, if its body computes without
  the block argument `j` what the original body computes.
-/
theorem genericM_eraseIdx [Monad m] [LawfulMonad m] {j numInputs : Nat} (hj : j < numInputs)
    (maps : Array AffineMapAttr) (bounds : List Nat)
    {body body' : List Nat → Array α → m (Array α)}
    (hbody : ∀ idx args, body' idx (args.eraseIdxIfInBounds j) = body idx args)
    (operands : Array (Data.Tensor α)) :
    genericM (maps.eraseIdxIfInBounds j) (numInputs - 1) bounds body'
        (operands.eraseIdxIfInBounds j) =
      genericM maps numInputs bounds body operands := by
  simp only [genericM]
  rw [foldlM_map_state (fun xs : Array (Data.Tensor α) => xs.eraseIdxIfInBounds j)
    (fun operands idx => do
      let results ← body idx (readArgs maps operands idx)
      pure (writeResults maps numInputs operands idx results))]
  · simp [Array.eraseIdxIfInBounds_extract _ hj]
  · intro s idx
    simp only [readArgs_eraseIdx, hbody, writeResults_eraseIdx hj, map_bind, map_pure]

theorem AccessesInBounds.eraseIdx {maps : Array AffineMapAttr} {bounds : List Nat}
    {shapes : Array (List Nat)} (j : Nat) (h : AccessesInBounds maps bounds shapes) :
    AccessesInBounds (maps.eraseIdxIfInBounds j) bounds (shapes.eraseIdxIfInBounds j) := by
  intro idx hidx k hk
  have hk? : (shapes.eraseIdxIfInBounds j)[k]? = some (shapes.eraseIdxIfInBounds j)[k] := by
    simp [hk]
  rw [Array.getElem?_eraseIdxIfInBounds] at hk?
  rw [Array.getElem!_eraseIdxIfInBounds]
  by_cases hkj : k < j
  · simp only [hkj, ite_true] at hk? ⊢
    obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hk?
    rw [← heq]
    exact h idx hidx k hlt
  · simp only [hkj, ite_false] at hk? ⊢
    obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hk?
    rw [← heq]
    exact h idx hidx (k + 1) hlt

end Linalg.Model

/-! ## The operation -/

/-- The properties of a `linalg.generic` without its input `j`. -/
@[expose]
def LinalgGenericProperties.dropInput (j : Nat) (props : LinalgGenericProperties) :
    LinalgGenericProperties :=
  { props with
    indexingMaps := props.indexingMaps.eraseIdxIfInBounds j
    numInputs := props.numInputs - 1 }

namespace Linalg

/--
  If the loop nest of a `linalg.generic` is set up, so is the one of the operation without its
  input `j`, with the same loop bounds, provided the remaining operands give the same bounds.
-/
theorem genericLoop_dropInput {j : Nat} {props : LinalgGenericProperties}
    {operandTypes : Array TypeAttr} {operands : Array RuntimeValue} {bounds : List Nat}
    {tensors : Array (Data.Tensor RuntimeValue)} (hj : j < props.numInputs)
    (hb : (props.dropInput j).loopBounds (operandShapes (operandTypes.eraseIdxIfInBounds j)) =
      props.loopBounds (operandShapes operandTypes))
    (h : genericLoop props operandTypes operands = .ok (bounds, tensors)) :
    genericLoop (props.dropInput j) (operandTypes.eraseIdxIfInBounds j)
        (operands.eraseIdxIfInBounds j) =
      .ok (bounds, tensors.eraseIdxIfInBounds j) := by
  obtain ⟨hsize, -, hin⟩ := genericLoop_size h
  simp only [genericLoop] at h
  split at h
  · cases h
  split at h
  · rename_i bounds' tensors' hbounds htens
    split at h
    · rename_i hacc
      cases h
      have hsz : ¬ ((operandTypes.eraseIdxIfInBounds j).size ≠
            (operands.eraseIdxIfInBounds j).size ∨
          (operands.eraseIdxIfInBounds j).size < (props.dropInput j).numInputs) := by
        rw [Array.size_eraseIdxIfInBounds (by omega), Array.size_eraseIdxIfInBounds (by omega)]
        simp only [LinalgGenericProperties.dropInput]
        omega
      have htens' := Array.mapM_option_eraseIdxIfInBounds j htens
      rw [Array.eraseIdxIfInBounds_zip] at htens'
      have hacc' := hacc.eraseIdx j
      have hshapes : operandShapes (operandTypes.eraseIdxIfInBounds j) =
          (operandShapes operandTypes).eraseIdxIfInBounds j :=
        (Array.eraseIdxIfInBounds_map _ _ _).symm
      rw [Array.eraseIdxIfInBounds_map, ← hshapes] at hacc'
      simp only [genericLoop, hsz, ite_false, hb, hbounds, htens']
      exact ite_eq_left (c := Model.AccessesInBounds (props.dropInput j).indexingMaps bounds _) hacc'
    · cases h
  · cases h

/--
  A `linalg.generic` whose body program does not use the block argument of its input `j`
  computes the same results without that input, with the body program without that block
  argument, provided that its model succeeds and that the remaining operands give the same loop
  bounds.
-/
theorem interpretGenericProgram_dropInput {j : Nat} {props : LinalgGenericProperties}
    {resultTypes operandTypes : Array TypeAttr} {p : BodyProgram}
    {operands results : Array RuntimeValue} (hj : j < props.numInputs)
    (hp : p.usesArg j = false)
    (hb : (props.dropInput j).loopBounds (operandShapes (operandTypes.eraseIdxIfInBounds j)) =
      props.loopBounds (operandShapes operandTypes))
    (h : interpretGenericProgram props resultTypes operandTypes p operands = .ok results) :
    interpretGenericProgram (props.dropInput j) resultTypes (operandTypes.eraseIdxIfInBounds j)
      (p.dropArg j) (operands.eraseIdxIfInBounds j) = .ok results := by
  simp only [interpretGenericProgram, interpretGenericWith] at h ⊢
  cases hl : genericLoop props operandTypes operands with
  | fail o => rw [hl] at h; cases h
  | ub o => rw [hl] at h; cases h
  | ok r =>
    obtain ⟨bounds, tensors⟩ := r
    obtain ⟨-, -, hin⟩ := genericLoop_size hl
    rw [genericLoop_dropInput hj hb hl]
    rw [hl] at h
    have hsize : (operands.eraseIdxIfInBounds j).size - (props.dropInput j).numInputs =
        operands.size - props.numInputs := by
      rw [Array.size_eraseIdxIfInBounds (by omega)]
      simp only [LinalgGenericProperties.dropInput]
      omega
    rw [hsize]
    have := Model.genericM_eraseIdx (m := Interp) hj props.indexingMaps bounds
      (body := fun _ args => do
        let results ← p.eval args
        checkYield (operands.size - props.numInputs) results)
      (body' := fun _ args => do
        let results ← (p.dropArg j).eval args
        checkYield (operands.size - props.numInputs) results)
      (fun _ args => by simp only [BodyProgram.eval_dropArg hp]) tensors
    exact (congrArg (· >>= genericResults resultTypes) this).trans h

end Linalg

end Veir

module

public import Veir.Dialects.Linalg.Relayout

namespace Veir

public section

/-!
  # Lemmas about the layout of `linalg.pack` and `linalg.unpack`

  * `Linalg.Relayout.WF`, the facts that `Linalg.Relayout.valid` checks;
  * `packIndex` maps an in-range unpacked index to an in-range packed index
    (`Linalg.Relayout.inRange_packIndex`), and `unpackIndex` inverts it on in-range indices from
    both sides (`Linalg.Relayout.unpackIndex_packIndex`, `Linalg.Relayout.packIndex_unpackIndex`)
-/

/-- The index `i` is in the range of the shape `s`. -/
@[expose]
def Linalg.InRange (s i : Array Nat) : Prop :=
  i.size = s.size ∧ ∀ d < s.size, i[d]! < s[d]!

/-- Two arrays of the same size that agree on all positions (with `!`) are equal. -/
theorem Array.ext_getElem! {a b : Array Nat} (hsize : a.size = b.size)
    (h : ∀ i < a.size, a[i]! = b[i]!) : a = b := by
  apply Array.ext hsize
  intro i h₁ h₂
  have := h i h₁
  rwa [getElem!_pos a i h₁, getElem!_pos b i h₂] at this

theorem Array.getElem!_ofFn' {n : Nat} {f : Fin n → Nat} {i : Nat} (h : i < n) :
    (Array.ofFn f)[i]! = f ⟨i, h⟩ := by
  simp [h]

namespace Linalg.Relayout

variable {L : Linalg.Relayout}

/-- The facts that `Linalg.Relayout.valid` checks. -/
structure WF (L : Linalg.Relayout) : Prop where
  perm_size : L.perm.size = L.rank
  inv_size : L.inv.size = L.rank
  tileOf_size : L.tileOf.size = L.rank
  innerPos_size : L.innerPos.size = L.numTiles
  perm_lt : ∀ i < L.rank, L.perm[i]! < L.rank
  inv_perm : ∀ i < L.rank, L.inv[L.perm[i]!]! = i
  inv_lt : ∀ d < L.rank, L.inv[d]! < L.rank
  perm_inv : ∀ d < L.rank, L.perm[L.inv[d]!]! = d
  innerPos_lt : ∀ j < L.numTiles, L.innerPos[j]! < L.rank
  tileOf_innerPos : ∀ j < L.numTiles, L.tileOf[L.innerPos[j]!]! = some j
  tileOf_some : ∀ d < L.rank, ∀ j, L.tileOf[d]! = some j → j < L.numTiles ∧ L.innerPos[j]! = d
  tiles_pos : ∀ j < L.numTiles, 0 < L.tiles[j]!

theorem wf_of_valid (h : L.valid = true) : L.WF := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hi⟩, ht⟩, hip⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨hp, hi, ht, hip, fun i hi => (h1 i hi).1, fun i hi => (h1 i hi).2,
    fun d hd => (h2 d hd).1, fun d hd => (h2 d hd).2, fun j hj => (h3 j hj).1,
    fun j hj => (h3 j hj).2, ?_, h5⟩
  intro d hd j hj
  have := h4 d hd
  rw [hj] at this
  simpa using this

theorem mk?_valid {innerDimsPos staticInnerTiles : Array Int} {perm unpacked : Array Nat}
    (h : Linalg.Relayout.mk? innerDimsPos staticInnerTiles perm unpacked = some L) : L.WF := by
  unfold Linalg.Relayout.mk? at h
  split at h
  · cases h
  · simp only at h
    split at h
    · rename_i hv
      cases h
      exact wf_of_valid hv
    · cases h

theorem mk?_unpacked {innerDimsPos staticInnerTiles : Array Int} {perm unpacked : Array Nat}
    (h : Linalg.Relayout.mk? innerDimsPos staticInnerTiles perm unpacked = some L) :
    L.unpacked = unpacked := by
  unfold Linalg.Relayout.mk? at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h; rfl
    · cases h

theorem packIndex_size (u : Array Nat) : (L.packIndex u).size = L.rank + L.numTiles := by
  simp [packIndex]

theorem unpackIndex_size (p : Array Nat) : (L.unpackIndex p).size = L.rank := by
  simp [unpackIndex]

theorem packedShape_size : L.packedShape.size = L.rank + L.numTiles := by
  simp [packedShape]

theorem packIndex_lt (u : Array Nat) {i : Nat} (hi : i < L.rank) :
    (L.packIndex u)[i]! = L.outerIdx u L.perm[i]! := by
  rw [packIndex, Array.getElem!_ofFn' (by omega)]
  simp [hi]

theorem packIndex_ge (u : Array Nat) {j : Nat} (hj : j < L.numTiles) :
    (L.packIndex u)[L.rank + j]! = u[L.innerPos[j]!]! % L.tiles[j]! := by
  rw [packIndex, Array.getElem!_ofFn' (by omega)]
  simp only [show ¬ (L.rank + j < L.rank) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem packedShape_lt {i : Nat} (hi : i < L.rank) :
    L.packedShape[i]! = L.outerShape[L.perm[i]!]! := by
  rw [packedShape, Array.getElem!_ofFn' (by omega)]
  simp [hi]

theorem packedShape_ge {j : Nat} (hj : j < L.numTiles) :
    L.packedShape[L.rank + j]! = L.tiles[j]! := by
  rw [packedShape, Array.getElem!_ofFn' (by omega)]
  simp only [show ¬ (L.rank + j < L.rank) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem unpackIndex_getElem! (p : Array Nat) {d : Nat} (hd : d < L.rank) :
    (L.unpackIndex p)[d]! = match L.tileOf[d]! with
      | some j => p[L.inv[d]!]! * L.tiles[j]! + p[L.rank + j]!
      | none => p[L.inv[d]!]! := by
  rw [unpackIndex, Array.getElem!_ofFn' hd]
  rfl

theorem outerShape_getElem! {d : Nat} (hd : d < L.rank) :
    L.outerShape[d]! = match L.tileOf[d]! with
      | some j => (L.unpacked[d]! + L.tiles[j]! - 1) / L.tiles[j]!
      | none => L.unpacked[d]! := by
  rw [outerShape, Array.getElem!_ofFn' hd]
  rfl

/-- `u / t < ⌈U / t⌉` when `u < U`. -/
private theorem div_lt_ceilDiv {u U t : Nat} (ht : 0 < t) (hu : u < U) :
    u / t < (U + t - 1) / t := by
  have : U + t - 1 = (U - 1) + t := by omega
  rw [this, Nat.add_div_right _ ht]
  have := Nat.div_le_div_right (c := t) (show u ≤ U - 1 by omega)
  omega

/-- An in-range unpacked index has an in-range packed index. -/
theorem inRange_packIndex (wf : L.WF) {u : Array Nat} (hu : Linalg.InRange L.unpacked u) :
    Linalg.InRange L.packedShape (L.packIndex u) := by
  refine ⟨by rw [packIndex_size, packedShape_size], fun i hi => ?_⟩
  rw [packedShape_size] at hi
  by_cases hin : i < L.rank
  · rw [packIndex_lt u hin, packedShape_lt hin]
    have hd := wf.perm_lt i hin
    generalize L.perm[i]! = d at hd
    rw [outerShape_getElem! hd, outerIdx]
    have hud := hu.2 d hd
    rcases hj : L.tileOf[d]! with _ | j
    · exact hud
    · exact div_lt_ceilDiv (wf.tiles_pos j (wf.tileOf_some d hd j hj).1) hud
  · obtain ⟨j, rfl⟩ : ∃ j, i = L.rank + j := ⟨i - L.rank, by omega⟩
    have hj : j < L.numTiles := by omega
    rw [packIndex_ge u hj, packedShape_ge hj]
    exact Nat.mod_lt _ (wf.tiles_pos j hj)

/-- `unpackIndex` inverts `packIndex` on in-range unpacked indices. -/
theorem unpackIndex_packIndex (wf : L.WF) {u : Array Nat} (hu : Linalg.InRange L.unpacked u) :
    L.unpackIndex (L.packIndex u) = u := by
  apply Array.ext_getElem! (by rw [unpackIndex_size, hu.1]; rfl)
  intro d hd
  rw [unpackIndex_size] at hd
  rw [unpackIndex_getElem! _ hd, packIndex_lt u (wf.inv_lt d hd), wf.perm_inv d hd, outerIdx]
  split
  · rename_i j hj
    obtain ⟨hjk, hpos⟩ := wf.tileOf_some d hd j hj
    rw [packIndex_ge u hjk, hpos]
    simp only [hj]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  · rename_i hj
    simp [hj]

/-- `packIndex` inverts `unpackIndex` on in-range packed indices. -/
theorem packIndex_unpackIndex (wf : L.WF) {p : Array Nat}
    (hp : Linalg.InRange L.packedShape p) : L.packIndex (L.unpackIndex p) = p := by
  have hsize : p.size = L.rank + L.numTiles := by rw [hp.1, packedShape_size]
  -- The inner part of `p` is less than the tiles.
  have hinner : ∀ j < L.numTiles, p[L.rank + j]! < L.tiles[j]! := by
    intro j hj
    have := hp.2 (L.rank + j) (by rw [packedShape_size]; omega)
    rwa [packedShape_ge hj] at this
  apply Array.ext_getElem! (by rw [packIndex_size, hsize])
  intro i hi
  rw [packIndex_size] at hi
  by_cases hin : i < L.rank
  · rw [packIndex_lt _ hin]
    have hd := wf.perm_lt i hin
    have hinv := wf.inv_perm i hin
    rw [outerIdx]
    split
    · rename_i j hj
      obtain ⟨hjk, -⟩ := wf.tileOf_some _ hd j hj
      rw [unpackIndex_getElem! _ hd]
      simp only [hj, hinv]
      rw [Nat.mul_comm, Nat.mul_add_div (wf.tiles_pos j hjk), Nat.div_eq_of_lt (hinner j hjk)]
      simp
    · rename_i hj
      rw [unpackIndex_getElem! _ hd]
      simp only [hj, hinv]
  · obtain ⟨j, rfl⟩ : ∃ j, i = L.rank + j := ⟨i - L.rank, by omega⟩
    have hj : j < L.numTiles := by omega
    rw [packIndex_ge _ hj, unpackIndex_getElem! _ (wf.innerPos_lt j hj)]
    simp only [wf.tileOf_innerPos j hj]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hinner j hj)]

end Linalg.Relayout

end

end Veir

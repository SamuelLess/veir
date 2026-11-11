module

public import Veir.Dialects.Linalg.RelayoutLemmas
public import Veir.Dialects.Linalg.Pack

namespace Veir

open Veir.Data

public section

/-!
  # `linalg.unpack` and `linalg.pack` invert each other

  * On the data: `Linalg.Relayout.unpackData_packData` (unpacking a packed tensor gives the
    tensor back, whatever the padding), and `Linalg.Relayout.packData_unpackData` (packing an
    unpacked tensor gives the tensor back, if the layout has no padding).
  * On the interpreters: `Linalg.interpretUnpack_of_pack` and `Linalg.interpretPack_of_unpack`,
    for a pack and an unpack with the same layout, as upstream MLIR decides it
    (`Linalg.hasSameInnerOuterAttribute`, `Linalg.haveSameTiles`).
-/

/-- Being within a shape, for lists: the lengths agree and the index is smaller pointwise. -/
theorem Data.Tensor.inBounds_iff_getElem! : ∀ {idx shape : List Nat},
    Tensor.InBounds idx shape ↔
      idx.length = shape.length ∧ ∀ d < shape.length, idx[d]! < shape[d]!
  | [], [] => by simp [Tensor.InBounds]
  | [], _ :: _ => by simp [Tensor.InBounds]
  | _ :: _, [] => by simp [Tensor.InBounds]
  | i :: is, d :: ds => by
    simp only [Tensor.InBounds, inBounds_iff_getElem! (idx := is) (shape := ds), List.length_cons,
      Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h0, hlen, h⟩
      refine ⟨hlen, fun k hk => ?_⟩
      cases k with
      | zero => simpa using h0
      | succ k => simpa using h k (by omega)
    · rintro ⟨hlen, h⟩
      refine ⟨by simpa using h 0 (by omega), hlen, fun k hk => ?_⟩
      simpa using h (k + 1) (by omega)

/-- `Linalg.InRange` on arrays is `Tensor.InBounds` on their lists. -/
theorem Linalg.inRange_iff_inBounds {s i : Array Nat} :
    Linalg.InRange s i ↔ Tensor.InBounds i.toList s.toList := by
  obtain ⟨s⟩ := s
  obtain ⟨i⟩ := i
  simp [Linalg.InRange, Data.Tensor.inBounds_iff_getElem!]

namespace Linalg.Relayout

variable {L : Linalg.Relayout} {α : Type} [Inhabited α]

/-- Without padding, an in-range packed index has an in-range unpacked index. -/
theorem inRange_unpackIndex (wf : L.WF) (hpad : L.needsPadding = false) {p : Array Nat}
    (hp : Linalg.InRange L.packedShape p) : Linalg.InRange L.unpacked (L.unpackIndex p) := by
  refine ⟨by rw [unpackIndex_size]; rfl, fun d hd => ?_⟩
  change d < L.rank at hd
  rw [unpackIndex_getElem! _ hd]
  have hinv := wf.inv_lt d hd
  have houter := hp.2 (L.inv[d]!) (by rw [packedShape_size]; omega)
  rw [packedShape_lt hinv, wf.perm_inv d hd, outerShape_getElem! hd] at houter
  rcases hj : L.tileOf[d]! with _ | j
  · simpa [hj] using houter
  · obtain ⟨hjk, hpos⟩ := wf.tileOf_some d hd j hj
    have hinner := hp.2 (L.rank + j) (by rw [packedShape_size]; omega)
    rw [packedShape_ge hjk] at hinner
    have ht := wf.tiles_pos j hjk
    have hdiv : L.unpacked[d]! % L.tiles[j]! = 0 := by
      simp only [needsPadding, List.any_eq_false, List.mem_range, bne_iff_ne, ne_eq,
        Decidable.not_not] at hpad
      simpa [hpos] using hpad j hjk
    simp only [hj] at houter ⊢
    generalize L.tiles[j]! = t at *
    generalize L.unpacked[d]! = U at *
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hdiv
    have : (t * q + t - 1) / t = q := by
      rw [show t * q + t - 1 = t - 1 + t * q by omega, Nat.add_mul_div_left _ _ ht,
        Nat.div_eq_of_lt (by omega)]
      omega
    rw [this] at houter
    calc p[L.inv[d]!]! * t + p[L.rank + j]! < p[L.inv[d]!]! * t + t := by omega
      _ = (p[L.inv[d]!]! + 1) * t := by rw [Nat.add_mul]; omega
      _ ≤ q * t := Nat.mul_le_mul_right t houter
      _ = t * q := Nat.mul_comm _ _

/-- Unpacking a packed tensor gives the tensor back: the padding is dropped. -/
theorem unpackData_packData (wf : L.WF) {src : Array α} (pad : α)
    (hsrc : src.size = Tensor.numElems L.unpacked.toList) :
    L.unpackData (L.packData src pad) = src := by
  have key : ∀ u ∈ Tensor.indices L.unpacked.toList,
      (L.packData src pad)[Tensor.linearIndex L.packedShape.toList
        (L.packIndex u.toArray).toList]! = src[Tensor.linearIndex L.unpacked.toList u]! := by
    intro u hu
    have hb := Tensor.mem_indices.mp hu
    have hr : Linalg.InRange L.unpacked u.toArray := Linalg.inRange_iff_inBounds.mpr hb
    have hp := Linalg.inRange_iff_inBounds.mp (L.inRange_packIndex wf hr)
    unfold packData
    rw [Tensor.getElem!_map_indices _ hp]
    simp only [Array.toArray_toList, unpackIndex_packIndex wf hr]
    simp [hb]
  unfold unpackData
  rw [List.map_congr_left key]
  exact Tensor.map_getElem!_linearIndex hsrc

/-- Packing an unpacked tensor gives the tensor back, if the layout has no padding. -/
theorem packData_unpackData (wf : L.WF) (hpad : L.needsPadding = false) {src : Array α} (pad : α)
    (hsrc : src.size = Tensor.numElems L.packedShape.toList) :
    L.packData (L.unpackData src) pad = src := by
  have key : ∀ p ∈ Tensor.indices L.packedShape.toList,
      (if Tensor.InBounds (L.unpackIndex p.toArray).toList L.unpacked.toList then
        (L.unpackData src)[Tensor.linearIndex L.unpacked.toList (L.unpackIndex p.toArray).toList]!
      else pad) = src[Tensor.linearIndex L.packedShape.toList p]! := by
    intro p hp
    have hb := Tensor.mem_indices.mp hp
    have hr : Linalg.InRange L.packedShape p.toArray := Linalg.inRange_iff_inBounds.mpr hb
    have hu := Linalg.inRange_iff_inBounds.mp (L.inRange_unpackIndex wf hpad hr)
    simp only [hu, ↓reduceIte]
    unfold unpackData
    rw [Tensor.getElem!_map_indices _ hu]
    simp only [Array.toArray_toList, packIndex_unpackIndex wf hr]
  unfold packData
  rw [List.map_congr_left key]
  exact Tensor.map_getElem!_linearIndex hsrc

end Linalg.Relayout

/-! ## The guards of upstream's round-trip folds -/

/-- Upstream's `isIdentityPermutation`: `perm[i] = i` for all `i` (true for an empty `perm`). -/
@[expose]
def Linalg.isIdentityPermutation (perm : Array Int) : Bool :=
  (List.range perm.size).all fun i => perm[i]! == (i : Int)

/--
  Upstream's `hasSameInnerOuterAttribute` of a pack and an unpack: the same `inner_dims_pos`,
  and the same `outer_dims_perm`, or both identity permutations (an absent permutation is one).
-/
@[expose]
def Linalg.hasSameInnerOuterAttribute (pack : LinalgPackProperties)
    (unpack : LinalgUnpackProperties) : Bool :=
  pack.innerDimsPos == unpack.innerDimsPos && (pack.outerDimsPerm == unpack.outerDimsPerm ||
    (Linalg.isIdentityPermutation pack.outerDimsPerm &&
      Linalg.isIdentityPermutation unpack.outerDimsPerm))

/-- Upstream's `haveSameTiles` of a pack and an unpack, whose tiles are all static in VeIR. -/
@[expose]
def Linalg.haveSameTiles (pack : LinalgPackProperties) (unpack : LinalgUnpackProperties) : Bool :=
  pack.staticInnerTiles == unpack.staticInnerTiles

/-- An identity permutation of the rank of the unpacked shape is completed to the identity. -/
theorem Linalg.fullOuterPerm_of_isIdentityPermutation {perm : Array Int} {rank : Nat}
    (hid : Linalg.isIdentityPermutation perm = true)
    (hsize : (Linalg.fullOuterPerm perm rank).size = rank) :
    Linalg.fullOuterPerm perm rank = Array.range rank := by
  unfold Linalg.fullOuterPerm at hsize ⊢
  split
  · rfl
  · rename_i hne
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Array.size_map] at hsize
    simp only [Linalg.isIdentityPermutation, List.all_eq_true, List.mem_range, beq_iff_eq] at hid
    apply Array.ext
    · simp [hsize]
    · intro i h1 h2
      have := hid i (by simpa using h1)
      rw [getElem!_pos perm i (by simpa using h1)] at this
      simp [this]

namespace Linalg.Relayout

theorem mk?_perm {L : Linalg.Relayout} {innerDimsPos staticInnerTiles : Array Int}
    {perm unpacked : Array Nat}
    (h : Linalg.Relayout.mk? innerDimsPos staticInnerTiles perm unpacked = some L) :
    L.perm = perm := by
  unfold Linalg.Relayout.mk? at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h; rfl
    · cases h

/--
  A pack and an unpack that upstream considers to have the same layout
  (`hasSameInnerOuterAttribute`, `haveSameTiles`) have the same layout on the same unpacked
  shape. Two identity permutations may differ, one being absent, but they are completed to the
  same permutation.
-/
theorem ofProperties_eq_of_same {pack : LinalgPackProperties} {unpack : LinalgUnpackProperties}
    {unpacked : Array Nat} {L₁ L₂ : Linalg.Relayout}
    (hattr : Linalg.hasSameInnerOuterAttribute pack unpack = true)
    (htiles : Linalg.haveSameTiles pack unpack = true)
    (h₁ : ofProperties pack.innerDimsPos pack.staticInnerTiles pack.outerDimsPerm unpacked =
      some L₁)
    (h₂ : ofProperties unpack.innerDimsPos unpack.staticInnerTiles unpack.outerDimsPerm unpacked =
      some L₂) : L₁ = L₂ := by
  simp only [Linalg.hasSameInnerOuterAttribute, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hattr
  simp only [Linalg.haveSameTiles, beq_iff_eq] at htiles
  obtain ⟨hinner, hperm⟩ := hattr
  unfold ofProperties at h₁ h₂
  have hperm' : Linalg.fullOuterPerm pack.outerDimsPerm unpacked.size =
      Linalg.fullOuterPerm unpack.outerDimsPerm unpacked.size := by
    rcases hperm with hperm | ⟨hid₁, hid₂⟩
    · rw [hperm]
    · have hs₁ := (mk?_valid h₁).perm_size
      have hs₂ := (mk?_valid h₂).perm_size
      rw [mk?_perm h₁, rank, mk?_unpacked h₁] at hs₁
      rw [mk?_perm h₂, rank, mk?_unpacked h₂] at hs₂
      rw [Linalg.fullOuterPerm_of_isIdentityPermutation hid₁ hs₁,
        Linalg.fullOuterPerm_of_isIdentityPermutation hid₂ hs₂]
  rw [hinner, htiles, hperm', h₂] at h₁
  exact (Option.some.inj h₁).symm

end Linalg.Relayout

/-! ## The interpreters -/

/-- What a successful `Linalg.interpretPack` computed. -/
theorem Linalg.interpretPack_eq_ok {props : LinalgPackProperties}
    {resultTypes operandTypes : Array TypeAttr} {operands results : Array RuntimeValue}
    (h : Linalg.interpretPack props resultTypes operandTypes operands = .ok results) :
    ∃ source dest elements layout,
      operandTypes[0]?.bind Linalg.tensorType? = some source ∧
      resultTypes[0]?.bind Linalg.tensorType? = some dest ∧
      operands[0]? = some (RuntimeValue.tensor source.shape elements) ∧
      Linalg.Relayout.ofProperties props.innerDimsPos props.staticInnerTiles props.outerDimsPerm
        source.shape = some layout ∧
      dest.shape = layout.packedShape ∧
      elements.size = Tensor.numElems source.shape.toList ∧
      (props.hasPaddingValue = false → layout.needsPadding = false) ∧
      results = #[RuntimeValue.tensor layout.packedShape
        (layout.packData elements (operands[2]?.getD default))] := by
  unfold Linalg.interpretPack at h
  split at h
  · rename_i source dest shape elements hsource hdest helements
    split at h
    · rename_i layout hlayout
      have hcond : ¬(operands.size ≠ (if props.hasPaddingValue then 3 else 2) ∨
          dest.shape ≠ layout.packedShape ∨ shape ≠ source.shape ∨
          elements.size ≠ Tensor.numElems source.shape.toList ∨
          (props.hasPaddingValue = false ∧ layout.needsPadding = true)) := by
        intro hc
        simp only [hc, ↓reduceIte] at h
        cases h
      simp only [hcond, ↓reduceIte] at h
      have hconf : RuntimeValue.ArrayConforms
          #[RuntimeValue.tensor layout.packedShape
            (layout.packData elements (operands[2]?.getD default))]
          resultTypes := by
        apply Classical.byContradiction
        intro hc
        simp only [hc, ↓reduceIte] at h
        cases h
      simp only [hconf, ↓reduceIte, Interp.ok.injEq] at h
      simp only [not_or, Decidable.not_not, not_and, Bool.not_eq_true] at hcond
      obtain ⟨-, hdestShape, rfl, hsize, hpad⟩ := hcond
      exact ⟨source, dest, elements, layout, hsource, hdest, helements, hlayout, hdestShape,
        hsize, hpad, h.symm⟩
    · cases h
  · cases h

/-- What a successful `Linalg.interpretUnpack` computed. -/
theorem Linalg.interpretUnpack_eq_ok {props : LinalgUnpackProperties}
    {resultTypes : Array TypeAttr} {operands results : Array RuntimeValue}
    (h : Linalg.interpretUnpack props resultTypes operands = .ok results) :
    ∃ dest elements layout,
      resultTypes[0]?.bind Linalg.tensorType? = some dest ∧
      operands[0]? = some (RuntimeValue.tensor layout.packedShape elements) ∧
      Linalg.Relayout.ofProperties props.innerDimsPos props.staticInnerTiles props.outerDimsPerm
        dest.shape = some layout ∧
      elements.size = Tensor.numElems layout.packedShape.toList ∧
      results = #[RuntimeValue.tensor dest.shape (layout.unpackData elements)] := by
  unfold Linalg.interpretUnpack at h
  split at h
  · rename_i dest shape elements hdest helements
    split at h
    · rename_i layout hlayout
      have hcond : ¬(operands.size ≠ 2 ∨ shape ≠ layout.packedShape ∨
          elements.size ≠ Tensor.numElems layout.packedShape.toList) := by
        intro hc
        simp only [hc, ↓reduceIte] at h
        cases h
      simp only [hcond, ↓reduceIte] at h
      have hconf : RuntimeValue.ArrayConforms
          #[RuntimeValue.tensor dest.shape (layout.unpackData elements)] resultTypes := by
        apply Classical.byContradiction
        intro hc
        simp only [hc, ↓reduceIte] at h
        cases h
      simp only [hconf, ↓reduceIte, Interp.ok.injEq] at h
      simp only [not_or, Decidable.not_not] at hcond
      obtain ⟨-, rfl, hsize⟩ := hcond
      exact ⟨dest, elements, layout, hdest, helements, hlayout, hsize, h.symm⟩
    · cases h
  · cases h

/-- A `linalg.pack` that succeeds returns one value. -/
theorem Linalg.interpretPack_eq_singleton {props : LinalgPackProperties}
    {resultTypes operandTypes : Array TypeAttr} {operands results : Array RuntimeValue}
    (h : Linalg.interpretPack props resultTypes operandTypes operands = .ok results) :
    ∃ result, results = #[result] := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, rfl⟩ := Linalg.interpretPack_eq_ok h
  exact ⟨_, rfl⟩

/-- A `linalg.unpack` that succeeds returns one value. -/
theorem Linalg.interpretUnpack_eq_singleton {props : LinalgUnpackProperties}
    {resultTypes : Array TypeAttr} {operands results : Array RuntimeValue}
    (h : Linalg.interpretUnpack props resultTypes operands = .ok results) :
    ∃ result, results = #[result] := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := Linalg.interpretUnpack_eq_ok h
  exact ⟨_, rfl⟩

/-- A `linalg.unpack` does not read its destination: the type of the result gives the shape. -/
theorem Linalg.interpretUnpack_dest (props : LinalgUnpackProperties)
    (resultTypes : Array TypeAttr) (source dest dest' : RuntimeValue) :
    Linalg.interpretUnpack props resultTypes #[source, dest] =
      Linalg.interpretUnpack props resultTypes #[source, dest'] := by
  simp [Linalg.interpretUnpack]

/--
  **`unpack(pack(x)) = x`.** Let a `linalg.pack` of `x`, of type `sourceType`, succeed with the
  result `packed`, with or without a padding value, and let a `linalg.unpack` with the same
  layout unpack `packed` into the type `sourceType`. Then it returns `x`: the unpack drops the
  padding of the pack.
-/
theorem Linalg.interpretUnpack_of_pack {pack : LinalgPackProperties}
    {unpack : LinalgUnpackProperties} {sourceType : TypeAttr}
    {packResultTypes packOperandTypes unpackResultTypes : Array TypeAttr}
    {packOperands unpackOperands : Array RuntimeValue} {x packed result : RuntimeValue}
    (hattr : Linalg.hasSameInnerOuterAttribute pack unpack = true)
    (htiles : Linalg.haveSameTiles pack unpack = true)
    (hsource : packOperandTypes[0]? = some sourceType)
    (hdest : unpackResultTypes[0]? = some sourceType)
    (hx : packOperands[0]? = some x) (hpacked : unpackOperands[0]? = some packed)
    (hpack : Linalg.interpretPack pack packResultTypes packOperandTypes packOperands =
      .ok #[packed])
    (hunpack : Linalg.interpretUnpack unpack unpackResultTypes unpackOperands = .ok #[result]) :
    result = x := by
  obtain ⟨source, -, elements, L₁, hsource', -, hx', hL₁, -, hsize, -, hres₁⟩ :=
    Linalg.interpretPack_eq_ok hpack
  obtain ⟨dest, packedElements, L₂, hdest', hpacked', hL₂, -, hres₂⟩ :=
    Linalg.interpretUnpack_eq_ok hunpack
  rw [hsource] at hsource'
  rw [hdest, hsource'] at hdest'
  obtain rfl : source = dest := by simpa using hdest'
  obtain rfl := Linalg.Relayout.ofProperties_eq_of_same hattr htiles hL₁ hL₂
  obtain rfl : x = RuntimeValue.tensor source.shape elements := by
    rw [hx] at hx'; simpa using hx'
  obtain rfl : packed = RuntimeValue.tensor L₁.packedShape packedElements := by
    rw [hpacked] at hpacked'; simpa using hpacked'
  obtain rfl : packedElements = L₁.packData elements (packOperands[2]?.getD default) := by
    simpa using hres₁
  have hwf := Linalg.Relayout.mk?_valid hL₁
  have hunpacked := Linalg.Relayout.mk?_unpacked hL₁
  rw [← hunpacked] at hsize
  simpa [Linalg.Relayout.unpackData_packData hwf _ hsize] using hres₂

/--
  **`pack(unpack(x)) = x`.** Let a `linalg.unpack` of `x` succeed with the result `unpacked` of
  type `unpackedType`, and let a `linalg.pack` with the same layout and *no padding value* pack
  `unpacked`, as a value of type `unpackedType`. Then it returns `x`.

  Without a padding value the pack only succeeds on full tiles, so the unpack did not drop
  anything. With a padding value, the claim is false: the pack overwrites what `x` holds in
  the padding with the padding value.
-/
theorem Linalg.interpretPack_of_unpack {pack : LinalgPackProperties}
    {unpack : LinalgUnpackProperties} {unpackedType : TypeAttr}
    {packResultTypes packOperandTypes unpackResultTypes : Array TypeAttr}
    {packOperands unpackOperands : Array RuntimeValue} {x unpacked result : RuntimeValue}
    (hattr : Linalg.hasSameInnerOuterAttribute pack unpack = true)
    (htiles : Linalg.haveSameTiles pack unpack = true)
    (hpad : pack.hasPaddingValue = false)
    (hsource : packOperandTypes[0]? = some unpackedType)
    (hdest : unpackResultTypes[0]? = some unpackedType)
    (hx : unpackOperands[0]? = some x) (hunpacked : packOperands[0]? = some unpacked)
    (hunpack : Linalg.interpretUnpack unpack unpackResultTypes unpackOperands = .ok #[unpacked])
    (hpack : Linalg.interpretPack pack packResultTypes packOperandTypes packOperands =
      .ok #[result]) :
    result = x := by
  obtain ⟨source, -, unpackedElements, L₁, hsource', -, hunpacked', hL₁, -, -, hnopad, hres₁⟩ :=
    Linalg.interpretPack_eq_ok hpack
  obtain ⟨dest, elements, L₂, hdest', hx', hL₂, hsize, hres₂⟩ :=
    Linalg.interpretUnpack_eq_ok hunpack
  rw [hsource] at hsource'
  rw [hdest, hsource'] at hdest'
  obtain rfl : source = dest := by simpa using hdest'
  obtain rfl := Linalg.Relayout.ofProperties_eq_of_same hattr htiles hL₁ hL₂
  obtain rfl : x = RuntimeValue.tensor L₁.packedShape elements := by
    rw [hx] at hx'; simpa using hx'
  obtain rfl : unpacked = RuntimeValue.tensor source.shape unpackedElements := by
    rw [hunpacked] at hunpacked'; simpa using hunpacked'
  obtain rfl : unpackedElements = L₁.unpackData elements := by simpa using hres₂
  have hwf := Linalg.Relayout.mk?_valid hL₁
  simpa [Linalg.Relayout.packData_unpackData hwf (hnopad hpad) _ hsize] using hres₁

end

end Veir

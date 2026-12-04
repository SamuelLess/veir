module

/-!
  # A model of tensor values

  This file gives a model of the values of the builtin `tensor` type, shared by the
  dialects that operate on tensors, such as `tensor` and `linalg`. It is a
  specification: an interpreter may store tensors differently, e.g. as flat row-major
  arrays, and relate them to this model.

  A tensor is a static shape together with a function from indices to elements. The
  shape is a `List Nat`, which is `TensorType.shape.toList` for a value of a
  `TensorType`. Only the elements at indices within the shape are meaningful, so
  tensors are compared with `Tensor.Rel`, which ignores the other elements, rather
  than with `=`. A scalar is a rank-0 tensor, which holds its value at the index `[]`.
-/

namespace Veir.Data

public section

/-- A tensor with a static `shape` and the element `get idx` at every index `idx`. -/
structure Tensor (α : Type) where
  shape : List Nat
  get : List Nat → α

namespace Tensor

/-! ## Indices -/

/-- `idx` is an index within `shape`: it has the same length, and is smaller pointwise. -/
@[expose]
def InBounds : List Nat → List Nat → Prop
  | [], [] => True
  | i :: is, d :: ds => i < d ∧ InBounds is ds
  | _, _ => False

instance instDecidableInBounds : ∀ idx shape, Decidable (InBounds idx shape)
  | [], [] => .isTrue trivial
  | i :: is, d :: ds =>
    have := instDecidableInBounds is ds
    inferInstanceAs (Decidable (i < d ∧ InBounds is ds))
  | [], _ :: _ | _ :: _, [] => .isFalse id

/-- All indices within `shape`, in row-major (lexicographic) order. -/
@[expose]
def indices : List Nat → List (List Nat)
  | [] => [[]]
  | d :: ds => (List.range d).flatMap fun i => (indices ds).map (i :: ·)

/-- The indices in `indices shape` are exactly those within `shape`. -/
theorem mem_indices {shape idx : List Nat} : idx ∈ indices shape ↔ InBounds idx shape := by
  induction shape generalizing idx with
  | nil => cases idx <;> simp [indices, InBounds]
  | cons d ds ih => cases idx <;> simp [indices, InBounds, ← ih]

/--
  The number of elements of a tensor of shape `shape`: the product of its dimensions,
  so `1` for a rank-0 tensor and `0` when any dimension is `0`.
-/
@[expose]
def numElems : List Nat → Nat
  | [] => 1
  | d :: ds => d * numElems ds

/--
  The position of the index `idx` in the row-major order of the indices within `shape`
  (see `indices`), meaningful if `idx` is within `shape`.
-/
@[expose]
def linearIndex : List Nat → List Nat → Nat
  | _ :: ds, i :: is => i * numElems ds + linearIndex ds is
  | _, _ => 0

/-- The row-major indices within `shape` are numbered `0, 1, …` by `linearIndex`. -/
theorem map_linearIndex_indices (shape : List Nat) :
    (indices shape).map (linearIndex shape) = List.range (numElems shape) := by
  induction shape with
  | nil => simp [indices, linearIndex, numElems]
  | cons d ds ih =>
    have key : ∀ n, ((List.range n).flatMap fun i =>
        (indices ds).map fun x => i * numElems ds + linearIndex ds x) =
        List.range (n * numElems ds) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.range_succ, List.flatMap_append, ihn, Nat.succ_mul, List.range_add]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        congr 1
        rw [← ih, List.map_map]
        rfl
    simp only [indices, List.map_flatMap, List.map_map, numElems]
    exact key d

/-! ## Operations -/

/-- Replace the element of `t` at `idx` by `v`. -/
@[expose]
def set (t : Tensor α) (idx : List Nat) (v : α) : Tensor α :=
  { t with get := fun i => if i = idx then v else t.get i }

/-- The elements of `t` in row-major order. -/
@[expose]
def toList (t : Tensor α) : List α :=
  (indices t.shape).map t.get

/--
  The tensor of shape `shape` whose elements, in row-major order, are `elems`, which
  should have `numElems shape` elements. Missing elements are `default`.
-/
@[expose]
def ofArray [Inhabited α] (shape : List Nat) (elems : Array α) : Tensor α where
  shape := shape
  get idx := elems[linearIndex shape idx]!

theorem toList_ofArray [Inhabited α] {shape : List Nat} {elems : Array α}
    (h : elems.size = numElems shape) : (ofArray shape elems).toList = elems.toList := by
  simp only [toList, ofArray]
  rw [show (fun idx => elems[linearIndex shape idx]!) = (fun i => elems[i]!) ∘ linearIndex shape
    from rfl, ← List.map_map, map_linearIndex_indices, ← h]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp at h1
  simp [getElem!_pos, h1]

/-- There is one index within `shape` per element. -/
theorem length_indices (shape : List Nat) : (indices shape).length = numElems shape := by
  simpa using congrArg List.length (map_linearIndex_indices shape)

/-- The index `idx` within `shape` is at position `linearIndex shape idx` of `indices shape`. -/
theorem getElem?_indices_linearIndex {shape idx : List Nat} (h : InBounds idx shape) :
    (indices shape)[linearIndex shape idx]? = some idx := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_indices.mpr h)
  have hk' : k < numElems shape := by rw [← length_indices]; exact hk
  have h1 : ((indices shape).map (linearIndex shape))[k]? = (List.range (numElems shape))[k]? := by
    rw [map_linearIndex_indices]
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
    List.getElem?_range hk', Option.some.injEq] at h1
  rw [h1, List.getElem?_eq_getElem hk]

theorem linearIndex_lt {shape idx : List Nat} (h : InBounds idx shape) :
    linearIndex shape idx < numElems shape := by
  have := getElem?_indices_linearIndex h
  rw [← length_indices]
  exact (List.getElem?_eq_some_iff.mp this).1

/-- Reading the elements `f idx` of a tensor, stored in row-major order, at an index. -/
theorem getElem!_map_indices {α : Type} [Inhabited α] {shape idx : List Nat} (f : List Nat → α)
    (h : InBounds idx shape) :
    ((indices shape).map f).toArray[linearIndex shape idx]! = f idx := by
  have := getElem?_indices_linearIndex h
  simp [getElem!_def, this]

/-- Reading every element of a row-major array in the order of `indices` gives the array. -/
theorem map_getElem!_linearIndex {α : Type} [Inhabited α] {shape : List Nat} {elems : Array α}
    (h : elems.size = numElems shape) :
    ((indices shape).map fun idx => elems[linearIndex shape idx]!).toArray = elems := by
  have := toList_ofArray h
  simp only [toList, ofArray] at this
  rw [this]

/-! ## Relating tensors -/

/--
  Two tensors are related by `r` if they have the same shape and their elements within
  it are related by `r`. For example, `Rel Eq` is equivalence, and `Rel` of the
  refinement of the elements is the refinement of tensors.
-/
@[expose]
def Rel (r : α → β → Prop) (t : Tensor α) (u : Tensor β) : Prop :=
  t.shape = u.shape ∧ ∀ idx, InBounds idx t.shape → r (t.get idx) (u.get idx)

theorem Rel.refl {r : α → α → Prop} (hr : ∀ a, r a a) (t : Tensor α) : Rel r t t :=
  ⟨rfl, fun _ _ => hr _⟩

theorem Rel.symm {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {t u : Tensor α}
    (h : Rel r t u) : Rel r u t :=
  ⟨h.1.symm, fun idx hidx => hr _ _ (h.2 idx (h.1 ▸ hidx))⟩

theorem Rel.trans {r : α → α → Prop} (hr : ∀ a b c, r a b → r b c → r a c)
    {t u v : Tensor α} (h₁ : Rel r t u) (h₂ : Rel r u v) : Rel r t v :=
  ⟨h₁.1.trans h₂.1, fun idx hidx => hr _ _ _ (h₁.2 idx hidx) (h₂.2 idx (h₁.1 ▸ hidx))⟩

/-- Writing related elements at the same index keeps tensors related. -/
theorem Rel.set {r : α → β → Prop} {t : Tensor α} {u : Tensor β} (h : Rel r t u)
    (idx : List Nat) (hv : r v w) : Rel r (t.set idx v) (u.set idx w) :=
  ⟨h.1, fun i hi => by
    simp only [Tensor.set]
    split
    · exact hv
    · exact h.2 i hi⟩

/-- Two tensors are equivalent if they have the same shape and agree within it. -/
abbrev Equiv : Tensor α → Tensor α → Prop :=
  Rel Eq

@[refl]
theorem Equiv.refl (t : Tensor α) : t.Equiv t :=
  Rel.refl (fun _ => rfl) t

@[symm]
theorem Equiv.symm {t u : Tensor α} (h : t.Equiv u) : u.Equiv t :=
  Rel.symm (r := Eq) (fun _ _ => Eq.symm) h

theorem Equiv.trans {t u v : Tensor α} (h₁ : t.Equiv u) (h₂ : u.Equiv v) : t.Equiv v :=
  Rel.trans (r := Eq) (fun _ _ _ => Eq.trans) h₁ h₂

/-- Equivalent tensors have the same elements in row-major order. -/
theorem Equiv.toList_eq {t u : Tensor α} (h : t.Equiv u) : t.toList = u.toList := by
  simp only [toList, ← h.1]
  apply List.map_congr_left
  intro idx hidx
  exact h.2 idx (mem_indices.mp hidx)

/-- There is one element per index within the shape in the row-major elements of a tensor. -/
theorem length_toList (t : Tensor α) : t.toList.length = numElems t.shape := by
  simp [toList, length_indices]

/--
  Tensors of shape `shape` read from arrays whose elements are related by `r` pointwise are
  related by `r`. Only the elements at the positions `0, …, numElems shape - 1` matter.
-/
theorem rel_ofArray [Inhabited α] [Inhabited β] {r : α → β → Prop} {shape : List Nat}
    {xs : Array α} {ys : Array β} (h : ∀ i < numElems shape, r xs[i]! ys[i]!) :
    (ofArray shape xs).Rel r (ofArray shape ys) :=
  ⟨rfl, fun _ hidx => h _ (linearIndex_lt hidx)⟩

/-- The row-major elements of tensors related by `r` are related by `r` pointwise. -/
theorem Rel.toList {r : α → β → Prop} {t : Tensor α} {u : Tensor β} (h : t.Rel r u) :
    t.toList.length = u.toList.length ∧
      ∀ i (h₁ : i < t.toList.length) (h₂ : i < u.toList.length),
        r t.toList[i] u.toList[i] := by
  obtain ⟨hs, hr⟩ := h
  refine ⟨by simp [length_toList, hs], fun i h₁ h₂ => ?_⟩
  simp only [Tensor.toList] at h₁ h₂ ⊢
  rw [List.getElem_map, List.getElem_map]
  have hi := List.getElem_mem (l := indices t.shape) (by simpa using h₁)
  have := hr _ (mem_indices.mp hi)
  simp only [hs] at this ⊢
  exact this

/-- Writing outside the shape of a tensor gives an equivalent tensor. -/
theorem set_equiv {t : Tensor α} (h : ¬InBounds idx t.shape) (v : α) :
    (t.set idx v).Equiv t :=
  ⟨rfl, fun i hi => by
    simp only [set, ite_eq_right_iff]
    rintro rfl
    exact absurd hi h⟩

end Tensor

end

end Veir.Data

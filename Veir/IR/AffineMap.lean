module

/-!
  # Affine maps

  This file defines `AffineMapAttr`, the builtin `affine_map<...>` attribute, which
  maps a list of dimensions to a list of affine expressions, e.g.
  `affine_map<(d0, d1) -> (d1, 0)>`.

  Only a subset of MLIR affine maps is supported: results are either dimensions or
  integer constants. Symbols (`[s0]`) and compound expressions (`+`, `-`, `*`,
  `floordiv`, `ceildiv`, `mod`) are not yet supported.
-/

namespace Veir
public section

/--
  An affine expression over `n` dimensions, either the dimension `d<i>` or an
  integer constant.
-/
inductive AffineExpr (n : Nat) where
/-- The dimension `d<i>`. -/
| dim (i : Fin n)
/-- An integer constant. -/
| const (c : Int)
deriving Repr, DecidableEq, Hashable

instance : Inhabited (AffineExpr n) where
  default := .const default

instance : ToString (AffineExpr n) where
  toString
    | .dim i => s!"d{i}"
    | .const c => ToString.toString c

/--
  A builtin affine map attribute, mapping `numDims` dimensions to the affine
  expressions in `results`. For example, `affine_map<(d0, d1) -> (d1, 0)>` is
  represented by `numDims := 2` and `results := #[.dim 1, .const 0]`.
-/
structure AffineMapAttr where
  numDims : Nat
  results : Array (AffineExpr numDims)
deriving Repr, DecidableEq, Hashable

instance : Inhabited AffineMapAttr where
  default := ⟨0, #[]⟩

/-- Print an affine map in MLIR's canonical form, naming the dimensions `d0, d1, ...`. -/
instance : ToString AffineMapAttr where
  toString attr :=
    let dims := String.intercalate ", " ((List.range attr.numDims).map (s!"d{·}"))
    let results := String.intercalate ", " (attr.results.toList.map ToString.toString)
    s!"affine_map<({dims}) -> ({results})>"

/--
  Whether `map` is a permutation of its dimensions, such as
  `affine_map<(d0, d1) -> (d1, d0)>`: every result is a dimension, no dimension
  appears twice, and there are as many results as dimensions.
-/
@[expose]
def AffineMapAttr.isPermutation (map : AffineMapAttr) : Bool :=
  map.results.size == map.numDims &&
  map.results.all (fun | .dim _ => true | .const _ => false) &&
  decide map.results.toList.Nodup

/--
  `map` is a permutation iff its results are `d<σ 0>, ..., d<σ (n-1)>` for a bijection
  `σ` of the `n` dimensions (`Function.Bijective` is not available without Mathlib, so
  bijectivity is spelled out as injectivity and surjectivity).
-/
theorem AffineMapAttr.isPermutation_iff_bijective (map : AffineMapAttr) :
    map.isPermutation = true ↔
      ∃ σ : Fin map.numDims → Fin map.numDims,
        (Function.Injective σ ∧ Function.Surjective σ) ∧
        map.results.toList = (List.finRange map.numDims).map (fun r => .dim (σ r)) := by
  constructor
  · intro h
    simp only [isPermutation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Array.all_eq_true] at h
    obtain ⟨⟨hsize, hdim⟩, hnodup⟩ := h
    have hlen : map.results.toList.length = map.numDims := by simpa using hsize
    let σ : Fin map.numDims → Fin map.numDims := fun r =>
      match map.results.toList[r.val]'(by omega) with
      | .dim i => i
      | .const _ => r
    have hσ : ∀ r : Fin map.numDims,
        map.results.toList[r.val]'(by omega) = .dim (σ r) := by
      intro r
      have := hdim r.val (by omega)
      simp only [σ]
      simp only [Array.getElem_toList]
      split <;> simp_all
    have hinj : Function.Injective σ := by
      intro r r' hrr'
      have h1 := hσ r
      have h2 := hσ r'
      rw [hrr', ← h2] at h1
      exact Fin.ext ((List.Nodup.getElem_inj hnodup).1 h1)
    refine ⟨σ, ⟨hinj, ?_⟩, ?_⟩
    · intro i
      apply Classical.byContradiction
      intro hi
      have hnd : (i :: (List.finRange map.numDims).map σ).Nodup := by
        refine List.nodup_cons.2 ⟨?_, ?_⟩
        · simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
          intro r hr
          exact hi ⟨r, hr⟩
        · exact (List.nodup_finRange _).map σ (fun a b hab h => hab (hinj h))
      have := List.Nodup.length_le_of_subset hnd
        (l₂ := List.finRange map.numDims) (fun x _ => List.mem_finRange x)
      simp at this
      omega
    · apply List.ext_getElem
      · simp [hlen]
      · intro r h1 h2
        simpa using hσ ⟨r, by omega⟩
  · rintro ⟨σ, ⟨hinj, -⟩, h⟩
    have hlen : map.results.toList.length = map.numDims := by simp [h]
    simp only [isPermutation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Array.all_eq_true]
    refine ⟨⟨by simpa using hlen, ?_⟩, ?_⟩
    · intro r hr
      have : map.results[r] = .dim (σ ⟨r, by simp at hlen; omega⟩) := by
        rw [← Array.getElem_toList]
        simp [h]
      simp [this]
    · rw [h]
      exact (List.nodup_finRange _).map _ (fun a b hab hdim => hab (hinj (by simpa using hdim)))

end
end Veir

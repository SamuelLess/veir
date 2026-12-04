module

public import Veir.Dialects.Linalg.Model
public import Veir.Dialects.Linalg.Properties
public import Veir.ForLean

public section

/-!
  # Lemmas about the reference model of `linalg.generic`

  The loop nest of `Linalg.Model.generic` whose body yields block arguments, for any number of
  operands (`generic_proj`), and the accesses and loop bounds of permutation maps. They are
  used in `Veir.Dialects.Linalg.InterpreterLemmas` to show what a `linalg.generic` with a
  projection body computes.
-/

namespace Veir

open Veir.Data

/-! ## Indices -/

namespace Data.Tensor

theorem inBounds_iff : ∀ {idx shape : List Nat}, InBounds idx shape ↔
    idx.length = shape.length ∧
      ∀ r (h : r < idx.length) (h' : r < shape.length), idx[r] < shape[r]
  | [], [] => by simp [InBounds]
  | [], _ :: _ => by simp [InBounds]
  | _ :: _, [] => by simp [InBounds]
  | i :: is, d :: ds => by
    have ih := inBounds_iff (idx := is) (shape := ds)
    simp only [InBounds, ih, List.length_cons]
    constructor
    · rintro ⟨h, hl, hr⟩
      refine ⟨by omega, fun r h1 h2 => ?_⟩
      cases r with
      | zero => simpa using h
      | succ r => simpa using hr r (by simpa using h1) (by simpa using h2)
    · rintro ⟨hl, hr⟩
      exact ⟨by simpa using hr 0 (by simp) (by simp), by omega,
        fun r h1 h2 => hr (r + 1) (by simpa using h1) (by simpa using h2)⟩

end Data.Tensor

namespace Linalg.Model

variable {α : Type}

/-- `generic` folds the steps of the loop nest over the loop indices. -/
theorem generic_eq_foldl {maps : Array AffineMapAttr} {numInputs : Nat} {bounds : List Nat}
    {body : List Nat → Array α → Array α} {operands : Array (Tensor α)} :
    generic maps numInputs bounds body operands =
      ((Tensor.indices bounds).foldl (fun ops idx =>
        writeResults maps numInputs ops idx (body idx (readArgs maps ops idx))) operands).extract
        numInputs := by
  simp only [generic, genericM, Id.run, List.foldlM_pure, bind_pure_comp, map_pure]
  rfl

/-! ## Permutations -/

/-- `findSome?` finds the only value that `g` returns on `l`. -/
private theorem _root_.List.findSome?_eq_some_of_unique {l : List β} {g : β → Option γ} {v : γ}
    (hex : ∃ x ∈ l, g x = some v) (huniq : ∀ x ∈ l, ∀ w, g x = some w → w = v) :
    l.findSome? g = some v := by
  induction l with
  | nil => simp at hex
  | cons x l ih =>
    simp only [List.findSome?_cons]
    cases hx : g x with
    | some w => simp [huniq x (by simp) w hx]
    | none =>
      apply ih
      · obtain ⟨y, hy, hgy⟩ := hex
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · simp [hx] at hgy
        · exact ⟨y, hy, hgy⟩
      · intro y hy w h
        exact huniq y (by simp [hy]) w h

/-- The index accessed by a permutation `π` with results `d<σ 0>, ..., d<σ (n-1)>`. -/
theorem access_of_results {π : AffineMapAttr} {σ : Fin π.numDims → Fin π.numDims}
    (hres : π.results.toList = (List.finRange π.numDims).map (fun r => .dim (σ r)))
    (idx : List Nat) :
    access π idx = (List.finRange π.numDims).map fun r => idx[(σ r).val]?.getD 0 := by
  simp [access, evalMap, hres, evalExpr]

/-- The integer index evaluated by a permutation, see `access_of_results`. -/
theorem evalMap_of_results {π : AffineMapAttr} {σ : Fin π.numDims → Fin π.numDims}
    (hres : π.results.toList = (List.finRange π.numDims).map (fun r => .dim (σ r)))
    (idx : List Nat) :
    evalMap π idx =
      (List.finRange π.numDims).map fun r => ((idx[(σ r).val]?.getD 0 : Nat) : Int) := by
  simp [evalMap, hres, evalExpr]

/--
  The loop bounds of a generic whose two operands have the shape `shape` and the indexing map
  `π`, a permutation with results `d<σ 0>, ..., d<σ (n-1)>`: the bound of loop `σ r` is the
  dimension `r` of `shape`.
-/
theorem loopBounds_of_permutation {props : LinalgGenericProperties} {π : AffineMapAttr}
    {σ : Fin π.numDims → Fin π.numDims} (hinj : Function.Injective σ)
    (hsurj : ∀ i, ∃ r, σ r = i)
    (hres : π.results.toList = (List.finRange π.numDims).map (fun r => .dim (σ r)))
    {shapes : Array (Array Nat)} {shape : Array Nat} {rest : List (AffineMapAttr × Array Nat)}
    (hzip : (props.indexingMaps.zip shapes).toList = (π, shape) :: rest)
    (hloops : props.iteratorTypes.size = π.numDims) (hrank : shape.size = π.numDims) :
    ∃ bounds, props.loopBounds shapes = some bounds ∧
      bounds.length = π.numDims ∧
      ∀ r : Fin π.numDims, bounds[(σ r).val]? = shape[r.val]? := by
  have hsrc : ∀ r : Fin π.numDims, LinalgGenericProperties.loopSource?
      (props.indexingMaps.zip shapes) (σ r) = some (shape[r.val]!, 0) := by
    intro r
    rw [LinalgGenericProperties.loopSource?, ← Array.findSome?_toList, Array.toList_zipIdx, hzip,
      List.zipIdx_cons, List.findSome?_cons]
    simp only []
    rw [← Array.findSome?_toList, Array.toList_zip, hres,
      List.findSome?_eq_some_of_unique (v := (shape[r.val]!, 0))]
    · refine ⟨(AffineExpr.dim (σ r), shape[r.val]!), ?_, by simp⟩
      rw [List.mem_iff_getElem]
      refine ⟨r.val, by simp [hrank], ?_⟩
      simp [List.getElem_zip, getElem!_pos, hrank]
    · intro x hx w hw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      simp [List.getElem_zip] at hk hw
      obtain ⟨hσ, rfl⟩ := hw
      have := hinj (Fin.ext hσ)
      subst this
      rw [getElem!_pos shape k (by omega)]
  simp only [LinalgGenericProperties.loopBounds, LinalgGenericProperties.loopSizes,
    Array.toList_map, Array.toList_range]
  obtain ⟨bounds, hb⟩ := List.mapM_option_isSome
    (f := fun x : Option (Nat × Nat) => x.map (·.1))
    (l := (List.range props.iteratorTypes.size).map
      (LinalgGenericProperties.loopSource? (props.indexingMaps.zip shapes))) (by
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨r, hr⟩ := hsurj ⟨i, by omega⟩
      have := hsrc r
      rw [hr] at this
      simp [this])
  refine ⟨bounds, hb, by simp [← List.length_of_mapM_option_eq_some hb, hloops], fun r => ?_⟩
  have hr : (σ r).val < props.iteratorTypes.size := by omega
  rw [← List.getElem?_of_mapM_option_eq_some hb (σ r).val]
  simp [hsrc r, getElem!_pos, hrank, hr]

/-! ## Projection bodies with any number of operands -/

/-- An empty tensor, so that `ops[m]!` can be written in the statements below. -/
instance [Inhabited α] : Inhabited (Data.Tensor α) := ⟨⟨[], fun _ => default⟩⟩

/--
  The operands `ops` are the operands `ops0` of a generic with `n` inputs whose body yields
  the block arguments `ks`, after the positions `ws` have been written: output `m - n`
  holds the elements of operand `ks[m - n]` at `ws`, and every other element is unchanged.
-/
@[expose]
def ProjInv [Inhabited α] (n : Nat) (ks : Array Nat) (ops0 ops : Array (Data.Tensor α))
    (ws : List (List Nat)) : Prop :=
  ops.size = ops0.size ∧ ∀ m, m < ops.size →
    ops[m]!.shape = ops0[m]!.shape ∧
    ∀ b, ops[m]!.get b = if n ≤ m ∧ b ∈ ws then ops0[ks[m - n]!]!.get b else ops0[m]!.get b

private theorem step_proj [Inhabited α] {π : AffineMapAttr} {maps : Array AffineMapAttr}
    {n : Nat} {ks : Array Nat} {body : List Nat → Array α → Array α}
    {ops0 ops : Array (Data.Tensor α)} {ws : List (List Nat)} {idx : List Nat}
    (hbody : ∀ idx args, body idx args = ks.map (args[·]!))
    (hmaps : ∀ k, k < ops0.size → maps[k]! = π) (hks : ∀ j (h : j < ks.size), ks[j] < ops0.size)
    (hsize : n + ks.size = ops0.size)
    (hinv : ProjInv n ks ops0 ops ws) (hfresh : access π idx ∉ ws) :
    ProjInv n ks ops0 (writeResults maps n ops idx (body idx (readArgs maps ops idx)))
      (access π idx :: ws) := by
  obtain ⟨hs, hget⟩ := hinv
  refine ⟨by simp [writeResults, hs], fun m hm => ?_⟩
  have hm' : m < ops.size := by simpa [writeResults] using hm
  obtain ⟨hshape, hgetm⟩ := hget m hm'
  simp only [writeResults, readArgs, hbody]
  rw [getElem!_pos _ m (by simpa using hm'), Array.getElem_mapIdx]
  by_cases hnm : n ≤ m
  · have hj : m - n < ks.size := by omega
    have hkj := hks (m - n) hj
    have hread : (Array.map (fun i => (ops.mapIdx fun k t => t.get (access maps[k]! idx))[i]!) ks)[m - n]?
        = some (ops0[ks[m - n]]!.get (access π idx)) := by
      rw [Array.getElem?_map, Array.getElem?_eq_getElem hj]
      simp only [Option.map_some, Option.some.injEq]
      rw [getElem!_pos _ ks[m - n] (by simp; omega), Array.getElem_mapIdx, hmaps _ hkj,
        ← getElem!_pos ops ks[m - n] (by omega)]
      rw [(hget _ (by omega)).2]
      simp [hfresh]
    simp only [hnm, ite_true, hread, Data.Tensor.set, hmaps m (by omega)]
    refine ⟨by rw [← getElem!_pos ops m hm']; exact hshape, fun b => ?_⟩
    rw [← getElem!_pos ops m hm', hgetm b]
    by_cases hb : b = access π idx
    · subst hb; simp [getElem!_pos ks (m - n) hj]
    · simp [hb, hnm]
  · simp only [hnm, ite_false]
    refine ⟨by rw [← getElem!_pos ops m hm']; exact hshape, fun b => ?_⟩
    rw [← getElem!_pos ops m hm', hgetm b]
    simp [hnm]

private theorem foldl_proj [Inhabited α] {π : AffineMapAttr} {maps : Array AffineMapAttr}
    {n : Nat} {ks : Array Nat} {body : List Nat → Array α → Array α}
    {ops0 : Array (Data.Tensor α)}
    (hbody : ∀ idx args, body idx args = ks.map (args[·]!))
    (hmaps : ∀ k, k < ops0.size → maps[k]! = π) (hks : ∀ j (h : j < ks.size), ks[j] < ops0.size)
    (hsize : n + ks.size = ops0.size) (l : List (List Nat)) (ops : Array (Data.Tensor α))
    (ws : List (List Nat)) (hinv : ProjInv n ks ops0 ops ws)
    (hfresh : ∀ idx ∈ l, access π idx ∉ ws) (hnodup : (l.map (access π)).Nodup) :
    ProjInv n ks ops0 (l.foldl (fun ops idx => writeResults maps n ops idx
        (body idx (readArgs maps ops idx))) ops) ((l.map (access π)).reverse ++ ws) := by
  induction l generalizing ops ws with
  | nil => simpa using hinv
  | cons idx l ih =>
    simp only [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    have := ih _ _ (step_proj hbody hmaps hks hsize hinv (hfresh idx (by simp)))
      (fun i hi => by
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hnodup.1 ⟨i, hi, h⟩, hfresh i (by simp [hi])⟩) hnodup.2
    simpa using this

/--
  A generic with `n` inputs whose operands are all indexed by `π`, whose body yields the
  block arguments `ks`, and whose loops access distinct positions, returns as output `j` the
  operand `ks[j]` at every accessed position, and the init `j` elsewhere.
-/
theorem generic_proj [Inhabited α] {π : AffineMapAttr} {maps : Array AffineMapAttr}
    {n : Nat} {ks : Array Nat} {body : List Nat → Array α → Array α}
    {ops0 : Array (Data.Tensor α)}
    (hbody : ∀ idx args, body idx args = ks.map (args[·]!))
    (hmaps : ∀ k, k < ops0.size → maps[k]! = π) (hks : ∀ j (h : j < ks.size), ks[j] < ops0.size)
    (hsize : n + ks.size = ops0.size) (bounds : List Nat)
    (hnodup : ((Data.Tensor.indices bounds).map (access π)).Nodup) :
    ∃ ops, generic maps n bounds body ops0 = ops.extract n ∧
      ProjInv n ks ops0 ops ((Data.Tensor.indices bounds).map (access π)).reverse := by
  have h := foldl_proj hbody hmaps hks hsize (Data.Tensor.indices bounds) ops0 []
    ⟨rfl, fun m _ => ⟨rfl, fun b => by simp⟩⟩ (by simp) hnodup
  exact ⟨_, generic_eq_foldl, by simpa using h⟩

/-! ## Accesses of a permutation -/

/-- A permutation `π` accesses every position within the operand shape `shape`. -/
theorem access_surjective {π : AffineMapAttr} {σ : Fin π.numDims → Fin π.numDims}
    (hinj : Function.Injective σ) (hsurj : ∀ i, ∃ r, σ r = i)
    (hres : π.results.toList = (List.finRange π.numDims).map (fun r => .dim (σ r)))
    {bounds : List Nat} {shape : Array Nat} (hrank : shape.size = π.numDims)
    (hblen : bounds.length = π.numDims)
    (hbget : ∀ r : Fin π.numDims, bounds[(σ r).val]? = shape[r.val]?)
    {j : List Nat} (hj : Data.Tensor.InBounds j shape.toList) :
    ∃ idx ∈ Data.Tensor.indices bounds, access π idx = j := by
  let τ : Fin π.numDims → Fin π.numDims := fun i => Classical.choose (hsurj i)
  have hστ : ∀ i, σ (τ i) = i := fun i => Classical.choose_spec (hsurj i)
  have hτσ : ∀ r, τ (σ r) = r := fun r => hinj (hστ (σ r))
  have hslen : shape.toList.length = π.numDims := by simpa using hrank
  obtain ⟨hjlen, hjlt⟩ := Data.Tensor.inBounds_iff.mp hj
  refine ⟨(List.finRange π.numDims).map fun i => j[(τ i).val]?.getD 0, ?_, ?_⟩
  · rw [Data.Tensor.mem_indices, Data.Tensor.inBounds_iff]
    refine ⟨by simp [hblen], fun i h1 h2 => ?_⟩
    simp only [List.length_map, List.length_finRange] at h1
    have hb := hbget (τ ⟨i, h1⟩)
    have hτ := (τ ⟨i, h1⟩).isLt
    rw [hστ, List.getElem?_eq_getElem h2, Array.getElem?_eq_getElem (by omega)] at hb
    have := hjlt (τ ⟨i, h1⟩).val (by omega) (by omega)
    simp only [Option.some.injEq] at hb
    simp only [Array.getElem_toList] at this
    simp [List.getElem?_eq_getElem (show (τ ⟨i, h1⟩).val < j.length by omega), hb, this]
  · rw [access_of_results hres]
    apply List.ext_getElem (by simp [hjlen, hslen])
    intro r h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    have hτσr := hτσ ⟨r, h1⟩
    have hlen : (σ ⟨r, h1⟩).val < π.numDims := (σ ⟨r, h1⟩).isLt
    simp [hτσr, List.getElem?_eq_getElem (show r < j.length by omega)]

/-- A permutation `π` accesses distinct positions at distinct loop indices. -/
theorem access_injective {π : AffineMapAttr} {σ : Fin π.numDims → Fin π.numDims}
    (hsurj : ∀ i, ∃ r, σ r = i)
    (hres : π.results.toList = (List.finRange π.numDims).map (fun r => .dim (σ r)))
    {bounds : List Nat} (hblen : bounds.length = π.numDims) {idx idx' : List Nat}
    (h : idx ∈ Data.Tensor.indices bounds) (h' : idx' ∈ Data.Tensor.indices bounds)
    (heq : access π idx = access π idx') : idx = idx' := by
  obtain ⟨hlen, -⟩ := Data.Tensor.inBounds_iff.mp (Data.Tensor.mem_indices.mp h)
  obtain ⟨hlen', -⟩ := Data.Tensor.inBounds_iff.mp (Data.Tensor.mem_indices.mp h')
  rw [access_of_results hres, access_of_results hres] at heq
  apply List.ext_getElem (by omega)
  intro i h1 h2
  obtain ⟨r, hr⟩ := hsurj ⟨i, by omega⟩
  have := congrArg (·[r.val]?) heq
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by simp)] at this
  have hv : (σ r).val = i := by rw [hr]
  simp only [Option.map_some, Option.some.injEq, List.getElem_finRange] at this
  have hc : ∀ (h1 : List.length (List.finRange π.numDims) = π.numDims) h2,
      (Fin.cast h1 ⟨r.val, h2⟩ : Fin π.numDims) = r := fun _ _ => Fin.ext rfl
  rw [hc, hv] at this
  simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

/--
  A generic whose operands all have the shape `shape` and the indexing map `π`, a permutation
  with results `d<σ 0>, ..., d<σ (n-1)>`, with the loop bounds of `loopBounds_of_permutation`,
  accesses its operands within bounds.
-/
theorem accessesInBounds_of_permutation {π : AffineMapAttr} {σ : Fin π.numDims → Fin π.numDims}
    (hres : π.results.toList = (List.finRange π.numDims).map (fun r => .dim (σ r)))
    {maps : Array AffineMapAttr} {n : Nat} (hmaps : maps = Array.replicate n π)
    {bounds : List Nat} {shape : Array Nat} (hrank : shape.size = π.numDims)
    (hblen : bounds.length = π.numDims)
    (hbget : ∀ r : Fin π.numDims, bounds[(σ r).val]? = shape[r.val]?) :
    AccessesInBounds maps bounds ((Array.replicate n shape).map (·.toList)) := by
  intro idx hidx k hk
  obtain ⟨hidxlen, hidxlt⟩ := Data.Tensor.inBounds_iff.mp (Data.Tensor.mem_indices.mp hidx)
  have hk' : k < n := by simpa using hk
  have hmapk : maps[k]! = π := by simp [hmaps, getElem!_pos, hk']
  have hshapek : ((Array.replicate n shape).map (·.toList))[k] = shape.toList := by simp
  rw [hmapk, hshapek, evalMap_of_results hres]
  refine ⟨by simp, ?_⟩
  rw [Data.Tensor.inBounds_iff]
  refine ⟨by simp [hrank], fun r h1 h2 => ?_⟩
  simp only [List.length_map, List.length_finRange] at h1
  have hσr : (σ ⟨r, h1⟩).val < idx.length := by omega
  have hb := hbget ⟨r, h1⟩
  rw [List.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at hb
  have := hidxlt (σ ⟨r, h1⟩).val hσr (by omega)
  simp only [Option.some.injEq] at hb
  simp only [hb] at this
  simp [List.getElem?_eq_getElem hσr, this]

/-- A permutation `π` accesses distinct positions at the loop indices. -/
theorem nodup_map_access_of_permutation {π : AffineMapAttr}
    {σ : Fin π.numDims → Fin π.numDims} (hsurj : ∀ i, ∃ r, σ r = i)
    (hres : π.results.toList = (List.finRange π.numDims).map (fun r => .dim (σ r)))
    {bounds : List Nat} (hblen : bounds.length = π.numDims) :
    ((Data.Tensor.indices bounds).map (access π)).Nodup := by
  have hind : (Data.Tensor.indices bounds).Nodup := by
    unfold List.Nodup
    refine List.Pairwise.of_map (S := (· ≠ ·)) (R := (· ≠ ·)) (Data.Tensor.linearIndex bounds)
      (fun a b h hab => h (hab ▸ rfl)) ?_
    rw [Data.Tensor.map_linearIndex_indices]
    exact List.nodup_range
  unfold List.Nodup
  rw [List.pairwise_map]
  exact hind.imp_of_mem fun hx hy hne h => hne (access_injective hsurj hres hblen hx hy h)

end Linalg.Model

end Veir

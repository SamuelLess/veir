module

public import Veir.Dialects.Linalg.ModelLemmas
public import Veir.Dialects.Linalg.Interpreter
public import Veir.Dialects.Linalg.InterpreterCTreeLemmas
import all Veir.Dialects.Linalg.OpInfo -- unfold `Linalg.operandShapeAndElementType`

public section

/-!
  # Lemmas about the interpretation of `linalg.generic`

  The main result is `Linalg.interpretGeneric_projection_any`: a `linalg.generic` whose
  operands all have the same tensor type, whose indexing maps are all the same permutation and
  whose body yields the block arguments `ks`, returns its operands `ks`.
  This is what erasing such an identity `linalg.generic` relies on.
-/

namespace Veir

open Veir.Data


/-! ## The pure model with a projection body -/

/-- The values that a body yielding the block arguments `ks` yields. -/
@[expose]
def Linalg.projectionValues (ks : Array Nat) (_idx : List Nat) (args : Array RuntimeValue) :
    Array RuntimeValue :=
  ks.map (args[·]!)

theorem Linalg.Model.genericM_interp_of_ok {α : Type} {maps : Array AffineMapAttr}
    {numInputs : Nat} {bounds : List Nat} {body : List Nat → Array α → Interp (Array α)}
    {f : List Nat → Array α → Array α} {operands : Array (Data.Tensor α)}
    (h : ∀ idx args, args.size = operands.size → body idx args = .ok (f idx args)) :
    Model.genericM maps numInputs bounds body operands =
      .ok (Model.generic maps numInputs bounds f operands) := by
  have : ∀ (l : List (List Nat)) (ops : Array (Data.Tensor α)), ops.size = operands.size →
      l.foldlM (m := Interp) (fun ops idx => do
        let results ← body idx (Model.readArgs maps ops idx)
        pure (Model.writeResults maps numInputs ops idx results)) ops =
      .ok (l.foldl (fun ops idx =>
        Model.writeResults maps numInputs ops idx (f idx (Model.readArgs maps ops idx))) ops) := by
    intro l
    induction l with
    | nil => intro ops _; rfl
    | cons idx l ih =>
      intro ops hops
      simp only [List.foldlM_cons, List.foldl_cons]
      rw [h idx _ (by simpa [Model.readArgs] using hops)]
      exact ih _ (by simpa [Model.writeResults] using hops)
  unfold Model.genericM
  rw [this _ _ rfl, Model.generic_eq_foldl]
  rfl

/--
  A `linalg.generic` whose loop nest is set up has one type and one tensor per operand, and its
  inputs.
-/
theorem Linalg.genericLoop_size {props : LinalgGenericProperties}
    {operandTypes : Array TypeAttr} {operands : Array RuntimeValue} {bounds : List Nat}
    {tensors : Array (Data.Tensor RuntimeValue)}
    (h : Linalg.genericLoop props operandTypes operands = .ok (bounds, tensors)) :
    operandTypes.size = operands.size ∧ tensors.size = operands.size ∧
      props.numInputs ≤ operands.size := by
  unfold Linalg.genericLoop at h
  split at h
  · cases h
  · next hsize =>
    simp only [not_or, Decidable.not_not, Nat.not_lt] at hsize
    dsimp only at h
    split at h
    · next tensors' _ htens =>
      split at h
      · cases h
        refine ⟨hsize.1, ?_, hsize.2⟩
        have := Array.size_eq_of_mapM_eq_some htens
        simpa [hsize.1] using this.symm
      · cases h
    · cases h

/-- A `linalg.generic` returns one value per result type. -/
theorem Linalg.size_of_interpretGenericWith {props : LinalgGenericProperties}
    {resultTypes operandTypes : Array TypeAttr}
    {body : Array RuntimeValue → Interp (Array RuntimeValue)}
    {operands results : Array RuntimeValue}
    (h : Linalg.interpretGenericWith props resultTypes operandTypes body operands = .ok results) :
    results.size = resultTypes.size := by
  simp only [Linalg.interpretGenericWith, Bind.bind] at h
  split at h <;> try cases h
  split at h <;> try cases h
  simp only [Linalg.genericResults] at h
  split at h
  · next hconf => cases h; exact hconf.1
  · cases h

/--
  `interpretGeneric ks` runs the pure loop nest `Model.generic` with the body
  `projectionValues ks`, if `ks` are block arguments and there is one per output.
-/
theorem Linalg.interpretGeneric_eq {props : LinalgGenericProperties}
    {resultTypes operandTypes : Array TypeAttr} {ks : Array Nat} {operands : Array RuntimeValue}
    (hks : ∀ k ∈ ks, k < operands.size) (hsize : props.numInputs + ks.size = operands.size) :
    Linalg.interpretGeneric props resultTypes operandTypes ks operands =
      Linalg.genericLoop props operandTypes operands >>= fun bt =>
        Linalg.genericResults resultTypes (Model.generic props.indexingMaps props.numInputs bt.1
          (Linalg.projectionValues ks) bt.2) := by
  unfold Linalg.interpretGeneric Linalg.interpretGenericWith
  cases hloop : Linalg.genericLoop props operandTypes operands with
  | ok bt =>
    obtain ⟨bounds, tensors⟩ := bt
    have htens := (Linalg.genericLoop_size hloop).2.1
    simp only [Interp.bind_ok]
    rw [Linalg.Model.genericM_interp_of_ok (f := Linalg.projectionValues ks)]
    · rfl
    · intro idx args hargs
      have hall : (ks.all (· < args.size)) = true := by
        rw [Array.all_eq_true]
        intro i hi
        simpa [hargs, htens] using hks _ (Array.getElem_mem hi)
      have hn : (ks.map (args[·]!)).size = operands.size - props.numInputs := by
        simp only [Array.size_map]
        omega
      simp only [Linalg.projectionBody, hall, ite_true, Interp.bind_ok, Linalg.checkYield, hn]
      rfl
  | fail _ => rfl
  | ub _ => rfl

/-! ## Erasing an identity `linalg.generic` -/

/-- The elements of a runtime tensor, `#[]` for any other value. -/
@[expose]
def Linalg.tensorElems : RuntimeValue → Array RuntimeValue
  | .tensor _ e => e
  | _ => #[]

private theorem Linalg.mapM_operandTensor {ty : TypeAttr} {t : TensorType}
    (hty : ty.val = .tensorType t) :
    ∀ (l : List RuntimeValue), (∀ v ∈ l, v.Conforms ty) →
      ((List.replicate l.length ty).zip l).mapM (fun (type, value) =>
        Linalg.operandTensor type value) =
        some (l.map fun v => Data.Tensor.ofArray t.shape.toList (Linalg.tensorElems v))
  | [], _ => rfl
  | v :: l, h => by
    obtain ⟨e, rfl, -, hv, -⟩ := Linalg.operandTensor_of_conforms hty (h v (by simp))
    have ih := Linalg.mapM_operandTensor hty l (fun w hw => h w (by simp [hw]))
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.mapM_cons, hv, ih]
    rfl

/--
  A `linalg.generic` whose operands all have the same tensor type `ty`, whose indexing maps
  are all the same permutation `π` over the loops, and whose body only yields the block
  arguments `ks` (`bodyProjection? = some ks`), returns the operands `ks`.

  The hypotheses `hloops`, `hrank` and `hsize` hold for a verified operation.
-/
theorem Linalg.interpretGeneric_projection_any {props : LinalgGenericProperties}
    {π : AffineMapAttr} {t : TensorType} {ty : TypeAttr}
    {operands : Array RuntimeValue} {ks : Array Nat}
    (hty : ty.val = .tensorType t)
    (hmaps : props.indexingMaps = Array.replicate operands.size π) (hπ : π.isPermutation = true)
    (hloops : props.iteratorTypes.size = π.numDims) (hrank : t.shape.size = π.numDims)
    (hne : 0 < operands.size) (hsize : props.numInputs + ks.size = operands.size)
    (hks : ∀ j (h : j < ks.size), ks[j] < operands.size)
    (hconf : ∀ v ∈ operands, v.Conforms ty) :
    Linalg.interpretGeneric props (Array.replicate ks.size ty) (Array.replicate operands.size ty)
      ks operands = .ok (ks.map (operands[·]!)) := by
  obtain ⟨σ, ⟨hinj, hsurj⟩, hres⟩ := (AffineMapAttr.isPermutation_iff_bijective π).1 hπ
  obtain ⟨N, hN⟩ : ∃ N, operands.size = N + 1 := ⟨operands.size - 1, by omega⟩
  obtain ⟨bounds, hbounds, hblen, hbget⟩ := Model.loopBounds_of_permutation
    (props := props) (shapes := Array.replicate operands.size t.shape)
    (rest := List.replicate N (π, t.shape))
    hinj hsurj hres (by simp [hmaps, hN, List.replicate_succ]) hloops hrank
  have hshapes : Linalg.operandShapes (Array.replicate operands.size ty) =
      Array.replicate operands.size t.shape := by
    have h : (Linalg.operandShapeAndElementType ty.val).1 = t.shape := by
      rw [hty]; rfl
    simp [Linalg.operandShapes, h]
  let T : RuntimeValue → Data.Tensor RuntimeValue := fun v =>
    Data.Tensor.ofArray t.shape.toList (Linalg.tensorElems v)
  have htens : ((Array.replicate operands.size ty).zip operands).mapM (fun (type, value) =>
      Linalg.operandTensor type value) = some (operands.map T) := by
    rw [Array.mapM_eq_mapM_toList, Array.toList_zip, Array.toList_replicate,
      ← Array.length_toList,
      Linalg.mapM_operandTensor hty _ (fun v hv => hconf v (by simpa using hv))]
    simp only [Functor.map, Option.map_some]
    congr 1
    apply Array.ext'
    simp [T]
  have hacc := Model.accessesInBounds_of_permutation hres hmaps hrank hblen hbget
  have hnodup := Model.nodup_map_access_of_permutation hsurj hres hblen
  obtain ⟨ops, hgen, hs, hget⟩ := Model.generic_proj (π := π) (maps := props.indexingMaps)
    (n := props.numInputs) (ks := ks) (body := Linalg.projectionValues ks) (ops0 := operands.map T)
    (by intro idx args; rfl)
    (by intro k hk; simp only [Array.size_map] at hk; simp [hmaps, getElem!_pos, hk])
    (by simpa using hks) (by simpa using hsize) bounds hnodup
  have hops : ops.size = operands.size := by simpa using hs
  -- Output `j` is operand `ks[j]`.
  have hresults : (ops.extract props.numInputs).map
      (fun t => RuntimeValue.tensor t.shape.toArray t.toList.toArray) =
      ks.map (operands[·]!) := by
    apply Array.ext
    · simp only [Array.size_map, Array.size_extract]
      omega
    · intro j h1 h2
      have hj : j < ks.size := by simpa using h2
      have hm : props.numInputs + j < ops.size := by omega
      have hkj := hks j hj
      obtain ⟨hshape, hgetm⟩ := hget (props.numInputs + j) hm
      obtain ⟨e, he, -, -, hle⟩ :=
        Linalg.operandTensor_of_conforms hty (hconf operands[ks[j]] (Array.getElem_mem _))
      have hequiv : (ops[props.numInputs + j]).Equiv (T operands[ks[j]]) := by
        rw [← getElem!_pos ops _ hm]
        have hshape' : ops[props.numInputs + j]!.shape = t.shape.toList := by
          rw [hshape, getElem!_pos _ _ (by simp; omega)]
          simp [T, Data.Tensor.ofArray]
        refine ⟨by rw [hshape']; rfl, fun b hb => ?_⟩
        rw [hshape'] at hb
        obtain ⟨idx, hidx, hacc'⟩ := Model.access_surjective hinj hsurj hres
          hrank hblen hbget hb
        have hw : props.numInputs ≤ props.numInputs + j ∧
            b ∈ ((Data.Tensor.indices bounds).map (Model.access π)).reverse := by
          simp only [List.mem_reverse, List.mem_map]
          exact ⟨by omega, idx, hidx, hacc'⟩
        rw [hgetm b, ite_eq_left hw]
        simp [getElem!_pos, hj, hkj]
      have hshapeArr : ops[props.numInputs + j].shape.toArray = t.shape := by
        rw [hequiv.1]
        simp [T, Data.Tensor.ofArray]
      simp only [Array.getElem_map, Array.getElem_extract]
      rw [hequiv.toList_eq, hshapeArr]
      simp [T, Linalg.tensorElems, he, getElem!_pos, hkj, hle]
  have hconfres : RuntimeValue.ArrayConforms (ks.map (operands[·]!))
      (Array.replicate ks.size ty) := by
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [Array.size_map] at hi
    rw [getElem!_pos (ks.map (operands[·]!)) i (by simpa using hi),
      getElem!_pos (Array.replicate ks.size ty) i (by simpa using hi), Array.getElem_map,
      Array.getElem_replicate, getElem!_pos operands _ (hks i hi)]
    exact hconf _ (Array.getElem_mem _)
  rw [Linalg.interpretGeneric_eq (fun k hk => by
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hk
      exact hks i hi) hsize]
  simp only [Linalg.genericLoop, hshapes, htens, hbounds]
  rw [ite_eq_right (by simp; omega), ite_eq_left hacc]
  simp only [Interp.bind_ok, Linalg.genericResults, hgen, hresults, ite_eq_left hconfres]

end Veir

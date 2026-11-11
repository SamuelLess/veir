module

public import Veir.Dialects.Linalg.Interpreter
public import Veir.Interpreter.Refinement.Lemmas

public section

/-!
  # Refinement of the operands and results of `linalg.generic`

  The interpreter of `linalg.generic` reads its operands as tensors of `Linalg.Model`
  (`Linalg.operandTensor`) and writes its outputs back as runtime values
  (`Linalg.genericResults`). This file shows that both conversions preserve refinement,
  taking the refinement of runtime values to `Tensor.Rel` of it on tensors and back, so
  that the monotonicity of the model (`Linalg.Model.generic_rel`,
  `Linalg.Model.genericM_option_rel`) lifts to the interpreter.
-/

namespace Veir

open Veir.Data

/--
  Reading a refined operand as a tensor: if `v` reads as the tensor `T`, then a value `w`
  that refines `v` reads as a tensor that refines `T`. This covers tensor values (the shape
  and the elements in row-major order) as well as scalars (rank-0 tensors).
-/
theorem Linalg.operandTensor_isRefinedBy {ty : TypeAttr} {v w : RuntimeValue}
    {T : Data.Tensor RuntimeValue} (h : v ⊒ w) (hT : Linalg.operandTensor ty v = some T) :
    ∃ U, Linalg.operandTensor ty w = some U ∧ T.Rel RuntimeValue.isRefinedBy U := by
  unfold Linalg.operandTensor at hT ⊢
  split at hT
  · next t shape xs hty =>
    split at hT
    · next hsize =>
      cases hT
      obtain ⟨ys, rfl, hys⟩ := RuntimeValue.tensor_of_isRefinedBy h
      refine ⟨_, ?_, RuntimeValue.rel_ofArray_of_isRefinedBy h⟩
      simp only [hty, ← hys.1, hsize, and_self, ite_true]
    · cases hT
  · cases hT
  · next hnt _ =>
    cases hT
    refine ⟨⟨[], fun _ => w⟩, ?_, rfl, fun _ _ => h⟩
    split
    all_goals first
      | rfl
      | (exfalso; simp_all; exact hnt _ rfl)

/--
  Writing refined outputs back as runtime values: if `genericResults` succeeds on the outputs
  `outputs`, then it succeeds on outputs `outputs'` that refine them pointwise as tensors, and
  the results are refined. The conformance check carries over as refinement preserves
  conformance (`RuntimeValue.Conforms.of_isRefinedBy`).
-/
theorem Linalg.genericResults_isRefinedBy {resultTypes : Array TypeAttr}
    {outputs outputs' : Array (Data.Tensor RuntimeValue)} {results : Array RuntimeValue}
    (h : Linalg.Model.OperandsRel RuntimeValue.isRefinedBy outputs outputs')
    (hres : Linalg.genericResults resultTypes outputs = .ok results) :
    ∃ results', Linalg.genericResults resultTypes outputs' = .ok results' ∧
      results ⊒ results' := by
  obtain ⟨hsize, hrel⟩ := h
  simp only [Linalg.genericResults] at hres ⊢
  split at hres
  · next hconf =>
    cases hres
    have href : (outputs.map fun t => RuntimeValue.tensor t.shape.toArray t.toList.toArray) ⊒
        (outputs'.map fun t => RuntimeValue.tensor t.shape.toArray t.toList.toArray) := by
      refine ⟨by simp [hsize], fun i hi => ?_⟩
      simp only [Array.size_map] at hi
      simp only [getElem!_pos, Array.size_map, hi, hsize ▸ hi, Array.getElem_map]
      exact RuntimeValue.tensor_toList_isRefinedBy_of_rel (hrel i hi (hsize ▸ hi))
    have hconf' : RuntimeValue.ArrayConforms
        (outputs'.map fun t => RuntimeValue.tensor t.shape.toArray t.toList.toArray)
        resultTypes := by
      obtain ⟨hcsize, hcall⟩ := hconf
      refine ⟨by simpa [hsize] using hcsize, fun i hi => ?_⟩
      have hi' : i <
          (outputs.map fun t => RuntimeValue.tensor t.shape.toArray t.toList.toArray).size := by
        simpa [hsize] using hi
      exact (hcall i hi').of_isRefinedBy (href.2 i hi')
    exact ⟨_, ite_eq_left hconf', href⟩
  · cases hres

end Veir

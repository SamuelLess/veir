module

public import Veir.Interpreter.BodyProgram
public import Veir.Dialects.Linalg.InterpreterCTreeLemmas

/-!
  # Body programs and `linalg.generic`

  A body that only yields block arguments (`OperationPtr.bodyProjection?`,
  `OpRegionE.projectionHandler`, `Linalg.interpretGeneric`) is the body program
  `BodyProgram.projection ks`. This file shows that the summary by a program specializes to the
  summary by a projection, and states the pure model of a `linalg.generic` whose body is a
  program (`Linalg.interpretGenericProgram`).
-/

public section

namespace Veir

namespace BodyProgram

theorem mapM_projection_arg (l : List Nat) :
    ((l.map BodyRef.arg).mapM BodyRef.arg?) = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih, BodyRef.arg?]

theorem eq_map_arg_of_mapM_projection {ys : List BodyRef} {l : List Nat}
    (h : (ys.mapM BodyRef.arg?) = some l) : ys = l.map BodyRef.arg := by
  induction ys generalizing l with
  | nil => simp at h; simp [← h]
  | cons y ys ih =>
    cases y with
    | arg i =>
      simp only [List.mapM_cons, BodyRef.arg?, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff] at h
      obtain ⟨l', hl', hl⟩ := h
      cases hl
      simp [ih hl']
    | res _ _ => simp [List.mapM_cons, BodyRef.arg?] at h

/-- The program of a body that yields its block arguments `ks` is summarized as `ks`. -/
@[simp]
theorem projection?_projection (ks : Array Nat) : (projection ks).projection? = some ks := by
  have h := mapM_projection_arg ks.toList
  simp only [projection, projection?, Array.isEmpty_empty, ↓reduceIte, Array.toList_map, h,
    Option.map_some, Array.toArray_toList]

/-- A program that is summarized as yielding its block arguments `ks` is `projection ks`. -/
theorem eq_projection_of_projection? {p : BodyProgram} {ks : Array Nat}
    (h : p.projection? = some ks) : p = projection ks := by
  obtain ⟨ops, yields⟩ := p
  simp only [projection?] at h
  split at h
  · next hops =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    have hy := eq_map_arg_of_mapM_projection hl
    have hops' : ops = #[] := by simpa using hops
    simp only [projection, hops', mk.injEq, true_and]
    rw [← Array.toList_inj, hy]
    simp
  · cases h

theorem mapM_eval_arg (args : Array RuntimeValue) (results : Array (Array RuntimeValue))
    (l : List Nat) :
    (l.map BodyRef.arg).mapM (BodyRef.eval args results) =
      if l.all (· < args.size) then .ok (l.map (args[·]!)) else .fail none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mapM_cons, ih, BodyRef.eval, List.all_cons]
    by_cases ha : a < args.size
    · simp only [Array.getElem?_eq_getElem ha, ha, decide_true, Bool.true_and]
      split <;> simp [getElem!_pos, ha]
    · simp [ha]

/-- The program of a body that yields its block arguments `ks` computes that projection. -/
theorem eval_projection (ks : Array Nat) :
    (projection ks).eval = Linalg.projectionBody ks := by
  funext args
  obtain ⟨l⟩ := ks
  simp only [eval, projection, evalOps, List.foldlM_nil, Interp.pure_eq, Interp.bind_ok,
    List.map_toArray, mapM_eval_arg, Linalg.projectionBody, List.all_toArray]
  split <;> simp

end BodyProgram

/-- The handler of the program of a projection is the projection handler. -/
theorem OpRegionE.programHandler_projection (ks : Array Nat) :
    OpRegionE.programHandler (.projection ks) = OpRegionE.projectionHandler ks := by
  rw [OpRegionE.programHandler, BodyProgram.eval_projection,
    Linalg.projectionHandler_eq_bodyHandler]

/--
  Interpret a `linalg.generic` with the properties `props`, whose body is summarized by the
  program `p`, on the operands `operands` of types `operandTypes`: the pure model
  `Linalg.interpretGenericWith` on the function that `p` computes.
-/
@[expose]
def Linalg.interpretGenericProgram (props : LinalgGenericProperties)
    (resultTypes operandTypes : Array TypeAttr) (p : BodyProgram)
    (operands : Array RuntimeValue) : Interp (Array RuntimeValue) :=
  Linalg.interpretGenericWith props resultTypes operandTypes p.eval operands

/-- The model of the program of a projection is the model of the projection. -/
theorem Linalg.interpretGenericProgram_projection (props : LinalgGenericProperties)
    (resultTypes operandTypes : Array TypeAttr) (ks : Array Nat) (operands : Array RuntimeValue) :
    Linalg.interpretGenericProgram props resultTypes operandTypes (.projection ks) operands =
      Linalg.interpretGeneric props resultTypes operandTypes ks operands := by
  rw [Linalg.interpretGenericProgram, BodyProgram.eval_projection,
    Linalg.interpretGeneric_eq_interpretGenericWith]

end Veir

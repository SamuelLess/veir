module

public import Veir.Pass
public import Veir.PatternRewriter.Puddle.Builders
public import Veir.PatternRewriter.Puddle.Execution
public import Veir.PatternRewriter.Puddle.StaticInfo
public import Veir.PatternRewriter.Puddle.CTreeSemantics
public import Veir.PatternRewriter.Puddle.CTreeValidityTactics
public import Veir.Dialects.Linalg.DropOperand
meta import Veir.PatternRewriter.Puddle.Validity
import all Veir.PatternRewriter.Puddle.Validity
import all Veir.PatternRewriter.Puddle.CTreeValidity
import all Veir.PatternRewriter.Puddle.Definitions
import all Veir.GlobalOpInfo
import all Veir.Dialects.Linalg.OpInfo

/-!
  # Removing a dead input of a `linalg.generic` in Puddle

  `removeDeadInput21 j` removes the input `j` of a `linalg.generic` with two inputs and one
  init, with its indexing map and its block argument, when its body does not use that block
  argument (upstream MLIR's `DeduplicateAndRemoveDeadOperandsAndResults`), and the remaining
  operands give the same loop bounds. The new `linalg.generic` is created from static
  information (`CreateProg.operationWithInfo`), and gets a body built from its body program.

  **Projection bodies only.** Puddle only summarizes, and so only rewrites and creates, a body
  that yields its block arguments (`OpStaticInfo.bodyProjection?`): the agreement of the
  interpreter with the summary of a body with operations is not proved. So the pattern only
  removes a dead input of a `linalg.generic` whose body yields its other block arguments.

  Validity reduces to the pure model: the generic without its dead input computes the same
  results when the matched one succeeds (`Linalg.interpretGenericProgram_dropInput`), and a
  source whose model fails admits any target.

  **Lifting gap.** The root has a region, so the pattern is compiled with
  `Pattern.compileKeepOp`, which no lifting statement covers yet. Lifting the created
  `linalg.generic` also needs that the interpreter has no more behaviors than its summary
  (see `Linalg.interpretOp_generic_equiv`), which is open.
-/

namespace Veir

public section

open Puddle

/--
  The static information and the properties of the `linalg.generic` with static information
  `info` and properties `props`, without its input `j`, if that input is dead: the body yields
  block arguments other than `j`, and the remaining operands give the same loop bounds.
-/
@[expose]
def removeDeadInput? (j : Nat) (info : OpStaticInfo) (props : LinalgGenericProperties) :
    Option (OpStaticInfo × LinalgGenericProperties) :=
  match info.bodyProjection? with
  | none => none
  | some ks =>
    let p := BodyProgram.projection ks
    if j < props.numInputs ∧ p.usesArg j = false ∧ (p.dropArg j).projection?.isSome ∧
        (props.dropInput j).loopBounds
            (Linalg.operandShapes (info.operandTypes.eraseIdxIfInBounds j)) =
          props.loopBounds (Linalg.operandShapes info.operandTypes) then
      some ({ operandTypes := info.operandTypes.eraseIdxIfInBounds j
              bodyProgram? := some (p.dropArg j) },
        props.dropInput j)
    else none

/--
  The `linalg.generic` without its dead input computes the results of the matched one, in
  Puddle's CTree semantics: replacing the matched one by it is valid. Its static information
  summarizes its body as a projection, so Puddle interprets it.
-/
theorem sim_removeDeadInput {j : Nat} {props : propertiesOf (.linalg .generic : OpCode)}
    {info : OpStaticInfo} {ty : TypeAttr} {operands : Array RuntimeValue}
    {info' : OpStaticInfo} {props' : LinalgGenericProperties} (memory : MemoryState)
    (hr : removeDeadInput? j info props = some (info', props')) :
    info'.bodyProjection?.isSome = true ∧
    _root_.CTree.Sim CTree.Refines
      (_root_.CTree.bind
        (CTree.opSemantics (.linalg .generic) props' info' #[ty] (operands.eraseIdxIfInBounds j)
          memory)
        fun r => (_root_.CTree.CTree.ret (#[r.1[0]!], r.2.1, none) : FunctionTree _))
      (CTree.opSemantics (.linalg .generic) props info #[ty] operands memory) := by
  unfold removeDeadInput? at hr
  split at hr
  · cases hr
  rename_i ks hks
  simp only at hr
  split at hr
  · rename_i hg
    obtain ⟨hj, huse, hproj, hb⟩ := hg
    cases hr
    obtain ⟨ks', hks'⟩ := Option.isSome_iff_exists.mp hproj
    have hinfo' : (OpStaticInfo.mk (info.operandTypes.eraseIdxIfInBounds j)
        (some ((BodyProgram.projection ks).dropArg j))).bodyProjection? = some ks' := by
      simp [OpStaticInfo.bodyProjection?, hks']
    refine ⟨by simp [hinfo'], ?_⟩
    have heq := BodyProgram.eq_projection_of_projection? hks'
    -- The target is equivalent to the model of the generic without its dead input.
    refine CTree.sim_of_models (CTree.sim_bind_ret_first (CTree.opSemantics_generic_equiv hinfo'
      #[ty] (operands.eraseIdxIfInBounds j) memory (props := props.dropInput j)).1)
      (CTree.opSemantics_generic_equiv hks _ _ _).2 fun b hy => ?_
    obtain ⟨results, hm, rfl⟩ := Interp.map_eq_ok.mp hy
    have hm' : Linalg.interpretGenericProgram props #[ty] info.operandTypes
        (.projection ks) operands = .ok results :=
      (Linalg.interpretGenericProgram_projection _ _ _ _ _).trans hm
    have hd := Linalg.interpretGenericProgram_dropInput hj huse hb hm'
    rw [heq] at hd
    have hd := (Linalg.interpretGenericProgram_projection _ _ _ _ _).symm.trans hd
    obtain ⟨r, rfl⟩ := Array.size_eq_one_iff.mp
      (by simpa using Linalg.size_of_interpretGenericWith hm)
    exact ⟨(#[r], memory, none), by simp [hd, Interp.map], OperationResult.isRefinedBy_refl _⟩
  · cases hr

@[expose]
def removeDeadInput21 (j : Nat) : Pattern OpCode :=
  Pattern.Builder
    (do
      let t0 ← MatchProg.type (Attr := TypeAttr)
      let t1 ← MatchProg.type (Attr := TypeAttr)
      let t2 ← MatchProg.type (Attr := TensorType)
      let v0 ← MatchProg.value t0
      let v1 ← MatchProg.value t1
      let v2 ← MatchProg.value t2
      let root ← MatchProg.root (.linalg .generic) #[v0, v1, v2] #[t2]
      let info ← MatchProg.staticInfo root.op
      MatchProg.matchNative (info, root.properties)
        (fun (info, props) => (removeDeadInput? j info props).isSome)
      match j with
      | 0 => return (#[v1, v2], t2, info, root.properties)
      | _ => return (#[v0, v2], t2, info, root.properties))
    (fun (operands, t2, info, props) => do
      let (info', props') ← CreateProg.applyNative
        (Outputs := Handle OpCode .staticInfo × Handle OpCode (.prop (.linalg .generic)))
        (info, props) (fun (info, props) => removeDeadInput? j info props)
      let op ← CreateProg.operationWithInfo (.linalg .generic) operands #[t2] info' (.inr props')
      return op.res)
    (fun values => values)

example : (removeDeadInput21 0).StructurallyWellFormed := by native_decide

example : (removeDeadInput21 1).StructurallyWellFormed := by native_decide

/-- A `linalg.generic` with a dead input has a summarized body. -/
theorem bodyProjection?_isSome_of_removeDeadInput? {j : Nat} {info : OpStaticInfo}
    {props : LinalgGenericProperties} {values : OpStaticInfo × LinalgGenericProperties}
    (hr : removeDeadInput? j info props = some values) : info.bodyProjection?.isSome = true := by
  cases h : info.bodyProjection? with
  | none => simp [removeDeadInput?, h] at hr
  | some _ => rfl

/--
  Removing the dead input `j` of a `linalg.generic` with two inputs and one init is valid. Each
  input is proven separately, as the validity tactics only apply to a concrete `j`.
-/
theorem removeDeadInput21_valid {j : Nat} (hj : j = 0 ∨ j = 1) :
    CTree.Pattern.Valid (removeDeadInput21 j) := by
  rcases hj with rfl | rfl <;>
  · simp only [removeDeadInput21]
    simpPuddleValid
    intro _ _ _ v0 _ v1 _ v2 _ props info _ hsome memory
    obtain ⟨⟨info', props'⟩, hr⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hs, hsim⟩ := sim_removeDeadInput (operands := #[v0, v1, v2]) memory hr
    simp only [bodyProjection?_isSome_of_removeDeadInput? hr, hr, hs, ↓reduceIte]
    simpa using hsim

/-- Removing the dead first input of a `linalg.generic` with two inputs and one init is valid. -/
theorem removeDeadInput21_0_valid : CTree.Pattern.Valid (removeDeadInput21 0) :=
  removeDeadInput21_valid (.inl rfl)

/-- Removing the dead second input of a `linalg.generic` with two inputs and one init is valid. -/
theorem removeDeadInput21_1_valid : CTree.Pattern.Valid (removeDeadInput21 1) :=
  removeDeadInput21_valid (.inr rfl)

end

end Veir

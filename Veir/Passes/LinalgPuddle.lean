module

public import Veir.Pass
public import Veir.PatternRewriter.Puddle.Builders
public import Veir.PatternRewriter.Puddle.Execution
public import Veir.PatternRewriter.Puddle.StaticInfo
public import Veir.PatternRewriter.Puddle.CTreeSemantics
public import Veir.PatternRewriter.Puddle.CTreeValidityTactics
public import Veir.Dialects.Linalg.InterpreterLemmas
public import Veir.Passes.LinalgPackPuddle
public import Veir.Passes.LinalgDeadInputPuddle
meta import Veir.PatternRewriter.Puddle.Validity
import all Veir.PatternRewriter.Puddle.Validity
import all Veir.PatternRewriter.Puddle.CTreeValidity
import all Veir.PatternRewriter.Puddle.Definitions
import all Veir.GlobalOpInfo
import all Veir.Dialects.Linalg.OpInfo

/-!
  # `linalg` rewrites in Puddle

  The pass `linalg-puddle` applies the verified `linalg` rewrites written in Puddle, greedily:

  * the folds of `linalg.pack` and `linalg.unpack` (`Veir/Passes/LinalgPackPuddle.lean`);
  * the erasure of identity `linalg.generic`s (this file);
  * the removal of a dead input of a `linalg.generic` (`Veir/Passes/LinalgDeadInputPuddle.lean`).

  The patterns match the region of a `linalg.generic` through its static information
  (`MatchProg.staticInfo`), a Puddle-side summary of the body (`OpStaticInfo.bodyProjection?`).
  Puddle's CTree semantics interpret a `linalg.generic` whose body yields its block arguments
  `ks` with its CTree interpretation, which runs the body at every iteration point, with the body
  calls handled by `OpRegionE.projectionHandler ks` (`CTree.opSemantics`). That is equivalent to
  the pure model `Linalg.interpretGeneric ks` (`CTree.opSemantics_generic_equiv`).

  ## Erase identity `linalg.generic`

  `eraseIdentityGenericN nIn ks` replaces the results of a `linalg.generic` by the operands
  `ks` that its body yields, as upstream MLIR's `EraseIdentityLinalgOp`, when:

  * it has `nIn` inputs and `ks.size` inits, and one result per init;
  * its indexing maps are all equal, and a permutation (`isIdentityGenericPropsN`), with one
    loop per dimension, and as many dimensions as the rank of its operands (`rankMatchesMaps`);
  * its body only yields the block arguments `ks` (`bodyProjection? = some ks`);
  * its operands and its results all have the same tensor type. Upstream inserts a
    `tensor.cast` if the input and result types differ, which VeIR does not have. The inits
    and the results always have the same types in a verified operation.

  `eraseIdentityGeneric` (`eraseIdentityGenericN 1 #[0]`) replaces the result of a
  `linalg.generic` with one input and one init by its input, and `eraseIdentityGenericInit`
  (`eraseIdentityGenericN 1 #[1]`) by its init. The semantics of every instance reduce to
  `Linalg.interpretGeneric_projection_any`, but `Pattern.Valid` is proven per instance (with
  the tactic `eraseIdentityGenericN_valid`): the validity tactics evaluate the match program,
  which needs a concrete arity. The pass applies these two instances and the instances with
  two inputs and one init, or one input and two inits, that are proven.

  The root has a region, which `PatternRewriter.eraseOp!` cannot erase, so the pattern is
  compiled with `Pattern.compileKeepOp`: the root is left in place without uses.

  **Lifting gap.** `CTree.Pattern.Valid` is proven for these patterns, but the upstream lifting
  axioms (`Pattern.Valid.compile_preservesVerified`) only cover roots without regions, compiled
  with `Pattern.compile`. No lifting statement covers `Pattern.compileKeepOp` yet.
-/

namespace Veir

public section

open Puddle

/-! ## Matching the operation -/

/-- Match `n` values of type `ty`, in order. -/
@[expose]
def matchValues (ty : Handle OpCode .type) : Nat → MatchProg.Builder (Array (Handle OpCode .value))
  | 0 => pure #[]
  | n + 1 => do
    let values ← matchValues ty n
    let value ← MatchProg.value ty
    return values.push value

/--
  The properties of a `linalg.generic` with `nIn` inputs and `nOut` inits, whose indexing
  maps are all the same permutation `m`, with one loop per dimension of `m`.
-/
@[expose]
def isIdentityGenericPropsN (nIn nOut : Nat) (props : LinalgGenericProperties) : Bool :=
  props.numInputs == nIn && props.numOutputs == nOut &&
    props.indexingMaps.size == nIn + nOut &&
    props.indexingMaps.all (· == props.indexingMaps[0]!) &&
    props.indexingMaps[0]!.isPermutation &&
    props.iteratorTypes.size == props.indexingMaps[0]!.numDims

theorem isIdentityGenericPropsN_spec {nIn nOut : Nat} {props : LinalgGenericProperties}
    (h : isIdentityGenericPropsN nIn nOut props = true) :
    ∃ m, props.indexingMaps = Array.replicate (nIn + nOut) m ∧ m.isPermutation = true ∧
      props.numInputs = nIn ∧ props.iteratorTypes.size = m.numDims := by
  simp only [isIdentityGenericPropsN, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hin, -⟩, hsize⟩, hall⟩, hperm⟩, hloops⟩ := h
  refine ⟨props.indexingMaps[0]!, ?_, hperm, hin, hloops⟩
  apply Array.ext (by simp [hsize])
  intro i h1 _
  simpa using hall i h1

/--
  The rank of the tensor type `ty` is the number of dimensions of the indexing maps of
  `props`. The verifier ensures it, but the semantics of Puddle only knows the guards.
-/
@[expose]
def rankMatchesMaps (ty : TypeAttr) (props : LinalgGenericProperties) : Bool :=
  match ty.val with
  | .tensorType t => t.shape.size == props.indexingMaps[0]!.numDims
  | _ => false

/--
  The static information of a `linalg.generic` with `n` operands of type `ty`, whose body
  yields its block arguments `ks`. The operand types always hold at runtime, but the static
  information is universally quantified in the semantics of Puddle.
-/
@[expose]
def isIdentityGenericInfoN (n : Nat) (ks : Array Nat) (info : OpStaticInfo) (ty : TypeAttr) :
    Bool :=
  info.bodyProjection? == some ks && info.operandTypes == Array.replicate n ty

/-! ## The patterns -/

/--
  Replace the results of an identity `linalg.generic` with `nIn` inputs and `ks.size` inits,
  all of the same tensor type, whose body yields its block arguments `ks`, by its operands
  `ks`. Every instance with `0 < nIn + ks.size` and `ks[j] < nIn + ks.size` is valid
  (`sim_identityGenericN`), but each one is proven separately, as the validity
  tactics only apply to patterns of a concrete arity.
-/
@[expose]
def eraseIdentityGenericN (nIn : Nat) (ks : Array Nat) : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := TensorType)
      let operands ← matchValues ty (nIn + ks.size)
      let root ← MatchProg.root (.linalg .generic) operands (Array.replicate ks.size ty)
        (isIdentityGenericPropsN nIn ks.size)
      let info ← MatchProg.staticInfo root.op
      MatchProg.matchNative (info, ty, root.properties)
        (fun (info, ty, props) =>
          isIdentityGenericInfoN (nIn + ks.size) ks info ty && rankMatchesMaps ty props)
      return ks.map (operands[·]!))
    pure
    (fun values => values)

/-- Replace the result of an identity `linalg.generic` yielding its input by its input. -/
@[expose]
def eraseIdentityGeneric : Pattern OpCode := eraseIdentityGenericN 1 #[0]

/-- Replace the result of an identity `linalg.generic` yielding its init by its init. -/
@[expose]
def eraseIdentityGenericInit : Pattern OpCode := eraseIdentityGenericN 1 #[1]

example : eraseIdentityGeneric.StructurallyWellFormed := by native_decide

example : eraseIdentityGenericInit.StructurallyWellFormed := by native_decide

example : eraseIdentityGeneric.matcher.ConstrainsRoot := by cbv

/-! ## Validity -/

/--
  An identity `linalg.generic` returns its operands `ks`: replacing its results by them is
  valid. Its semantics are equivalent to its pure model (`CTree.opSemantics_generic_equiv`),
  which returns its operands `ks` (`Linalg.interpretGeneric_projection_any`).
-/
theorem sim_identityGenericN {nIn : Nat} {ks : Array Nat}
    {props : propertiesOf (.linalg .generic : OpCode)} {info : OpStaticInfo} {ty : TypeAttr}
    {operands : Array RuntimeValue} (memory : MemoryState)
    (hne : 0 < operands.size) (hsize : nIn + ks.size = operands.size)
    (hks : ks.all (· < operands.size) = true)
    (hprops : isIdentityGenericPropsN nIn ks.size props = true)
    (hinfo : isIdentityGenericInfoN operands.size ks info ty = true)
    (hrank : rankMatchesMaps ty props = true)
    (hconf : ∀ v ∈ operands, v.Conforms ty) :
    _root_.CTree.Sim CTree.Refines
      (_root_.CTree.CTree.ret (ks.map (operands[·]!), memory, none) : FunctionTree _)
      (CTree.opSemantics (.linalg .generic) props info (Array.replicate ks.size ty) operands
        memory) := by
  obtain ⟨m, hmaps, hperm, hin, hloops⟩ := isIdentityGenericPropsN_spec hprops
  simp only [isIdentityGenericInfoN, Bool.and_eq_true, beq_iff_eq] at hinfo
  obtain ⟨hproj, htypes⟩ := hinfo
  unfold rankMatchesMaps at hrank
  split at hrank
  · rename_i t hty
    have hrank' : t.shape.size = m.numDims := by
      have h0 : 0 < (Array.replicate (nIn + ks.size) m).size := by simp; omega
      have hm0 : props.indexingMaps[0]! = m := by
        rw [hmaps, getElem!_pos (Array.replicate (nIn + ks.size) m) 0 h0]
        simp
      simpa [hm0] using hrank
    have hmodel := Linalg.interpretGeneric_projection_any hty (by rw [hmaps, hsize]) hperm
      hloops hrank' hne (by rw [hin, hsize])
      (fun j hj => by simpa using Array.all_eq_true.mp hks j hj) hconf
    rw [← htypes] at hmodel
    exact CTree.sim_ret_of_model_eq (CTree.opSemantics_generic_equiv hproj _ _ _).2
      fun b hb => by simpa [hmodel, Interp.map] using hb.symm
  · cases hrank

/--
  Unfold an instance of `eraseIdentityGenericN` of a concrete arity, discharge its structural
  obligations, and expose its semantic obligation, as `simpPuddleValid` does. `matchValues`
  and the replacement `ks.map (operands[·]!)` are unfolded first, which `simpPuddleValid`
  cannot do.
-/
macro "unfoldEraseIdentityGenericN" : tactic =>
  `(tactic| (
    simp only [eraseIdentityGenericN, List.size_toArray, List.length_cons, List.length_nil,
      Nat.reduceAdd, matchValues, Array.replicate_succ, Array.replicate_zero, List.push_toArray,
      List.nil_append]
    unfoldPuddleBuilder
    simp only [List.push_toArray, List.nil_append, List.cons_append, List.map_toArray,
      List.map_cons, List.map_nil, getElem!_def, List.getElem?_toArray, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    simpPuddleValid))

/--
  Prove `CTree.Pattern.Valid` for an instance of `eraseIdentityGenericN` whose matched operands
  are named `vs`, with `sim_identityGenericN`.
-/
macro "eraseIdentityGenericN_valid" "[" vs:ident,* "]" : tactic => do
  -- Every matched operand is followed by its conformance hypothesis.
  let mut args : Array (Lean.TSyntax `term) := #[]
  for v in vs.getElems do
    args := (args.push ⟨v.raw⟩).push (← `(_))
  `(tactic| (
    unfoldEraseIdentityGenericN
    intro _ $args* props info hprops _ hinfo hrank memory
    refine CTree.sim_root_of_isSome (by simp_all [isIdentityGenericInfoN]) ?_
    simpa [Array.replicate_succ] using sim_identityGenericN (operands := #[$vs,*]) memory
      (by simp) (by simp) (by simp) hprops hinfo hrank (by simp_all)))

/-- One input and one init, the body yields the input. -/
theorem eraseIdentityGeneric_valid : CTree.Pattern.Valid eraseIdentityGeneric := by
  unfold eraseIdentityGeneric
  eraseIdentityGenericN_valid [input, init]

/-- One input and one init, the body yields the init. -/
theorem eraseIdentityGenericInit_valid : CTree.Pattern.Valid eraseIdentityGenericInit := by
  unfold eraseIdentityGenericInit
  eraseIdentityGenericN_valid [input, init]

/-- Two inputs, the body yields the first one. -/
theorem eraseIdentityGenericN_2_0_valid :
    CTree.Pattern.Valid (eraseIdentityGenericN 2 #[0]) := by
  eraseIdentityGenericN_valid [v0, v1, v2]

/-- Two inputs, the body yields the second one. -/
theorem eraseIdentityGenericN_2_1_valid :
    CTree.Pattern.Valid (eraseIdentityGenericN 2 #[1]) := by
  eraseIdentityGenericN_valid [v0, v1, v2]

/-- One input and two inits, the body yields the inits swapped. -/
theorem eraseIdentityGenericN_1_21_valid :
    CTree.Pattern.Valid (eraseIdentityGenericN 1 #[2, 1]) := by
  eraseIdentityGenericN_valid [v0, v1, v2]

/-- One input and two inits, the body yields the input twice. -/
theorem eraseIdentityGenericN_1_00_valid :
    CTree.Pattern.Valid (eraseIdentityGenericN 1 #[0, 0]) := by
  eraseIdentityGenericN_valid [v0, v1, v2]

/-- One input and two inits, the body yields the inits. -/
theorem eraseIdentityGenericN_1_12_valid :
    CTree.Pattern.Valid (eraseIdentityGenericN 1 #[1, 2]) := by
  eraseIdentityGenericN_valid [v0, v1, v2]

/-! ## The pass -/

/--
  The folds of `linalg.pack` and `linalg.unpack` (`Veir/Passes/LinalgPackPuddle.lean`): the
  round trips, see `foldUnpackOfPack_valid`, `foldUnpackOfPaddedPack_valid` and
  `foldPackOfUnpack_valid`, and the destination of an unpack, see
  `bypassUnpackDestUnpack_valid` and `bypassUnpackDestPack_valid`.
  Their roots have no regions, and are erased.
-/
private def foldPackUnpackCompiled : Array (CompiledPattern OpCode) :=
  #[foldUnpackOfPack, foldUnpackOfPaddedPack, foldPackOfUnpack, bypassUnpackDestUnpack,
    bypassUnpackDestPack].map (·.compile)

/--
  The verified instances of `eraseIdentityGenericN`, see `eraseIdentityGeneric_valid`,
  `eraseIdentityGenericInit_valid` and `eraseIdentityGenericN_*_valid`.
-/
private def eraseIdentityGenericNCompiled : Array (CompiledPattern OpCode) :=
  #[eraseIdentityGeneric, eraseIdentityGenericInit, eraseIdentityGenericN 2 #[0],
    eraseIdentityGenericN 2 #[1], eraseIdentityGenericN 1 #[2, 1], eraseIdentityGenericN 1 #[0, 0],
    eraseIdentityGenericN 1 #[1, 2]].map (·.compileKeepOp)

/-- The verified instances of `removeDeadInput21`, see `removeDeadInput21_valid`. -/
private def removeDeadInputCompiled : Array (CompiledPattern OpCode) :=
  #[removeDeadInput21 0, removeDeadInput21 1].map (·.compileKeepOp)

def LinalgPuddlePass.impl (_ : PassOptions) (ctx : WfIRContext OpCode)
    (op : OperationPtr) (_ : op.InBounds ctx.raw) :
    ExceptT String IO (WfIRContext OpCode) := do
  let pattern := RewritePattern.GreedyRewritePattern (eraseIdentityGenericNCompiled.map (·.run) ++
    removeDeadInputCompiled.map (·.run) ++ foldPackUnpackCompiled.map (·.run))
  let some ctx := RewritePattern.applyInContext pattern ctx op
    | throw "Error while applying linalg Puddle patterns"
  return ctx

/-- Verified `linalg` rewrites written in Puddle. -/
public def LinalgPuddlePass : Pass OpCode :=
  { name := "linalg-puddle"
    description := "Apply linalg rewrites written in Puddle: replace the result of an \
      identity linalg.generic by the operands its body yields, remove a dead input of a \
      linalg.generic whose body yields block arguments, fold linalg.unpack of \
      linalg.pack and linalg.pack of linalg.unpack, and bypass the destination of a \
      linalg.unpack."
    run := LinalgPuddlePass.impl }

end

end Veir

module

public import Veir.PatternRewriter.Puddle.CTreeValidity
public import Veir.Dialects.Linalg.InterpreterCTreeLemmas
import all Veir.Interpreter.CTree
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Interpreter.OpRegions

/-!
# Lemmas about the CTree semantics of Puddle operations

`opSemantics` interprets `linalg` operations with their static information. This file computes it
for `linalg.generic` (equivalent to the pure model `Linalg.interpretGeneric`), `linalg.pack` and
`linalg.unpack` (their models, lifted), and gives the simulation lemmas with which the obligations
of `Pattern.Valid` reduce to facts about the pure models.

The simulation lemmas compose simulations through `CTree.Sim.trans_rel`. In particular, a source
whose pure model fails is `fail` or `ub`, which admits any target, so no proof needs that a model
succeeds.
-/

open CTree

namespace Veir.Puddle.CTree

public section

/-! ## Simulations -/

section Sim

variable {EIn CIn C'In DIn : Type} {E : EIn → Type} {C : CIn → Type} {C' : C'In → Type}
  {D : DIn → Type} [HasUB EIn]

/-- A simulation holds for every weaker relation on the returned values. -/
theorem sim_mono {α β : Type} {RR RR' : α → β → Prop} {t : CTree E C α} {u : CTree E C' β}
    (h : Sim RR t u) (hle : ∀ x y, RR x y → RR' x y) : Sim RR' t u := by
  have := Sim.bind (RR := RR) (RR' := RR') t u (fun x => pure x) (fun y => pure y) h
    (fun x y hxy => (Sim.pure RR' x y).mpr (hle x y hxy))
  change Sim RR' (t >>= pure) (u >>= pure) at this
  simpa only [_root_.bind_pure] using this

/-- Simulations compose, for any relation implied by the composed relations. -/
theorem sim_trans {α β γ : Type} {RS : α → β → Prop} {RT : β → γ → Prop} {RR : α → γ → Prop}
    {t : CTree E C α} {u : CTree E C' β} {v : CTree E D γ}
    (h₁ : Sim RS t u) (h₂ : Sim RT u v) (hc : ∀ x y z, RS x y → RT y z → RR x z) :
    Sim RR t v :=
  sim_mono (Sim.trans_rel h₁ h₂) fun _ _ ⟨_, h₁, h₂⟩ => hc _ _ _ h₁ h₂

end Sim

/--
A target `t` simulates a source `u` if they are equivalent to the lifted pure models `x` and
`y`, and `x` returns a result related to `b` whenever `y` returns `b`. If `y` fails, `u` is `fail`
or `ub` and admits any target.
-/
theorem sim_of_models {α β : Type} {RR : α → β → Prop} {t : FunctionTree α} {u : FunctionTree β}
    {x : Interp α} {y : Interp β}
    (ht : Sim Eq t (monadLift x : FunctionTree α)) (hu : Sim Eq (monadLift y : FunctionTree β) u)
    (hm : ∀ b, y = .ok b → ∃ a, x = .ok a ∧ RR a b) : Sim RR t u := by
  cases hy : y with
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := hm b hy
    have ht : Sim Eq t (pure a : FunctionTree α) := by
      simpa [monadLift, MonadLift.monadLift] using ht
    have hu : Sim Eq (pure b : FunctionTree β) u := by
      simpa [hy, monadLift, MonadLift.monadLift] using hu
    exact sim_trans (sim_trans ht ((Sim.pure RR a b).mpr hab) fun _ _ _ h h' => h ▸ h') hu
      fun _ _ _ h h' => h' ▸ h
  | ub o =>
    have hu : Sim Eq (ub : FunctionTree β) u := by
      simpa [hy, monadLift, MonadLift.monadLift] using hu
    exact sim_trans (sim_ub RR t) hu fun _ _ _ h h' => h' ▸ h
  | fail o =>
    have hu : Sim Eq (fail : FunctionTree β) u := by
      simpa [hy, monadLift, MonadLift.monadLift] using hu
    exact sim_trans (sim_fail RR t) hu fun _ _ _ h h' => h' ▸ h

/-- A target that returns `a` simulates a source equivalent to a lifted pure model `y`, if `a` is
related to every result of `y`. -/
theorem sim_ret_of_model {α β : Type} {RR : α → β → Prop} {a : α} {u : FunctionTree β}
    {y : Interp β} (hu : Sim Eq (monadLift y : FunctionTree β) u)
    (hm : ∀ b, y = .ok b → RR a b) : Sim RR (CTree.ret a : FunctionTree α) u := by
  rw [CTree.ret_pure]
  exact sim_of_models (x := .ok a) (Sim.refl Eq (fun _ => rfl) _) hu
    fun b hb => ⟨a, rfl, hm b hb⟩

/-- A mapped pure computation succeeds iff the computation does. -/
theorem _root_.Veir.Interp.map_eq_ok {α β : Type} {f : α → β} {x : Interp α} {b : β} :
    x.map f = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Interp.map]

/-- A lifted pure computation followed by a return is the lifted map. -/
theorem monadLift_bind_pure {α β : Type} (x : Interp α) (f : α → β) :
    (monadLift x >>= fun a => pure (f a) : FunctionTree β) = monadLift (x.map f) := by
  cases x <;> simp [monadLift, MonadLift.monadLift, Interp.map]

/-- The refinement of results in `Pattern.PreservesSemantics`: `target` refines `source`. -/
abbrev Refines (target source : Array RuntimeValue × MemoryState × Option ControlFlowAction) :
    Prop :=
  OperationResult.isRefinedBy source target

/-- A target that returns `a` simulates a source equivalent to a lifted pure model `y`, if `y`
can only return `a`. -/
theorem sim_ret_of_model_eq {a : Array RuntimeValue × MemoryState × Option ControlFlowAction}
    {u : FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction)}
    {y : Interp (Array RuntimeValue × MemoryState × Option ControlFlowAction)}
    (hu : Sim Eq (monadLift y : FunctionTree _) u) (hm : ∀ b, y = .ok b → b = a) :
    Sim Refines (CTree.ret a : FunctionTree _) u :=
  sim_ret_of_model hu fun b hb => hm b hb ▸ OperationResult.isRefinedBy_refl _

/-- Keeping the first result of an operation equivalent to a lifted pure model `x` is the
lifted model of the first result. -/
theorem sim_bind_ret_first
    {t : FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction)}
    {x : Interp (Array RuntimeValue)} {memory : MemoryState}
    (h : Sim Eq t (monadLift (x.map (·, memory, none)) : FunctionTree _)) :
    Sim Eq (CTree.bind t fun r => (CTree.ret (#[r.1[0]!], r.2.1, none) : FunctionTree _))
      (monadLift (x.map fun rs => (#[rs[0]!], memory, (none : Option ControlFlowAction))) :
        FunctionTree _) := by
  have := Sim.bind' h fun r => Sim.refl Eq (fun _ => rfl)
    (CTree.ret (#[r.1[0]!], r.2.1, (none : Option ControlFlowAction)) : FunctionTree _)
  simp only [CTree.ret_pure] at this ⊢
  rw [monadLift_bind_pure] at this
  have hx : (x.map (·, memory, (none : Option ControlFlowAction))).map
      (fun r => (#[r.1[0]!], r.2.1, (none : Option ControlFlowAction))) =
      x.map fun rs => (#[rs[0]!], memory, none) := by
    cases x <;> rfl
  rw [hx] at this
  exact this

/--
The root of a pattern with a summarized body has semantics: the obligation of a root
`linalg.generic` whose body is summarized reduces to a simulation of its `opSemantics`.
-/
theorem sim_root_of_isSome {info : OpStaticInfo} {P : FunctionTree
      (Array RuntimeValue × MemoryState × Option ControlFlowAction) → Prop}
    {source : FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction)}
    (hsome : info.bodyProjection? ≠ none) (h : P source) :
    match (if info.bodyProjection?.isSome = true then some source else none) with
    | some source => P source
    | none => False := by
  simpa [Option.isSome_iff_ne_none.mpr hsome] using h

/-! ## Operation semantics -/

/-- A `linalg.generic` is interpreted with the region calls handled by the summary of its body. -/
theorem opSemantics_generic (props : propertiesOf (.linalg .generic : OpCode)) (info : OpStaticInfo)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (memory : MemoryState) :
    opSemantics (.linalg .generic) props info resultTypes operands memory =
      OpRegionTree.handle info.regionHandler
        (Linalg.interpretGenericCTree props resultTypes info.operandTypes operands memory) := by
  simp only [opSemantics, Veir.CTree.interpretRegionOp']

/--
A `linalg.generic` whose body yields its block arguments `ks` is equivalent to its pure model
`Linalg.interpretGeneric ks`.
-/
theorem opSemantics_generic_equiv {props : propertiesOf (.linalg .generic : OpCode)}
    {info : OpStaticInfo} {ks : Array Nat} (hks : info.bodyProjection? = some ks)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (memory : MemoryState) :
    Veir.CTree.Equiv (opSemantics (.linalg .generic) props info resultTypes operands memory)
      (monadLift ((Linalg.interpretGeneric props resultTypes info.operandTypes ks operands).map
        (·, memory, none))) := by
  rw [opSemantics_generic, OpStaticInfo.regionHandler, hks]
  exact Linalg.interpretGenericCTree_handle_projection

/-- A `linalg.pack` is its model on the operand types of its static information, lifted. -/
theorem opSemantics_pack (props : propertiesOf (.linalg .pack : OpCode)) (info : OpStaticInfo)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (memory : MemoryState) :
    opSemantics (.linalg .pack) props info resultTypes operands memory =
      monadLift ((Linalg.interpretPack props resultTypes info.operandTypes operands).map
        (·, memory, none)) := by
  simp only [opSemantics, Veir.CTree.interpretRegionOp']
  rw [(CTreeMorphism.handle_functionTree _).bind, (CTreeMorphism.handle_functionTree _).lift]
  simp only [(CTreeMorphism.handle_functionTree _).pure]
  exact monadLift_bind_pure _ _

/-- A `linalg.unpack` is its model, lifted. -/
theorem opSemantics_unpack (props : propertiesOf (.linalg .unpack : OpCode)) (info : OpStaticInfo)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (memory : MemoryState) :
    opSemantics (.linalg .unpack) props info resultTypes operands memory =
      monadLift ((Linalg.interpretUnpack props resultTypes operands).map (·, memory, none)) := by
  simp only [opSemantics, Veir.CTree.interpretRegionOp']
  rw [(CTreeMorphism.handle_functionTree _).bind, (CTreeMorphism.handle_functionTree _).lift]
  simp only [(CTreeMorphism.handle_functionTree _).pure]
  exact monadLift_bind_pure _ _

/-- The outcomes of an operation that is a lifted pure model `m` are the results of `m`. -/
theorem canInterpretTo_of_eq_monadLift {opCode : OpCode} {props : propertiesOf opCode}
    {info : OpStaticInfo} {resultTypes : Array TypeAttr} {operands results : Array RuntimeValue}
    {m : Interp (Array RuntimeValue)}
    (h : ∀ memory, opSemantics opCode props info resultTypes operands memory =
      monadLift (m.map (·, memory, none))) :
    CanInterpretTo opCode props info resultTypes operands (.ok results) ↔ m = .ok results := by
  simp only [CanInterpretTo, h, Interp.map, PureOrErr.CanInterpretTo.monadLift_interp_ok_iff]
  constructor
  · rintro ⟨memory, memory', h⟩
    cases m <;> simp_all
  · rintro rfl
    exact ⟨.empty, .empty, rfl⟩

/-- The outcomes of a matched `linalg.pack` are the results of its model. -/
theorem canInterpretTo_pack {props : propertiesOf (.linalg .pack : OpCode)} {info : OpStaticInfo}
    {resultTypes : Array TypeAttr} {operands results : Array RuntimeValue} :
    CanInterpretTo (.linalg .pack) props info resultTypes operands (.ok results) ↔
      Linalg.interpretPack props resultTypes info.operandTypes operands = .ok results :=
  canInterpretTo_of_eq_monadLift (opSemantics_pack _ _ _ _)

/-- The outcomes of a matched `linalg.unpack` are the results of its model. -/
theorem canInterpretTo_unpack {props : propertiesOf (.linalg .unpack : OpCode)}
    {info : OpStaticInfo} {resultTypes : Array TypeAttr} {operands results : Array RuntimeValue} :
    CanInterpretTo (.linalg .unpack) props info resultTypes operands (.ok results) ↔
      Linalg.interpretUnpack props resultTypes operands = .ok results :=
  canInterpretTo_of_eq_monadLift (opSemantics_unpack _ _ _ _)

end

end Veir.Puddle.CTree

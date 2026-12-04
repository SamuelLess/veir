module

public import Veir.Interpreter.BodyProgram

public section

/-!
  # Renaming the block arguments of a body program

  A rewrite that removes or reorders the operands of an operation such as `linalg.generic`
  changes the block arguments of its body. `BodyProgram.renameArgs f p` is the program `p` with
  every block argument `i` replaced by the block argument `f i`.

  `BodyProgram.eval_renameArgs`: the renamed program computes on `args'` what `p` computes on
  `args`, if `args'[f i]? = args[i]?` for every block argument `i` that `p` uses.
  `BodyProgram.eval_dropArg` is the instance that removes a block argument that `p` does not use
  (`BodyProgram.usesArg`), as needed to remove a dead operand.
-/

namespace Veir

theorem _root_.Array.getElem?_eraseIdxIfInBounds (j : Nat) (xs : Array α) (k : Nat) :
    (xs.eraseIdxIfInBounds j)[k]? = if k < j then xs[k]? else xs[k + 1]? := by
  rw [← Array.getElem?_toList, Array.toList_eraseIdxIfInBounds, List.getElem?_eraseIdx]
  simp

theorem _root_.Array.getElem!_eraseIdxIfInBounds [Inhabited α] (j : Nat) (xs : Array α)
    (k : Nat) :
    (xs.eraseIdxIfInBounds j)[k]! = if k < j then xs[k]! else xs[k + 1]! := by
  simp only [getElem!_def, Array.getElem?_eraseIdxIfInBounds]
  by_cases h : k < j <;> simp [h]

theorem _root_.Array.size_eraseIdxIfInBounds {j : Nat} {xs : Array α} (h : j < xs.size) :
    (xs.eraseIdxIfInBounds j).size = xs.size - 1 := by
  simp [Array.eraseIdxIfInBounds_eq, h]

theorem _root_.Array.eraseIdxIfInBounds_map (f : α → β) (j : Nat) (xs : Array α) :
    (xs.map f).eraseIdxIfInBounds j = (xs.eraseIdxIfInBounds j).map f := by
  apply Array.ext_getElem?
  intro k
  simp only [Array.getElem?_eraseIdxIfInBounds, Array.getElem?_map]
  split <;> rfl

namespace BodyRef

/-- Replace the block argument `i` by the block argument `f i`. -/
@[expose]
def renameArg (f : Nat → Nat) : BodyRef → BodyRef
  | .arg i => .arg (f i)
  | .res op i => .res op i

/-- The reference is the block argument `j`. -/
@[expose]
def usesArg (j : Nat) : BodyRef → Bool
  | .arg i => i == j
  | .res _ _ => false

theorem eval_renameArg {f : Nat → Nat} {args args' : Array RuntimeValue}
    {results : Array (Array RuntimeValue)} {ref : BodyRef}
    (h : ∀ i, ref.usesArg i = true → args'[f i]? = args[i]?) :
    (ref.renameArg f).eval args' results = ref.eval args results := by
  cases ref with
  | arg i => simp only [renameArg, eval, h i (by simp [usesArg])]
  | res op i => rfl

theorem mapM_eval_renameArg {f : Nat → Nat} {args args' : Array RuntimeValue}
    {results : Array (Array RuntimeValue)} (refs : List BodyRef)
    (h : ∀ ref ∈ refs, ∀ i, ref.usesArg i = true → args'[f i]? = args[i]?) :
    (refs.map (renameArg f)).mapM (eval args' results) = refs.mapM (eval args results) := by
  induction refs with
  | nil => rfl
  | cons ref refs ih =>
    simp only [List.map_cons, List.mapM_cons, eval_renameArg (h ref (by simp)),
      ih (fun r hr => h r (by simp [hr]))]

end BodyRef

/-- Replace every block argument `i` used by the operation by the block argument `f i`. -/
@[expose]
def BodyOp.renameArgs (f : Nat → Nat) (op : BodyOp) : BodyOp :=
  { op with operands := op.operands.map (BodyRef.renameArg f) }

/-- The operation has the block argument `j` as an operand. -/
@[expose]
def BodyOp.usesArg (j : Nat) (op : BodyOp) : Bool :=
  op.operands.any (BodyRef.usesArg j)

theorem BodyOp.eval_renameArgs {f : Nat → Nat} {args args' : Array RuntimeValue}
    {results : Array (Array RuntimeValue)} {op : BodyOp}
    (h : ∀ i, op.usesArg i = true → args'[f i]? = args[i]?) :
    (op.renameArgs f).eval args' results = op.eval args results := by
  have := BodyRef.mapM_eval_renameArg (f := f) (args := args) (args' := args')
    (results := results) op.operands.toList (fun ref href i hi => h i (by
      simp only [BodyOp.usesArg, Array.any_eq_true']
      exact ⟨ref, by simpa using href, hi⟩))
  simp only [BodyOp.eval, BodyOp.renameArgs, Array.toList_map, this]

namespace BodyProgram

/-- Replace every block argument `i` used by the program by the block argument `f i`. -/
@[expose]
def renameArgs (f : Nat → Nat) (p : BodyProgram) : BodyProgram where
  ops := p.ops.map (BodyOp.renameArgs f)
  yields := p.yields.map (BodyRef.renameArg f)

/-- An operation of the program has the block argument `j` as an operand, or it is yielded. -/
@[expose]
def usesArg (j : Nat) (p : BodyProgram) : Bool :=
  p.ops.any (BodyOp.usesArg j) || p.yields.any (BodyRef.usesArg j)

theorem evalOps_renameArgs {f : Nat → Nat} {args args' : Array RuntimeValue} (ops : List BodyOp)
    (results : Array (Array RuntimeValue))
    (h : ∀ op ∈ ops, ∀ i, op.usesArg i = true → args'[f i]? = args[i]?) :
    evalOps (ops.map (BodyOp.renameArgs f)) args' results = evalOps ops args results := by
  induction ops generalizing results with
  | nil => rfl
  | cons op ops ih =>
    simp only [evalOps, List.map_cons, List.foldlM_cons,
      BodyOp.eval_renameArgs (results := results) (h op (by simp))]
    refine bind_congr fun results' => ?_
    exact ih results' (fun o ho => h o (by simp [ho]))

/--
  The renamed program computes on `args'` what the program computes on `args`, if the block
  argument `f i` of `args'` is the block argument `i` of `args`, for every `i` that it uses.
-/
theorem eval_renameArgs {f : Nat → Nat} {args args' : Array RuntimeValue} {p : BodyProgram}
    (h : ∀ i, p.usesArg i = true → args'[f i]? = args[i]?) :
    (p.renameArgs f).eval args' = p.eval args := by
  have hops := evalOps_renameArgs (f := f) (args := args) (args' := args') p.ops.toList #[]
    (fun op hop i hi => h i (by
      simp only [usesArg, Bool.or_eq_true, Array.any_eq_true']
      exact .inl ⟨op, by simpa using hop, hi⟩))
  simp only [eval, renameArgs, Array.toList_map, hops]
  refine bind_congr fun results => ?_
  rw [BodyRef.mapM_eval_renameArg p.yields.toList (fun ref href i hi => h i (by
    simp only [usesArg, Bool.or_eq_true, Array.any_eq_true']
    exact .inr ⟨ref, by simpa using href, hi⟩))]

/--
  The program without the block argument `j`: every block argument after `j` moves down by
  one. It is only meaningful if the program does not use the block argument `j`.
-/
@[expose]
def dropArg (j : Nat) (p : BodyProgram) : BodyProgram :=
  p.renameArgs fun i => if j < i then i - 1 else i

/--
  A program that does not use its block argument `j` computes the same values without it.
-/
theorem eval_dropArg {j : Nat} {p : BodyProgram} (h : p.usesArg j = false)
    (args : Array RuntimeValue) : (p.dropArg j).eval (args.eraseIdxIfInBounds j) = p.eval args := by
  refine eval_renameArgs fun i hi => ?_
  have hij : i ≠ j := fun heq => by simp [heq, h] at hi
  rw [Array.getElem?_eraseIdxIfInBounds]
  split
  · split
    · omega
    · have : i - 1 + 1 = i := by omega
      rw [this]
  · split
    · rfl
    · omega

end BodyProgram

end Veir

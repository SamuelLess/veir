module

public import Veir.PatternRewriter.Puddle.Builders
public import Veir.Interpreter.Refinement.Lemmas
public import Veir.PatternRewriter.Puddle.Validity
public import Veir.Interpreter.CTreeInterpreter
public import Veir.PatternRewriter.Puddle.Simp
import Veir.Data.Casting

/-!
# Puddle Patterns Validity

This file defines the obligations for a Puddle pattern to be considered valid (`Pattern.Valid`),
both structurally and semantically, using CTree-based semantics. If `Pattern.Valid` holds, then
compiling the Puddle pattern with `Pattern.compile` should produce a rewrite pattern that satisfies
`LocalRewritePattern.Valid`.

## Operations that run their regions

Puddle does not match into regions. An operation such as `linalg.generic`, which runs its region,
is interpreted with its static information (`OpStaticInfo`, see `opSemantics`): its region calls are
handled with the summary of its body (`OpStaticInfo.regionHandler`), and `linalg.pack` gets its
operand types from it. Every matched operation is interpreted with static information that is
universally quantified in the semantics (`MatchDecl.Models`); when a pattern runs, it is the actual
information (`OperationPtr.staticInfo!`), which `MatchProg.staticInfo` exposes to guards.

* Only bodies that yield their block arguments (`OpStaticInfo.bodyProjection?`) are summarized.
  A root that runs its region without such a summary has no semantics (`rootSemantics` is `none`,
  so the obligation is `False`), and creating such an operation is `fail` (a target that fails
  refines no source), so Puddle never claims anything about an unknown body.
* A non-root matched operation must not run its regions (`Pattern.Supported`). Its outcomes are
  hypotheses of the semantics, and justifying them for a real run needs the interpreter to have
  no more behaviors than the summary, which is not proved. Non-root `linalg.generic`s whose body
  is a projection are deferred to elementwise fusion.
* **Lifting gap.** The upstream lifting axioms (`Pattern.Valid.compile_preservesVerified`) cover
  roots without regions, compiled with `Pattern.compile`, which erases the root. A root with
  regions is compiled with `Pattern.compileKeepOp` instead, and no lifting statement covers that
  yet. For a matched root, the real interpreter has all behaviors of Puddle's semantics
  (`Puddle.CTree.opSemantics_sim_interpretOp`), which is the direction that lifting needs. For a
  created operation with a region, lifting needs the converse direction, which is open (the block
  arguments of every iteration must be settable, see `Linalg.interpretOp_generic_equiv`).
-/

namespace Veir.Puddle.CTree

public section

variable {OpInfo : Type} [HasOpInfo OpInfo]

/-!
## Supported Operations

This section defines the predicate `Pattern.Supported` that specify what kind of operations are
allowed in a Puddle pattern.
-/

/-- No operation should be a terminator, and a non-root match does not run regions; any operation
may have memory effects. -/
@[expose]
def Pattern.Supported (rule : Pattern OpCode) : Prop :=
  (∀ decl ∈ rule.matcher.decls,
    match decl with
    | .operation opCode _ _ _ _ handle _ _ =>
      HasOpInfo.isTerminator opCode = false ∧
        (handle ≠ rule.matcher.rootHandle → opCode.runsRegions = false)
    | _ => True) ∧
  (∀ decl ∈ rule.creation.decls,
    match decl with
    | .operation opCode .. => HasOpInfo.isTerminator opCode = false
    | .operationWithInfo opCode .. => HasOpInfo.isTerminator opCode = false
    | _ => True)

/-!
## Operation Semantics
-/

/--
The CTree semantics of an operation with the static information `info`.

`linalg` operations are interpreted with `CTree.interpretRegionOp'`, which takes the operand types
of `info` (`linalg.pack` needs the shape of its source), with the region calls handled by
`info.regionHandler`. The real interpreter handles them by running the regions instead. Every other
operation is interpreted with `CTree.interpretOp'`.
-/
@[expose]
def opSemantics (opCode : OpCode) (property : propertiesOf opCode) (info : OpStaticInfo)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (memory : MemoryState) :
    FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  match opCode, property with
  | .linalg op, property =>
    OpRegionTree.handle info.regionHandler
      (Veir.CTree.interpretRegionOp' (.linalg op) property resultTypes info.operandTypes operands
        #[] memory)
  | opCode, property => Veir.CTree.interpretOp' opCode property resultTypes operands #[] memory

/-- An operation outside of the `linalg` dialect is interpreted with `CTree.interpretOp'`. -/
@[puddle]
theorem opSemantics_of_ne_linalg {opCode : OpCode} (h : ∀ op, opCode ≠ .linalg op)
    (property : propertiesOf opCode) (info : OpStaticInfo) (resultTypes : Array TypeAttr)
    (operands : Array RuntimeValue) (memory : MemoryState) :
    opSemantics opCode property info resultTypes operands memory =
      Veir.CTree.interpretOp' opCode property resultTypes operands #[] memory := by
  unfold opSemantics
  split
  · exact absurd rfl (h _)
  · rfl

/-!
## Matcher Semantics

The matcher constraints are written in continuation-passing style so that each generated value
remains in scope both in the updated assignment and in the final proposition.
-/

/--
The predicate of possible outcomes of an operation matched below the root: it produced `results`
when it ran in some memory, which it may have changed. This definition only makes sense for operations that have
`PureOrErr` semantics.
-/
@[expose]
def CanInterpretTo (opCode : OpCode) (property : propertiesOf opCode) (info : OpStaticInfo)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue)
    (results : Interp (Array RuntimeValue)) : Prop :=
  ∃ memory memory',
    PureOrErr.CanInterpretTo
      (opSemantics opCode property info resultTypes operands memory)
      (results.map (·, memory', none))

/--
Collect the constraints of a matching declaration on the given assignment,
and call the continuation with the updated assignment.
-/
@[expose]
def MatchDecl.Models (root : Handle OpCode .op) (decl : MatchDecl OpCode)
    (assignment : SemanticAssignment)
    (k : SemanticAssignment → Prop) : Prop :=
  match decl with
  | .type matcher handle =>
    ∀ type, matcher type → k (assignment.bindType handle type)
  | .value typeHandle handle =>
    match assignment.getType typeHandle with
    | some ty => ∀ value, value.Conforms ty → k (assignment.bindValue handle value ty)
    | none => False
  | .operation opCode operandHandles resultTypeHandles propertyMatcher propertyHandle opHandle
      resultHandles _ =>
    match assignment.getValues operandHandles.toList,
      assignment.getValueTypes operandHandles.toList,
      assignment.getTypes resultTypeHandles.toList with
    | some operands, some operandTypes, some resultTypes =>
      /- Every matched operation is interpreted with some static information. -/
      ∀ property info, propertyMatcher property = true →
        IsFromVerifiedOp opCode operandTypes.toArray resultTypes.toArray property →
        /- The root operation semantics is handled outside of the matching process, as we want to
        chose the root's outcome given the creation behavior. -/
        if opHandle = root then
          k ((assignment.bindProperty propertyHandle property).bindOp opHandle info)
        else
          assignment.ForallValues resultHandles.toList resultTypes fun results assignment =>
            CanInterpretTo opCode property info resultTypes.toArray operands.toArray
              (.ok results.toArray) →
            k ((assignment.bindProperty propertyHandle property).bindOp opHandle info)
    | _, _, _ => False
  | @MatchDecl.inspectOperation _ _ _ outputBundle _ _ outputs =>
    /- Ignore contextual rejection and require validity for every derived metadata value. -/
    ∀ values, k (MetadataTuple.bindSemantic (self := outputBundle) assignment outputs values)
  | .staticInfo opHandle infoHandle =>
    /- The static information with which the operation is interpreted. -/
    match assignment.getOp opHandle with
    | some info => k (assignment.bindStaticInfo infoHandle info)
    | none => False
  | MatchDecl.applyNative (hInputs := inputBundle) inputs predicate =>
    match MetadataTuple.resolveSemantic (self := inputBundle) assignment inputs with
    | some values => predicate values = true → k assignment
    | none => False

/-- Generates matcher semantics for the given declarations, then call the continuation. -/
@[expose]
def MatchProg.ModelsDecls (root : Handle OpCode .op) (decls : List (MatchDecl OpCode))
    (assignment : SemanticAssignment) (k : SemanticAssignment → Prop) : Prop :=
  match decls with
  | [] => k assignment
  | decl :: decls =>
      MatchDecl.Models root decl assignment fun assignment =>
        MatchProg.ModelsDecls root decls assignment k

/--
Generate matcher semantics in binding order for non-root operations, and call the continuation.
Non-root operations bind successful outcomes: if they fail or trigger UB, execution never reaches
the continuation.
-/
@[expose]
def MatchProg.Models (prog : MatchProg OpCode α)
    (k : SemanticAssignment → Prop) : Prop :=
  MatchProg.ModelsDecls prog.rootHandle prog.bindingDecls SemanticAssignment.empty k

/--
Get the CTree semantics of the root operation, given an assignment and a memory state.
Returns `none` if the assignment does not contain the required values, if the root is
not the first operation in the matcher, or if Puddle cannot interpret the root with its static
information (`OpStaticInfo.interprets`).
-/
@[expose]
def MatchProg.rootSemantics (prog : MatchProg OpCode α) (matched : SemanticAssignment)
    (memory : MemoryState) :
    Option (FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction)) := do
  let .operation opCode operandHandles resultTypeHandles _ propertyHandle opHandle _ _ :: _ :=
    prog.decls | none
  if opHandle ≠ prog.rootHandle then none else do
    let operands ← matched.getValues operandHandles.toList
    let resultTypes ← matched.getTypes resultTypeHandles.toList
    let property ← matched.getProperty propertyHandle
    let info ← matched.getOp opHandle
    if info.interprets opCode then
      return opSemantics opCode property info resultTypes.toArray operands.toArray memory
    else none

/-!
## Creation Semantics

This section defines `CreateProg.semantics`, which represents the semantics of a Puddle creation
program as a CTree. Like `MatchProg.Models`, it takes a `SemanticAssignment` and a continuation as
input, and call the continuation with an updated assignment.
-/

/--
The CTree semantics of a created operation with the static information `info`. Puddle only
creates an operation that runs its regions if its body is summarized (`OpStaticInfo.interprets`):
otherwise its semantics is `fail`, which refines no source.
-/
@[expose]
def createdSemantics (opCode : OpCode) (property : propertiesOf opCode) (info : OpStaticInfo)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (memory : MemoryState) :
    FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  if info.interprets opCode then opSemantics opCode property info resultTypes operands memory
  else fail

/-- Get the semantics of a creation declaration as a CTree, with a bind to the given continuation
called with an updated semantics assignment. -/
@[expose]
def CreateDecl.semantics (decl : CreateDecl OpCode) (assignment : SemanticAssignment)
    (memory : MemoryState) (next : SemanticAssignment → MemoryState → FunctionTree α) :
    FunctionTree α :=
  match decl with
  | .type value result => next (assignment.bindType result value) memory
  | .property _ value result => next (assignment.bindProperty result value) memory
  | .operation opCode operandHandles resultTypeHandles propertyHandle _ resultHandles =>
    match assignment.getValues operandHandles.toList,
      assignment.getTypes resultTypeHandles.toList, assignment.getProperty propertyHandle with
    | some operands, some resultTypes, some actualProperty => do
      /- An operation created without static information has no regions. -/
      let (values, memory, _) ←
        createdSemantics opCode actualProperty {} resultTypes.toArray operands.toArray memory
      let some assignment :=
        SemanticAssignment.bindValues values assignment resultHandles.toList resultTypes | fail
      next assignment memory
    | _, _, _ => fail
  | .operationWithInfo opCode operandHandles resultTypeHandles propertyHandle infoHandle _
      resultHandles =>
    /- `CreateDecl.run` checks that the created operation has the static information `info`. -/
    match assignment.getValues operandHandles.toList,
      assignment.getTypes resultTypeHandles.toList, assignment.getProperty propertyHandle,
      assignment.getStaticInfo infoHandle with
    | some operands, some resultTypes, some actualProperty, some info => do
      let (values, memory, _) ←
        createdSemantics opCode actualProperty info resultTypes.toArray operands.toArray memory
      let some assignment :=
        SemanticAssignment.bindValues values assignment resultHandles.toList resultTypes | fail
      next assignment memory
    | _, _, _, _ => fail
  | @CreateDecl.applyNative _ _ _ _ inputBundle outputBundle inputs rewrite outputs =>
    match MetadataTuple.resolveSemantic (self := inputBundle) assignment inputs >>= rewrite with
    | none => fail
    | some values =>
      next (MetadataTuple.bindSemantic (self := outputBundle) assignment outputs values) memory

/-- Create a CTree from a list of creation declarations. -/
@[expose]
def CreateProg.semanticsDecls (decls : List (CreateDecl OpCode))
    (assignment : SemanticAssignment) (memory : MemoryState)
    (next : SemanticAssignment → MemoryState → FunctionTree α) : FunctionTree α :=
  match decls with
  | [] => next assignment memory
  | decl :: decls =>
    CreateDecl.semantics decl assignment memory fun assignment memory =>
      CreateProg.semanticsDecls decls assignment memory next

/-- Resolve replacements inside the continuation, so no assignment escapes into
an intermediate return type or an opaque CTree bind. -/
@[expose]
def CreateProg.semantics (prog : CreateProg OpCode α) (replacement : Replacement OpCode)
    (assignment : SemanticAssignment) (memory : MemoryState) :
    FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  CreateProg.semanticsDecls prog.decls assignment memory fun final memory =>
    match final.getValues replacement.values.toList with
    | some values => pure (values.toArray, memory, none)
    | none => fail

/-!
## Pattern Soundness

This section defines `Pattern.PreservesSemantics`, the proposition that a Puddle pattern preserves
semantics when executed.
-/

/-- The operations created by the pattern simulate the matched root operation. -/
@[expose]
def Pattern.PreservesSemantics (rule : Pattern OpCode) : Prop :=
  MatchProg.Models rule.matcher fun matched => ∀ memory,
    match MatchProg.rootSemantics rule.matcher matched memory with
    | some source => CTree.Sim (fun target source => OperationResult.isRefinedBy source target)
        (CreateProg.semantics rule.creation rule.replacement matched memory) source
    | none => False

/-!
## Pattern Validity

`Pattern.Valid` is the predicate that a Puddle pattern is both sound structurally and
semantically. If `Pattern.Valid` holds, then compiling the Puddle pattern with `Pattern.compile`
produce a rewrite pattern that satisfies `LocalRewritePattern.Valid`.
-/

/-- The static validity conditions required by a Puddle pattern. -/
structure Pattern.Valid (rule : Pattern OpCode) : Prop where
  /-- Every operation declaration in the pattern uses a supported opcode. -/
  Supported : Pattern.Supported rule
  /-- The first executed declaration constrains the match program's root handle. -/
  ConstrainsRoot : rule.matcher.ConstrainsRoot
  /-- Structural validity of the pattern. -/
  structurallyWellFormed : rule.StructurallyWellFormed
  /-- Semantic validity of the pattern. -/
  refines : Pattern.PreservesSemantics rule
end

end Veir.Puddle.CTree

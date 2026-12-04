module

public import Veir.Interpreter.Basic
public import Veir.Interpreter.CTree
public import Veir.Interpreter.OpRegions
public import Veir.Dialects.Builtin.Interpreter
public import Veir.Dialects.LLVM.Interpreter
public import Veir.Dialects.GMIR.Interpreter
public import Veir.Dialects.RISCV.Interpreter
public import Veir.Dialects.Linalg.Pack

public section

open CTree

namespace Veir
namespace CTree

set_option linter.unusedVariables false in
/--
Interpret an opcode given its properties, result types, and runtime operands.
Regions may be called using the `runRegion` function, which triggers a `RunRegionE` effect, and
functions using `interpretCall`, which triggers a `CallE` effect.

This calls the dialect-specific interpreters, which can be either CTree-based or Interp-based.
-/
def interpretOp' (opType : OpCode) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue)
    (blockOperands : Array BlockPtr) (mem : MemoryState)
    (regions : Array RegionPtr := #[])
    : FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  match opType with
  | .llvm opType =>
    Llvm.interpretOpCTree opType properties resultTypes operands blockOperands mem
  | .gmir opType =>
    GMIR.interpretOpCTree opType properties resultTypes operands blockOperands mem
  | .riscv opType =>
    Riscv.interpretOpCTree opType properties resultTypes operands blockOperands mem
  | .builtin opType =>
    Builtin.interpretOpCTree opType properties resultTypes operands blockOperands mem
  | .func .call => interpretCall Func.callInterface properties operands mem
  | .riscv_cf .call => interpretCall Riscv_Cf.callInterface properties operands mem
  /- `linalg.yield` terminates the region of a `linalg.generic`, returning its operands. -/
  | .linalg .yield => pure (#[], mem, some (.return operands))
  /- Other dialects rely on lifting the `Interp`-based interpreter. -/
  | opType =>
    monadLift <| Veir.interpretOp' opType properties resultTypes operands blockOperands mem

/--
Interpret an opcode like `interpretOp'`, given in addition the types of its operands.
The interpreter may call the regions of the operation through `callOpRegion`, which
triggers an `OpRegionE` effect.

`linalg.generic` runs its region once per iteration point, and `linalg.pack` and
`linalg.unpack` are pure functions of their operands and types. All other opcodes are
interpreted by `interpretOp'`.
-/
def interpretRegionOp' (opType : OpCode) (properties : propertiesOf opType)
    (resultTypes operandTypes : Array TypeAttr) (operands : Array RuntimeValue)
    (blockOperands : Array BlockPtr) (mem : MemoryState) (regions : Array RegionPtr := #[])
    : OpRegionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  match opType with
  | .linalg .generic =>
    Linalg.interpretGenericCTree properties resultTypes operandTypes operands mem
  /- `linalg.pack` needs the type of its source, which gives the unpacked shape. -/
  | .linalg .pack => do
    let results ← monadLift (Linalg.interpretPack properties resultTypes operandTypes operands)
    pure (results, mem, none)
  | .linalg .unpack => do
    let results ← monadLift (Linalg.interpretUnpack properties resultTypes operands)
    pure (results, mem, none)
  | opType =>
    CTree.interp CTree.trigger
      (interpretOp' opType properties resultTypes operands blockOperands mem regions)

end CTree

/--
CTree counterpart of `OperationPtr.interpret`, with the operation's IR metadata fixed.
The operation runs through `CTree.interpretOp'`, without an IR context to run regions in:
unlike `CTree.interpretOp`, it does not interpret operations that run their own regions.
-/
def OperationPtr.interpretCTree {ctx : WfIRContext OpCode} (op : OperationPtr)
    (opIn : op.InBounds ctx.raw) (operands : Array RuntimeValue) (memory : MemoryState) :
    FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  let code := op.getOpType ctx.raw opIn
  CTree.interpretOp' code (op.getProperties ctx.raw code) (op.getResultTypes ctx.raw)
    operands (op.getSuccessors ctx.raw) memory (op.getRegions ctx.raw)

/--
Unfold `OperationPtr.interpretCTree` into the `CTree.interpretOp'` of the operation's
`!`-accessors.
-/
theorem OperationPtr.interpretCTree_def! {ctx : WfIRContext OpCode}
    {op : OperationPtr} (opIn : op.InBounds ctx.raw) (operands : Array RuntimeValue)
    (mem : MemoryState) :
    op.interpretCTree opIn operands mem =
      CTree.interpretOp' (op.getOpType! ctx.raw)
        (op.getProperties! ctx.raw (op.getOpType! ctx.raw)) (op.getResultTypes! ctx.raw)
        operands (op.getSuccessors! ctx.raw) mem (op.getRegions! ctx.raw) := by
  rw [OperationPtr.interpretCTree, OperationPtr.getOpType!_eq_getOpType opIn,
    OperationPtr.getProperties!_eq_getProperties opIn (by grind),
    OperationPtr.getResultTypes!_eq_getResultTypes opIn,
    OperationPtr.getSuccessors!_eq_getSuccessors opIn,
    OperationPtr.getRegions!_eq_getRegions opIn]

namespace CTree

/--
An interpreter of a single operation's opcode with the effects `E`, such as `interpretOp'`.
-/
abbrev OpCodeInterpreter {EIn : Type} (E : EIn → Type) :=
  (opType : OpCode) → propertiesOf opType → Array TypeAttr → Array RuntimeValue →
    Array BlockPtr → MemoryState → Array RegionPtr →
    CTree E FreezeC (Array RuntimeValue × MemoryState × Option ControlFlowAction)

/--
An interpreter of a single operation's opcode with the effects `E`, such as `interpretRegionOp'`,
which the functions below use to interpret the operations of a region. Unlike an
`OpCodeInterpreter`, it is given the result types and then the operand types of the operation,
and it may call the regions of the operation through `callOpRegion` (`OpRegionE`).
-/
abbrev RegionOpCodeInterpreter {EIn : Type} (E : EIn → Type) :=
  (opType : OpCode) → propertiesOf opType → Array TypeAttr → Array TypeAttr →
    Array RuntimeValue → Array BlockPtr → MemoryState → Array RegionPtr →
    CTree (OpRegionE ⊕ₑ E) FreezeC (Array RuntimeValue × MemoryState × Option ControlFlowAction)

/-- An interpreter that calls no regions and ignores the operand types, as one that may. -/
def OpCodeInterpreter.withRegions {EIn : Type} {E : EIn → Type}
    (interpOpCode : OpCodeInterpreter E) : RegionOpCodeInterpreter E :=
  fun opType properties resultTypes _ operands blockOperands mem regions =>
    CTree.interp CTree.trigger
      (interpOpCode opType properties resultTypes operands blockOperands mem regions)

section

variable {EIn : Type} {E : EIn → Type} [ErrorE -< E]

/--
Handle a call of the `index`-th region of `op` by running that region (`runRegion`).
-/
def opRegionHandler (op : OperationPtr) {ctx : WfIRContext OpCode}
    (inBounds : op.InBounds ctx.raw := by grind) :
    (call : OpRegionEIn) → RegionTree E ctx MemoryState (OpRegionE call)
  | ⟨index, values, memory⟩ =>
    if h : index < op.getNumRegions! ctx.raw then
      runRegion (op.getRegion! ctx.raw index) values memory
    else fail

omit [ErrorE -< E] in
/--
Attach the variables `variables` to the region calls of an operation interpreter, which only
see a `MemoryState`. This prevents the user from using the `InterpreterState` directly.
-/
def withVariables {ctx : WfIRContext OpCode} (variables : VariableState ctx) :
    (call : RunRegionEIn ctx MemoryState ⊕ EIn) →
      RegionTree E ctx (InterpreterState ctx) ((RunRegionE ctx MemoryState ⊕ₑ E) call)
  | .inl ⟨region, values, memoryState, inBounds⟩ => do
    let (state, results) ← runRegion region values
      ({ variables, memory := memoryState } : InterpreterState ctx) inBounds
    return (state.memory, results)
  | .inr e => CTree.trigger (SubE := E) e

/-- Interpret an operation given an operation pointer and an interpreter state. -/
def interpretOp (interpOpCode : RegionOpCodeInterpreter E) (op : OperationPtr)
    {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : op.InBounds ctx.raw := by grind)
    : RegionTree E ctx (InterpreterState ctx)
        (InterpreterState ctx × Option ControlFlowAction) := do
  let some operands := state.variables.getOperandValues op
    | fail
  let opType := op.getOpType ctx.raw inBounds
  let opCTree := (interpOpCode opType (op.getProperties ctx.raw opType)
    (op.getResultTypes ctx.raw) (op.getOperandTypes ctx.raw) operands (op.getSuccessors ctx.raw)
    state.memory (op.getRegions ctx.raw))
  let opCTreeWithRegion : RegionTree E _ _ _ :=
    OpRegionTree.handle (opRegionHandler op) opCTree
  /- Call the dialect-specific operation interpreter.
  While the user-defined interpreter calls region with a `MemoryState`, we here attach the
  `InterpreterState` as well. This prevents the user from using the `InterpreterState` directly. -/
  let (resultValues, mem, action) ← CTree.interp (withVariables state.variables)
    opCTreeWithRegion
  let some variables := state.variables.setResultValues? op resultValues inBounds
    | fail
  return (⟨variables, mem⟩, action)

/--
A location where interpretation occurs during `interpretCFG`.
It is either a block in bounds with its argument values, or an operation in bounds.
-/
abbrev interpretCFG.StateLocation (ctx : WfIRContext OpCode) :=
  ({bb : BlockPtr // bb.InBounds ctx.raw} × Array RuntimeValue) ⊕ {op : OperationPtr // op.InBounds ctx.raw}

/--
Interpret one block entry or operation in the region's CFG, returning a tree of possible outcomes
and next locations to interpret.
-/
def interpretCFG.iter (interpOpCode : RegionOpCodeInterpreter E) {ctx : WfIRContext OpCode}
    (location : interpretCFG.StateLocation ctx) (state : InterpreterState ctx)
    : RegionTree E ctx (InterpreterState ctx)
        ((interpretCFG.StateLocation ctx × InterpreterState ctx) ⊕
          (InterpreterState ctx × Array RuntimeValue)) := do
  match location with
  | .inl (⟨block, blockInBounds⟩, values) =>
    if values.size != block.getNumArguments ctx.raw then
      return ← fail
    let some variables := state.variables.setArgumentValues? block values | fail
    rlet some firstOp := block.getFirstOp ctx.raw | fail
    return .inl (.inr ⟨firstOp, by grind⟩, ⟨variables, state.memory⟩)
  | .inr ⟨op, opInBounds⟩ =>
    let (state, action) ← interpretOp interpOpCode op state opInBounds
    match action with
    | some (.return results) => return .inr (state, results)
    | some (.branch args dest) =>
      if h : dest.InBounds ctx.raw then
        return .inl (.inl (⟨dest, h⟩, args), state)
      else
        fail
    | none =>
      rlet some nextOp := op.getNextOp ctx.raw | fail
      return .inl (.inr ⟨nextOp, by grind⟩, state)

/-- Interpret a region's CFG starting at its entry block, leaving nested region calls as effects. -/
def interpretCFG (interpOpCode : RegionOpCodeInterpreter E) (region : RegionPtr)
    (values : Array RuntimeValue) {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw := by grind)
    : RegionTree E ctx (InterpreterState ctx) (InterpreterState ctx × Array RuntimeValue) := do
  rlet some firstBlock := region.getFirstBlock ctx.raw | fail
  /- Iterate (possibly infinitely) over the region's blocks and operations. -/
  CTree.iter (fun (next, state) => interpretCFG.iter interpOpCode next state)
    (.inl (⟨firstBlock, by grind⟩, values), state)

/-- Run a region call by interpreting the CFG of the region. -/
def interpretRegion.handler (interpOpCode : RegionOpCodeInterpreter E) {ctx : WfIRContext OpCode} :
    (call : RunRegionEIn ctx (InterpreterState ctx)) →
      RegionTree E ctx (InterpreterState ctx) (RunRegionE ctx (InterpreterState ctx) call)
  | ⟨region, values, state, inBounds⟩ => interpretCFG interpOpCode region values state inBounds

/-- Interpret a region starting at its entry block with the given values. -/
def interpretRegion (interpOpCode : RegionOpCodeInterpreter E) (region : RegionPtr)
    (values : Array RuntimeValue) {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw := by grind)
    : CTree E FreezeC (InterpreterState ctx × Array RuntimeValue) :=
  CTree.mrec (E := RunRegionE ctx (InterpreterState ctx)) (interpretRegion.handler interpOpCode)
    ⟨region, values, state, inBounds⟩

/-- Interpret a function body with the given runtime arguments and initial memory. -/
def interpretFunction (interpOpCode : RegionOpCodeInterpreter E) (op : OperationPtr)
    (values : Array RuntimeValue) (mem : MemoryState) {ctx : WfIRContext OpCode}
    (opIn : op.InBounds ctx.raw := by grind)
    : CTree E FreezeC (MemoryState × Array RuntimeValue) := do
  let some funcOp := FunctionOp.of? op ctx.raw | fail
  if h : op.getNumRegions ctx.raw ≠ 1 then
    fail
  else
    let (state, results) ← interpretRegion interpOpCode funcOp.getFunctionBody
      values ⟨.empty ctx, mem⟩
    return (state.memory, results)

end

/-- Maps the symbol of each function, such as `@f`, to its function. -/
abbrev FunctionMap := Std.HashMap String OperationPtr

/--
Interpret the function calls of `tree` by running the callees in `functions` with `interpOpCode`.
Calling a symbol that is not a function is undefined behavior.
-/
def resolveCalls {EIn : Type} {E : EIn → Type} [ErrorE -< E] [UBE -< E]
    (interpOpCode : RegionOpCodeInterpreter (CallE ⊕ₑ E)) (functions : FunctionMap)
    {ctx : WfIRContext OpCode} (tree : CTree (CallE ⊕ₑ E) FreezeC α) : CTree E FreezeC α :=
  CTree.interp_mrec (E := CallE) (fun ⟨callee, arguments, memory⟩ => do
    let some funcPtr := functions[callee]? | ub
    if h : funcPtr.InBounds ctx.raw then
      interpretFunction interpOpCode (ctx := ctx) funcPtr arguments memory
    else
      fail) tree

end CTree
end Veir

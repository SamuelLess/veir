import Veir.PatternRewriter.Puddle.Builders
import Veir.PatternRewriter.Puddle.Execution
import Veir.PatternRewriter.Puddle.Validity
import Veir.PatternRewriter.Puddle.CTreeValidity
import Veir.Input
import Veir.Printer

open Veir
open Veir.Input
open Veir.Puddle
open Veir.Data

/-!
## Useful lemmas for reasoning about `InterpretsTo` and `RuntimeValue` refinements
-/

private theorem constant_iff (ty : IntegerType) (props : propertiesOf (.arith .constant : OpCode))
    (v : RuntimeValue) :
    InterpretsTo (.arith .constant) props #[ty] #[] #[v] ↔
      ∃ attr, props = .int attr ∧ v = .int ty.bitwidth (.val (BitVec.ofInt ty.bitwidth attr.value)) := by
  cases props <;> simp only [InterpretsTo, RuntimeValue.ArrayConforms, List.size_toArray, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.lt_one_iff, List.getElem!_toArray,
    List.getElem!_eq_getElem?_getD, forall_eq, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero,
    Option.getD_some, true_and, interpretOp', Arith.interpretOp', List.getElem_toArray,
    TypeAttr.of_val, Attribute.of, Interp.pure_eq, reduceCtorEq, false_and, exists_false]
  all_goals
    constructor
    · rintro ⟨_, h⟩
      grind [h .empty]
    · grind

private theorem addi_iff {signedness : IntegerType.Signedness} (w : Nat) (props : propertiesOf (.arith .addi : OpCode))
    (x y : LLVM.Int w) (v : RuntimeValue) :
    InterpretsTo (.arith .addi) props #[IntegerType.mk w signedness] #[.int w x, .int w y] #[v] ↔
      v = .int w (LLVM.Int.add x y props.attr.nsw props.attr.nuw) := by
  simp only [InterpretsTo, RuntimeValue.ArrayConforms, List.size_toArray, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.lt_one_iff, List.getElem!_toArray,
    List.getElem!_eq_getElem?_getD, forall_eq, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero,
    Option.getD_some, true_and, interpretOp', Arith.interpretOp', ne_eq, not_true_eq_false,
    ↓reduceDIte, LLVM.Int.cast_self, Interp.pure_eq, Interp.bind_ok, Interp.ok.injEq, Prod.mk.injEq,
    Array.mk.injEq, List.cons.injEq, and_true]
  constructor
  · rintro ⟨_, h⟩
    grind [h .empty]
  · grind

private theorem muli_iff {signedness : IntegerType.Signedness} (w : Nat) (props : propertiesOf (.arith .muli : OpCode))
    (x y : LLVM.Int w) (v : RuntimeValue) :
    InterpretsTo (.arith .muli) props #[IntegerType.mk w signedness] #[.int w x, .int w y] #[v] ↔
      v = .int w (LLVM.Int.mul x y props.attr.nsw props.attr.nuw) := by
  simp only [InterpretsTo, RuntimeValue.ArrayConforms, List.size_toArray, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.lt_one_iff, List.getElem!_toArray,
    List.getElem!_eq_getElem?_getD, forall_eq, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero,
    Option.getD_some, true_and, interpretOp', Arith.interpretOp', ne_eq, not_true_eq_false,
    ↓reduceDIte, LLVM.Int.cast_self, Interp.pure_eq, Interp.bind_ok, Interp.ok.injEq, Prod.mk.injEq,
    Array.mk.injEq, List.cons.injEq, and_true, forall_const]
  grind

private theorem add_zero_refines (w : Nat) (x : LLVM.Int w) (nsw nuw : Bool) :
    RuntimeValue.int w (LLVM.Int.add x (.val (BitVec.ofInt w 0)) nsw nuw) ⊒ .int w x := by
  cases x <;> simp [LLVM.Int.add, LLVM.Int.isRefinedBy, Id.run, pure]
  grind

private theorem mul_two_refines (w : Nat) (x : LLVM.Int w) (nsw nuw : Bool) :
    RuntimeValue.int w (LLVM.Int.mul x (.val (BitVec.ofInt w 2)) nsw nuw) ⊒
      .int w (LLVM.Int.add x x) := by
  cases x <;> simp [LLVM.Int.mul, LLVM.Int.add,
    LLVM.Int.isRefinedBy, Id.run, pure, BitVec.mul_two]
  grind

/- ## Example patterns -/

/-- Match an arithmetic constant of a given value. -/
def matchConstant (returnType : Handle OpCode .type) (constant : Int)
    : MatchProg.Builder (Handle OpCode .value) := do
  let op ← MatchProg.operation (.arith .constant) #[] #[returnType]
    (fun properties => properties.intAttr?.any (·.value = constant))
  return op.res[0]!

/-- Rewrite `x + 0` to `x`. -/
private def addZero : Pattern OpCode :=
  Pattern.Builder
    (do
      let returnType ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value returnType
      let cstVal ← matchConstant returnType 0
      let _ ← MatchProg.root (.arith .addi) #[x, cstVal] #[returnType]
      return x)
    pure
    (fun x => x)

theorem addZero_valid : Pattern.Valid addZero := by
  simp only [addZero, matchConstant]
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w⟩ x cstProp val propzero _ hinterpCst
  obtain ⟨_, rfl, rfl⟩ := (constant_iff _ _ _).mp hinterpCst
  intro addProp val _ hinterpAdd
  obtain rfl := (addi_iff _ _ _ _ _).mp hinterpAdd
  grind [add_zero_refines]

/-- Rewrite `x * 2` to `x + x`. -/
private def mulTwo : Pattern OpCode :=
  Pattern.Builder
    (do
      let returnType ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value returnType
      let cstVal ← matchConstant returnType 2
      let _ ← MatchProg.root (.arith .muli) #[x, cstVal] #[returnType]
      return (returnType, x))
    (fun (returnType, x) => do
      let properties ← CreateProg.property (.arith .addi)
        (default : propertiesOf (.arith .addi : OpCode))
      let add ← CreateProg.operation (.arith .addi) #[x, x] #[returnType] properties
      return add)
    (fun result => result)

theorem mulTwo_valid : Pattern.Valid mulTwo := by
  simp only [mulTwo, matchConstant]
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w⟩ x cstProp val proptwo _ hinterpCst
  obtain ⟨_, rfl, rfl⟩ := (constant_iff _ _ _).mp hinterpCst
  intro mulProp val _ hinterpMul
  obtain rfl := (muli_iff _ _ _ _ _).mp hinterpMul
  exists (.int w (LLVM.Int.add x x))
  constructor; exact (addi_iff _ _ _ _ _).mpr rfl
  grind [mul_two_refines]

/-- Rewrite `x + 0` to `x`, matching the zero with a native metadata predicate. -/
private def nativeMatch : Pattern OpCode :=
  Pattern.Builder
    (do
      let returnType ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value returnType
      let cst ← MatchProg.operation (.arith .constant) #[] #[returnType]
      MatchProg.matchNative (returnType, cst.properties)
        (fun (type, properties) =>
          type = (IntegerType.signless 32) && properties.intAttr?.any (·.value = 0))
      let _ ← MatchProg.root (.arith .addi) #[x, cst.res[0]!] #[returnType]
      return x)
    pure
    (fun x => x)

/-- Rewrite `x * 2` to `x + 3`, creating the constant metadata with a native function. -/
private def nativeApply : Pattern OpCode :=
  Pattern.Builder
    (do
      let returnType ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value returnType
      let cst ← MatchProg.operation (.arith .constant) #[] #[returnType]
        (fun properties => properties.intAttr?.any (·.value = 2))
      let _ ← MatchProg.root (.arith .muli) #[x, cst.res[0]!] #[returnType]
      return (returnType, x, cst.properties))
    (fun (returnType, x, properties) => do
      let (newType, newProperties) ← CreateProg.applyNative (returnType, properties)
        (fun (type, properties) =>
          properties.intAttr?.map fun attr => (type, .int { attr with value := attr.value + 1 }))
      let constant ← CreateProg.operation (.arith .constant) #[] #[newType] (.inr newProperties)
      let add ← CreateProg.operation (.arith .addi) #[x, constant.res[0]!] #[newType]
      return add)
    (fun result => result)

theorem nativeMatch_valid : Pattern.Valid nativeMatch := by
  simp only [nativeMatch]
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w⟩ x cstProp val _ hinterpCst
  obtain ⟨_, rfl, rfl⟩ := (constant_iff _ _ _).mp hinterpCst
  intro addProp val _ hinterpAddi
  obtain rfl := (addi_iff _ _ _ _ _).mp hinterpAddi
  intro _
  obtain rfl : w = 32 := by grind [IntegerType.signless]
  intro cstPropZero
  grind [add_zero_refines]

/-- A native guard authored after the root can inspect its properties. -/
private def nativeRootGuard (expectNsw : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let zero ← matchConstant ty 0
      let root ← MatchProg.root (.arith .addi) #[x, zero] #[ty]
      MatchProg.matchNative root.properties (fun properties => properties.attr.nsw == expectNsw)
      return x)
    pure
    (fun x => x)

example : (nativeRootGuard false).StructurallyWellFormed := by native_decide

example : (nativeRootGuard false).matcher.ConstrainsRoot := by cbv

/-- Only rewrite an addition whose parent operation has the requested opcode. -/
private def parentOpGuard (parentOpCode : OpCode) : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let zero ← matchConstant ty 0
      let root ← MatchProg.root (.arith .addi) #[x, zero] #[ty]
      let () ← MatchProg.inspectOperation (Outputs := Unit) root.op (fun ctx op => do
        let parent ← op.getParentOp! ctx
        guard (parent.getOpType! ctx == parentOpCode))
      return x)
    pure
    (fun x => x)

example (parentOpCode : OpCode) : Pattern.Valid (parentOpGuard parentOpCode) := by
  simp only [parentOpGuard, matchConstant]
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w⟩ x cstProp val propzero _ hinterpCst
  grind [add_zero_refines, constant_iff, addi_iff]

/- ## Test matcher builder validation -/

/-- A matcher that is missing a root declaration. -/
private def missingRootBuilder : MatchProg.Builder Unit := pure ()

#guard_panic in
#eval (MatchProg.build missingRootBuilder).rootHandle.id

/-- A matcher that has a duplicate root declaration. -/
private def duplicateRootBuilder : MatchProg.Builder Unit := do
  let _ ← MatchProg.root (.arith .addi) #[] #[]
  let _ ← MatchProg.root (.arith .addi) #[] #[]
  return ()

#guard_panic in
#eval (MatchProg.build duplicateRootBuilder).rootHandle.id

/- ## Test pattern execution -/

private structure BinaryProgram where
  ctx : WfIRContext OpCode
  moduleOp : OperationPtr

/-- Parse a complete test module. -/
private def parseBinaryProgram (source : String) : Option BinaryProgram := do
  let (ctx, moduleOp, _) ← (parseSourceString source.toUTF8).toOption
  return ⟨ctx, moduleOp⟩

private def addZeroProgram := r#""builtin.module"() ({
  %input = "arith.constant"() <{ value = 42 : i32 }> : () -> i32
  %zero = "arith.constant"() <{ value = 0 : i32 }> : () -> i32
  %root = "arith.addi"(%input, %zero) : (i32, i32) -> i32
  "test.test"(%root) : (i32) -> ()
}) : () -> ()"#

private def mulTwoProgram := r#""builtin.module"() ({
  %input = "arith.constant"() <{ value = 42 : i32 }> : () -> i32
  %two = "arith.constant"() <{ value = 2 : i32 }> : () -> i32
  %root = "arith.muli"(%input, %two) : (i32, i32) -> i32
  "test.test"(%root) : (i32) -> ()
}) : () -> ()"#

/-- Parse a program, apply a compiled Puddle pattern, and print the resulting module. -/
private def rewriteAndPrint (source : String) (rule : Pattern OpCode) : IO Unit := do
  let some program := parseBinaryProgram source | IO.println "parse failed"
  let pattern := Pattern.compile rule
  let some ctx := RewritePattern.applyInContext pattern.run program.ctx program.moduleOp | IO.println "rewrite failed"
  Printer.printModule ctx.raw program.moduleOp

/--
info: "builtin.module"() ({
  ^4():
    %5 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    "test.test"(%5) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! rewriteAndPrint addZeroProgram addZero

/--
info: "builtin.module"() ({
  ^4():
    %5 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %10 = "arith.addi"(%5, %5) : (i32, i32) -> i32
    "test.test"(%10) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! rewriteAndPrint mulTwoProgram mulTwo

/--
info: "builtin.module"() ({
  ^4():
    %5 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    "test.test"(%5) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! rewriteAndPrint addZeroProgram nativeMatch

/--
info: "builtin.module"() ({
  ^4():
    %5 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    "test.test"(%5) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! rewriteAndPrint addZeroProgram (nativeRootGuard false)

/--
info: "builtin.module"() ({
  ^4():
    %5 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %6 = "arith.constant"() <{"value" = 0 : i32}> : () -> i32
    %7 = "arith.addi"(%5, %6) : (i32, i32) -> i32
    "test.test"(%7) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! rewriteAndPrint addZeroProgram (nativeRootGuard true)

/--
info: "builtin.module"() ({
  ^4():
    %5 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    "test.test"(%5) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! rewriteAndPrint addZeroProgram (parentOpGuard (.builtin .module))

/--
info: "builtin.module"() ({
  ^4():
    %5 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %6 = "arith.constant"() <{"value" = 0 : i32}> : () -> i32
    %7 = "arith.addi"(%5, %6) : (i32, i32) -> i32
    "test.test"(%7) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! rewriteAndPrint addZeroProgram (parentOpGuard (.func .func))

/--
info: "builtin.module"() ({
  ^4():
    %5 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %10 = "arith.constant"() <{"value" = 3 : i32}> : () -> i32
    %11 = "arith.addi"(%5, %10) : (i32, i32) -> i32
    "test.test"(%11) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! rewriteAndPrint mulTwoProgram nativeApply

/- ## Test matching on static information -/

example : SupportedOpCode (.linalg .generic : OpCode) := by
  simp [SupportedOpCode, get_effects, is_terminator]

/--
Replace the result of a `linalg.generic` with its input when its body yields the block argument
`yielded` and nothing else. This only tests matching on static information: it does not check the
indexing maps, so it is not sound in general.
-/
private def genericYields (yielded : Nat) : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := TypeAttr)
      let input ← MatchProg.value ty
      let output ← MatchProg.value ty
      let root ← MatchProg.root (.linalg .generic) #[input, output] #[ty]
      let info ← MatchProg.staticInfo root.op
      MatchProg.matchNative info (fun info => info.bodyProjection? == some #[yielded])
      return input)
    pure
    (fun input => input)

example : (genericYields 0).StructurallyWellFormed := by native_decide

example : (genericYields 0).matcher.ConstrainsRoot := by cbv

/-- The static information of an unbound operation is not well formed. -/
example : ¬ (Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := TypeAttr)
      let input ← MatchProg.value ty
      let _ ← MatchProg.staticInfo ⟨42⟩
      let _ ← MatchProg.root (.linalg .generic) #[input] #[ty]
      return input)
    pure (fun input => input)).StructurallyWellFormed := by native_decide

private def genericProgram := r#""builtin.module"() ({
  "func.func"() <{function_type = (tensor<4x4xf32>, tensor<4x4xf32>) -> tensor<4x4xf32>, sym_name = "f"}> ({
  ^bb0(%arg0: tensor<4x4xf32>, %arg1: tensor<4x4xf32>):
    %0 = "linalg.generic"(%arg0, %arg1) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
    ^bb0(%arg2: f32, %arg3: f32):
      "linalg.yield"(%arg2) : (f32) -> ()
    }) : (tensor<4x4xf32>, tensor<4x4xf32>) -> tensor<4x4xf32>
    "func.return"(%0) : (tensor<4x4xf32>) -> ()
  }) : () -> ()
}) : () -> ()"#

/-- The first operation in the first block of the first region of `op`. -/
private def firstNestedOp (ctx : IRContext OpCode) (op : OperationPtr) : Option OperationPtr := do
  let block ← (op.getRegion! ctx 0).getFirstBlock! ctx
  block.getFirstOp! ctx

/-- Run the matcher of `rule` on the first operation of the first function in `source`. -/
private def matchesInFunction (source : String) (rule : Pattern OpCode) : Option Bool := do
  let program ← parseBinaryProgram source
  let func ← firstNestedOp program.ctx.raw program.moduleOp
  let generic ← firstNestedOp program.ctx.raw func
  return (rule.matcher.run program.ctx.raw generic).isSome

/- The body yields the first block argument, so only `genericYields 0` matches. -/
#guard matchesInFunction genericProgram (genericYields 0) == some true
#guard matchesInFunction genericProgram (genericYields 1) == some false

/-- Apply `rule` to `source` with `Pattern.compileKeepOp`, which keeps the root in place. -/
private def rewriteKeepOpAndPrint (source : String) (rule : Pattern OpCode) : IO Unit := do
  let some program := parseBinaryProgram source | IO.println "parse failed"
  let pattern := Pattern.compileKeepOp rule
  let some ctx := RewritePattern.applyInContext pattern.run program.ctx program.moduleOp
    | IO.println "rewrite failed"
  Printer.printModule ctx.raw program.moduleOp

/- The root has a region, so it is kept without uses rather than erased. -/
/--
info: "builtin.module"() ({
  ^4():
    func.func @f(%arg6_0: tensor<4x4xf32>, %arg6_1: tensor<4x4xf32>) -> tensor<4x4xf32> {
      %10 = "linalg.generic"(%arg6_0, %arg6_1) <{"indexing_maps" = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], "iterator_types" = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], "operandSegmentSizes" = array<i32: 1, 1>}> ({
        ^8(%arg8_0 : f32, %arg8_1 : f32):
          "linalg.yield"(%arg8_0) : (f32) -> ()
      }) : (tensor<4x4xf32>, tensor<4x4xf32>) -> tensor<4x4xf32>
      "func.return"(%arg6_0) : (tensor<4x4xf32>) -> ()
    }
}) : () -> ()
-/
#guard_msgs in
#eval! rewriteKeepOpAndPrint genericProgram (genericYields 0)

/- ## Test creating an operation with static information -/

/--
Swap the operands of a `linalg.generic` whose body yields its first block argument, creating a
`linalg.generic` whose body yields its second one. This only tests creation with static
information: it is not sound in general.
-/
private def swapGenericOperands : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := TypeAttr)
      let input ← MatchProg.value ty
      let output ← MatchProg.value ty
      let root ← MatchProg.root (.linalg .generic) #[input, output] #[ty]
      let info ← MatchProg.staticInfo root.op
      MatchProg.matchNative info (fun info => info.bodyProjection? == some #[0])
      return (input, output, ty, info, root.properties))
    (fun (input, output, ty, info, props) => do
      let info' ← CreateProg.applyNative (Outputs := Handle OpCode .staticInfo) info
        (fun info => some { info with bodyProgram? := some (.projection #[1]) })
      CreateProg.operationWithInfo (.linalg .generic) #[output, input] #[ty] info' (.inr props))
    (fun op => op.res)

example : swapGenericOperands.StructurallyWellFormed := by native_decide

/- The created `linalg.generic` gets a body built from the body program. -/
/--
info: "builtin.module"() ({
  ^4():
    func.func @f(%arg6_0: tensor<4x4xf32>, %arg6_1: tensor<4x4xf32>) -> tensor<4x4xf32> {
      %17 = "linalg.generic"(%arg6_1, %arg6_0) <{"indexing_maps" = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], "iterator_types" = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], "operandSegmentSizes" = array<i32: 1, 1>}> ({
        ^15(%arg15_0 : f32, %arg15_1 : f32):
          "linalg.yield"(%arg15_1) : (f32) -> ()
      }) : (tensor<4x4xf32>, tensor<4x4xf32>) -> tensor<4x4xf32>
      %10 = "linalg.generic"(%arg6_0, %arg6_1) <{"indexing_maps" = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], "iterator_types" = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], "operandSegmentSizes" = array<i32: 1, 1>}> ({
        ^8(%arg8_0 : f32, %arg8_1 : f32):
          "linalg.yield"(%arg8_0) : (f32) -> ()
      }) : (tensor<4x4xf32>, tensor<4x4xf32>) -> tensor<4x4xf32>
      "func.return"(%17) : (tensor<4x4xf32>) -> ()
    }
}) : () -> ()
-/
#guard_msgs in
#eval! rewriteKeepOpAndPrint genericProgram swapGenericOperands

/--
Like `swapGenericOperands`, but with static information whose operand types are not those of the
created operation: creation checks the static information of the created operation, so the
rewrite fails.
-/
private def swapGenericOperandsWrongInfo : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := TypeAttr)
      let input ← MatchProg.value ty
      let output ← MatchProg.value ty
      let root ← MatchProg.root (.linalg .generic) #[input, output] #[ty]
      let info ← MatchProg.staticInfo root.op
      MatchProg.matchNative info (fun info => info.bodyProjection? == some #[0])
      return (input, output, ty, info, root.properties))
    (fun (input, output, ty, info, props) => do
      let info' ← CreateProg.applyNative (Outputs := Handle OpCode .staticInfo) info
        (fun info => some { info with
          operandTypes := info.operandTypes.push info.operandTypes[0]!
          bodyProgram? := some (.projection #[1]) })
      CreateProg.operationWithInfo (.linalg .generic) #[output, input] #[ty] info' (.inr props))
    (fun op => op.res)

/--
info: rewrite failed
-/
#guard_msgs in
#eval! rewriteKeepOpAndPrint genericProgram swapGenericOperandsWrongInfo

/- Neither validity justifies creating an operation from static information yet: the
Interp-based semantics of such a creation is `False`, and its CTree semantics is `fail`. -/
example (opCode : OpCode) operands resultTypes properties info op results
    (assignment : SemanticAssignment) (k : SemanticAssignment → Prop) :
    CreateDecl.semantics (.operationWithInfo opCode operands resultTypes properties info op results)
      assignment k ↔ False := Iff.rfl

example (opCode : OpCode) operands resultTypes properties info op results
    (assignment : SemanticAssignment) (memory : MemoryState)
    (next : SemanticAssignment → MemoryState → FunctionTree Unit) :
    Puddle.CTree.CreateDecl.semantics
      (.operationWithInfo opCode operands resultTypes properties info op results)
      assignment memory next = fail := rfl

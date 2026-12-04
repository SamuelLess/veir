module

public import Veir.Interpreter.RuntimeValue.Basic
public import Veir.GlobalOpInfo
public import Veir.Data.Felt
public import Veir.Data.Tensor

public section

open Veir.Data

namespace Veir

variable {OpInfo : Type} [HasOpInfo OpInfo]
variable {ctx : WfIRContext OpInfo}

namespace RuntimeValue

/--
  A predicate indicating whether a `RuntimeValue` is a value that is a runtime value
  of a given `TypeAttr`.
-/
@[expose]
def Conforms (val : RuntimeValue) (ty : TypeAttr) : Prop :=
  match val, ty with
  | .int bw _, ⟨.integerType intType, _⟩ => intType.bitwidth = bw
  | .float type _, ⟨.floatType floatType, _⟩ => floatType = type
  | .byte bw _, ⟨.byteType byteType, _⟩ => byteType.bitwidth = bw
  | .int bw _, ⟨.modArithType modArithType, _⟩ => modArithType.modulus.type.bitwidth = bw
  | .int bw _, ⟨.indexType _, _⟩ => bw = IndexType.bitwidth
  | .reg _, ⟨.registerType _, _⟩ => True
  | .addr _, ⟨.llvmPointerType _, _⟩ => True
  | .felt fieldType value, ⟨.feltType expectedType, _⟩ =>
    fieldType = expectedType ∧ FeltSemantics.IsCanonical fieldType value
  | .tensor shape elements, ⟨.tensorType tensorType, _⟩ =>
    if h : tensorType.elementType.isType then
      shape = tensorType.shape ∧
      elements.size = tensorType.numElements ∧
        ∀ i : Fin elements.size, Conforms elements[i] ⟨tensorType.elementType, h⟩
    else False
  | _, _ => False
termination_by val

/-- Decide conformance recursively, including tensor sizes and element types. -/
def decidableConforms (val : RuntimeValue) (ty : TypeAttr) : Decidable (Conforms val ty) := by
  unfold Conforms
  split <;> try infer_instance
  · next shape elements tensorType _ =>
      have (h) (i : Fin elements.size) := decidableConforms elements[i] ⟨tensorType.elementType, h⟩
      infer_instance
termination_by val

instance : Decidable (Conforms val ty) := decidableConforms val ty

@[simp, grind =]
theorem Conforms.integerType :
    Conforms runtimeValue (.of IntegerType intType) ↔
    ∃ val, runtimeValue = .int intType.bitwidth val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.byteType {runtimeValue byteType} :
    Conforms runtimeValue (.of LLVM.ByteType byteType) ↔
    ∃ val, runtimeValue = .byte byteType.bitwidth val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.floatType :
    Conforms runtimeValue (.of FloatType fltType) ↔
    ∃ val, runtimeValue = .float fltType val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.modArithType {runtimeValue modArithType} :
    Conforms runtimeValue (.of ModArithType modArithType) ↔
    ∃ val, runtimeValue = .int modArithType.modulus.type.bitwidth val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.indexType :
    Conforms runtimeValue (.of IndexType idxType) ↔
    ∃ val, runtimeValue = .int IndexType.bitwidth val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.registerType :
    Conforms runtimeValue (.of RegisterType regType) ↔
    ∃ val, runtimeValue = .reg val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.llvmPointerType :
    Conforms runtimeValue (.of LLVM.PointerType ptrType) ↔
    ∃ val, runtimeValue = .addr val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.feltType {runtimeValue feltTy} :
    Conforms runtimeValue (.of FeltType feltTy) ↔
    ∃ val, runtimeValue = .felt feltTy val ∧ FeltSemantics.IsCanonical feltTy val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

/--
  A tensor value carries the type's shape, with one element per entry of the
  shape's product, every element conforming to the element type.
-/
@[simp, grind =]
theorem Conforms.tensorType {runtimeValue tensorType} :
    Conforms runtimeValue (.of TensorType tensorType) ↔
    ∃ elements, runtimeValue = .tensor tensorType.shape elements ∧
      elements.size = tensorType.numElements ∧
      ∃ h : tensorType.elementType.isType,
        ∀ e ∈ elements, Conforms e ⟨tensorType.elementType, h⟩ := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject, reduceCtorEq, false_and,
      exists_false]
  next shape elements =>
    split
    · next h =>
      constructor
      · intro ⟨hshape, hsize, hall⟩
        refine ⟨elements, ?_, hsize, h, ?_⟩
        · simp [hshape]
        · intro e he
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp he
          exact hall ⟨i, hi⟩
      · intro ⟨elems, heq, hsize, _, hall⟩
        obtain ⟨rfl, rfl⟩ := RuntimeValue.tensor.inj heq
        exact ⟨rfl, hsize, fun i => hall _ (Array.getElem_mem i.isLt)⟩
    · next h => simp [h]

/-- The number of elements of a tensor type is that of a tensor of the model with its shape. -/
theorem _root_.Veir.TensorType.numElements_eq_numElems (type : TensorType) :
    type.numElements = Data.Tensor.numElems type.shape.toList := by
  have h : ∀ (shape : List Nat) (acc : Nat),
      shape.foldl Nat.mul acc = acc * Data.Tensor.numElems shape := by
    intro shape
    induction shape with
    | nil => simp [Data.Tensor.numElems]
    | cons d ds ih =>
      intro acc
      simp only [List.foldl_cons, ih, Data.Tensor.numElems, Nat.mul_eq, Nat.mul_assoc]
  rw [TensorType.numElements, ← Array.foldl_toList, h, Nat.one_mul]

/-- A type attribute whose value is the tensor type `t` is `t`. -/
theorem _root_.Veir.TypeAttr.eq_of_val_eq_tensorType {ty : TypeAttr} {t : TensorType}
    (hty : ty.val = .tensorType t) : ty = TypeAttr.of TensorType t := by
  obtain ⟨v, hv⟩ := ty
  simp only at hty
  subst hty
  simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject]
  rfl

/--
  A value of a tensor type is the `tensor` value of the shape and the row-major elements of
  a tensor of the model with the shape of the type, every element conforming to the element
  type.
-/
theorem Conforms.tensorType_iff_tensor {v : RuntimeValue} {t : TensorType} :
    Conforms v (.of TensorType t) ↔
      ∃ T : Data.Tensor RuntimeValue, T.shape = t.shape.toList ∧
        v = .tensor t.shape T.toList.toArray ∧
        ∃ h : t.elementType.isType, ∀ x ∈ T.toList, Conforms x ⟨t.elementType, h⟩ := by
  rw [Conforms.tensorType]
  constructor
  · rintro ⟨e, rfl, hsize, h, hall⟩
    have hl := Data.Tensor.toList_ofArray (shape := t.shape.toList) (elems := e)
      (by rw [hsize, TensorType.numElements_eq_numElems])
    exact ⟨.ofArray t.shape.toList e, rfl, by simp [hl], h,
      fun x hx => hall x (by simpa [hl] using hx)⟩
  · rintro ⟨T, hshape, rfl, h, hall⟩
    exact ⟨_, rfl, by simp [Data.Tensor.length_toList, hshape, TensorType.numElements_eq_numElems],
      h, fun x hx => hall x (by simpa using hx)⟩

@[expose]
def ArrayConforms (source : Array RuntimeValue) (target : Array TypeAttr) : Prop :=
  source.size = target.size ∧ ∀ (i : Nat) (_ : i < source.size), source[i]!.Conforms target[i]!

instance (source : Array RuntimeValue) (target : Array TypeAttr) :
    Decidable (ArrayConforms source target) := by
  unfold ArrayConforms
  infer_instance

theorem ArrayConforms.take_succ_eq {source : Array RuntimeValue} {target : Array TypeAttr} :
    source.size = target.size →
    n < source.size →
    (ArrayConforms (source.take (n + 1)) (target.take (n + 1)) ↔
    (ArrayConforms (source.take n) (target.take n) ∧ (source[n]!).Conforms target[n]!)) := by
  simp only [ArrayConforms]
  intro hsize hn
  constructor
  · rintro ⟨_, h⟩
    constructor
    · constructor; grind
      intro i hi
      grind [h i]
    · grind [h n]
  · rintro ⟨⟨_, h⟩, hn⟩
    constructor; grind
    intro i hi
    grind [h i]

/-! Pointwise conformance of a list of runtime values with a list of type attributes. -/
def ListConforms (source : List RuntimeValue) (target : List TypeAttr) : Prop :=
  match source, target with
  | [], [] => True
  | (x :: xs), (y :: ys) => x.Conforms y ∧ ListConforms xs ys
  | _, _ => False

theorem ListConforms.iff_arrayConforms_toArray :
    ListConforms source target ↔ ArrayConforms source.toArray target.toArray := by
  simp only [ArrayConforms, List.size_toArray, List.getElem!_toArray]
  induction source generalizing target with
  | nil => grind [ListConforms]
  | cons x xs ih =>
    cases target with
    | nil => grind [ListConforms]
    | cons y ys => simp [ListConforms, Nat.forall_lt_succ_left, ih, and_left_comm]

theorem ArrayConforms.iff_listConforms_toList :
    ArrayConforms source target ↔ ListConforms source.toList target.toList := by
  simpa using (ListConforms.iff_arrayConforms_toArray
    (source := source.toList) (target := target.toList)).symm

namespace ListConforms

@[grind .]
theorem cons_inv_right :
    ListConforms source (y :: target) →
    ∃ x xs, source = x :: xs ∧ x.Conforms y ∧ ListConforms xs target := by
  cases source <;> grind [ListConforms]

@[grind .]
theorem cons_inv_left :
    ListConforms (x :: source) target →
    ∃ y ys, target = y :: ys ∧ x.Conforms y ∧ ListConforms source ys := by
  cases target <;> grind [ListConforms]

@[grind .]
theorem nil_inv_right :
    ListConforms source [] → source = [] := by
  cases source <;> simp [ListConforms]

@[grind .]
theorem nil_inv_left :
    ListConforms [] target → target = [] := by
  cases target <;> simp [ListConforms]

end ListConforms

end RuntimeValue

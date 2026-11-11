module

public import Veir.IR.OpInfo
public import Veir.Dialects.Linalg.Properties
public import Veir.Dialects.Linalg.Relayout
public import Veir.Verifier.Basic
meta import Veir.Meta.OpCode

namespace Veir

public section

@[opcodes]
inductive Linalg where
| generic
| yield
| pack
| unpack
deriving Inhabited, Repr, Hashable, DecidableEq

@[expose, properties_of]
def Linalg.propertiesOf (op : Linalg) : Type :=
match op with
| .generic => LinalgGenericProperties
| .yield => Unit
| .pack => LinalgPackProperties
| .unpack => LinalgUnpackProperties

def Linalg.fromAttrDict
    (op : Linalg) (attrDict : Std.HashMap ByteArray Attribute) :
    Except String (Linalg.propertiesOf op) := by
  cases op
  case generic => exact LinalgGenericProperties.fromAttrDict attrDict
  case yield =>
    exact if attrDict.size > 0 then
      let plural := if attrDict.size = 1 then "property" else "properties"
      .error s!"linalg.yield: expected no properties, but got {attrDict.size} {plural}"
    else .ok ()
  case pack => exact LinalgPackProperties.fromAttrDict attrDict
  case unpack => exact LinalgUnpackProperties.fromAttrDict attrDict

def Linalg.toAttrDict
    (op : Linalg) (props : Linalg.propertiesOf op) :
    Std.HashMap ByteArray Attribute :=
  match op with
  | .generic => props.toAttrDict
  | .yield => Std.HashMap.emptyWithCapacity 0
  | .pack => props.toAttrDict
  | .unpack => props.toAttrDict

/-- `linalg` operations have no memory effects of their own, as in MLIR. -/
@[get_effects]
def Linalg.getEffects
    (_op : Linalg) (_props : Linalg.propertiesOf _op) : MemoryEffects :=
  .none

def Linalg.isConstantLike (_op : Linalg) : Bool :=
  false

def Linalg.hasSSADominance (_op : Linalg) (_index : Nat) : Bool :=
  true

@[is_terminator]
def Linalg.isTerminator (op : Linalg) : Bool :=
  match op with
  | .yield => true
  | _ => false

#generate_dialect Linalg

instance : IsOpCode Linalg where
  fromName := Linalg.fromName
  name := Linalg.name
  propertiesOf := Linalg.propertiesOf
  fromAttrDict := Linalg.fromAttrDict
  toAttrDict := Linalg.toAttrDict

/--
  The shape and element type of a `linalg.generic` operand. A tensor is indexed by
  its shape and yields its elements; any other type is a scalar, which has rank 0
  and is passed to the body as is. As in MLIR, this includes vectors.
-/
def Linalg.operandShapeAndElementType (type : Attribute) : Array Nat × Attribute :=
  match type with
  | .tensorType tensor => (tensor.shape, tensor.elementType)
  | type => (#[], type)

/-- Verify a `linalg.generic` operation, following MLIR's `LinalgOp` verifier. -/
def Linalg.verifyGeneric {OpInfo : Type} [IsOpCode OpInfo] [HasDialect OpInfo Linalg]
    (op : OperationPtr) (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) :
    Except String PUnit := do
  let instrName := "linalg.generic"
  let props := op.getProperties! ctx.raw Linalg.generic
  let operandTypes := op.getOperandTypes! ctx.raw
  let numInputs := props.numInputs
  -- The encoding of `operandSegmentSizes` is checked when parsing it.
  let numSegmentOperands := numInputs + props.numOutputs
  if numSegmentOperands ≠ op.getNumOperands ctx.raw opIn then
    throw s!"{instrName}: operandSegmentSizes describes {numSegmentOperands} operands, \
      got {op.getNumOperands ctx.raw opIn}"
  -- This also checks that there is one indexing map per operand.
  let operands := operandTypes.map (Linalg.operandShapeAndElementType ·.val)
  props.verifyIndexingMaps (operands.map (·.1))
  if op.getNumSuccessors ctx.raw opIn ≠ 0 then
    throw s!"{instrName}: expected 0 successors"
  -- The outputs are tensors, and each one is returned as the result of the same type.
  let outputTypes := operandTypes.extract numInputs
  for h : i in [0:outputTypes.size] do
    let _ ← outputTypes[i].verifyTensorType
      s!"{instrName}: expected operand {numInputs + i} to be a tensor"
  let resultTypes := op.getResultTypes! ctx.raw
  if resultTypes.size ≠ outputTypes.size then
    throw s!"{instrName}: expected the number of tensor results ({resultTypes.size}) to be \
      equal to the number of output tensors ({outputTypes.size})"
  for h : i in [0:resultTypes.size] do
    if resultTypes[i].val ≠ outputTypes[i]!.val then
      throw s!"{instrName}: expected type of operand #{numInputs + i} \
        ({outputTypes[i]!}) to match type of corresponding result ({resultTypes[i]})"
  -- The body is a single block with one argument per operand, holding its element.
  let regionErr := s!"{instrName}: expects to have 1 region with 1 block"
  if op.getNumRegions ctx.raw opIn ≠ 1 then
    throw regionErr
  let block ← (op.getRegion! ctx.raw 0).getSingleBlock ctx regionErr
  if block.getNumArguments! ctx.raw ≠ operands.size then
    throw s!"{instrName}: expected as many non-induction variable region arguments as \
      the number of input/output operands"
  for h : i in [0:operands.size] do
    let argType := (block.getArgument i).getType! ctx.raw
    if argType.val ≠ operands[i].2 then
      throw s!"{instrName}: expected type of bb argument #{i} ({argType}) to match element \
        or self type of the corresponding operand ({operands[i].2})"
  -- The operands of the `linalg.yield` are checked by its own verifier.
  block.verifyImplicitTerminator ctx Linalg.yield

/--
  Verify a `linalg.yield` operation: it terminates the body of a `linalg.generic`
  and yields one element per output.
-/
def Linalg.verifyYield {OpInfo : Type} [IsOpCode OpInfo] [HasDialect OpInfo Linalg]
    (op : OperationPtr) (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) :
    Except String PUnit := do
  let instrName := "linalg.yield"
  op.verifyTerminatorCounts ctx opIn 0
  let some parent := op.getParentOp! ctx.raw
    | throw s!"{instrName}: expected the parent operation to be linalg.generic"
  if toDialect? Linalg (parent.getOpType! ctx.raw) ≠ some Linalg.generic then
    throw s!"{instrName}: expected the parent operation to be linalg.generic"
  -- The parent may be verified after this operation, so its segment sizes are not
  -- trusted, and its operands only as far as its indexing maps describe them.
  let props := parent.getProperties! ctx.raw Linalg.generic
  let outputTypes :=
    (parent.getOperandTypes! ctx.raw).extract props.numInputs props.indexingMaps.size
  let yieldTypes := op.getOperandTypes! ctx.raw
  if yieldTypes.size ≠ outputTypes.size then
    throw s!"{instrName}: expected {outputTypes.size} operand(s), one per output, \
      but found {yieldTypes.size}"
  for h : i in [0:yieldTypes.size] do
    let elementType := (Linalg.operandShapeAndElementType outputTypes[i]!.val).2
    if yieldTypes[i].val ≠ elementType then
      throw s!"{instrName}: expected operand {i} to have the output element type \
        {elementType}, but found {yieldTypes[i]}"

/--
  Upstream's `isInvalidPackingPosSpecification`: `dimsPos` holds more than `rank` dimensions, a
  dimension twice, or a dimension out of `[0, rank)`.
-/
def Linalg.isInvalidPackingPosSpecification (dimsPos : Array Int) (rank : Nat) : Bool :=
  dimsPos.size > rank || !decide dimsPos.toList.Nodup ||
    dimsPos.any (fun d => d < 0 || d ≥ rank)

/--
  Verify the parts of a `linalg.pack` or `linalg.unpack` that upstream's
  `commonVerifierPackAndUnPackOp` verifies, for static tiles: the tensor types `unpacked` (the
  source of a pack, the destination of an unpack) and `packed`, and the properties
  `innerDimsPos`, `staticInnerTiles` and `outerDimsPerm`. The packed shape must be the one
  upstream's `PackOp::inferPackedShape` infers (`Linalg.Relayout.packedShape`).

  Upstream does not check that the element types of the source and the destination agree;
  VeIR requires it, as an unpack or a pack does not convert its elements.
-/
def Linalg.verifyRelayout (instrName : String) (unpacked packed : TensorType)
    (innerDimsPos staticInnerTiles outerDimsPerm : Array Int) : Except String PUnit := do
  if staticInnerTiles.any (· = 0) then
    throw s!"{instrName}: invalid zero tile factor"
  if staticInnerTiles.any (· < 0) then
    throw s!"{instrName}: dynamic inner tiles are not supported"
  let unpackedRank := unpacked.shape.size
  if Linalg.isInvalidPackingPosSpecification innerDimsPos unpackedRank then
    throw s!"{instrName}: invalid inner_dims_pos vector"
  if Linalg.isInvalidPackingPosSpecification outerDimsPerm unpackedRank then
    throw s!"{instrName}: invalid outer_dims_perm vector"
  if !outerDimsPerm.isEmpty ∧ outerDimsPerm.size ≠ unpackedRank then
    throw s!"{instrName}: outer_dims_perm must be a permutation or empty"
  if staticInnerTiles.size > unpackedRank then
    throw s!"{instrName}: tiling factors must be less than or equal to the input rank for pack \
      or output rank for unpack"
  if staticInnerTiles.size ≠ innerDimsPos.size then
    throw s!"{instrName}: tiling factors must equal the number of dimensions to tile"
  let packedRank := packed.shape.size
  if packedRank ≠ unpackedRank + staticInnerTiles.size then
    throw s!"{instrName}: packed rank != (unpacked rank + num tiling factors), got \
      {packedRank} != {unpackedRank + staticInnerTiles.size}"
  for h : i in [0:staticInnerTiles.size] do
    let dimSize := packed.shape[unpackedRank + i]!
    if (dimSize : Int) ≠ staticInnerTiles[i] then
      throw s!"{instrName}: mismatch in inner tile sizes specified and shaped of tiled \
        dimension in the packed type at index {i}: got {dimSize} != {staticInnerTiles[i]}"
  let some layout := Linalg.Relayout.mk? innerDimsPos staticInnerTiles
      (Linalg.fullOuterPerm outerDimsPerm unpackedRank) unpacked.shape
    | throw s!"{instrName}: invalid inner_dims_pos, inner_tiles or outer_dims_perm"
  if packed.shape ≠ layout.packedShape then
    throw s!"{instrName}: expected {layout.packedShape} for the packed domain value, got \
      {packed.shape}"
  if unpacked.elementType ≠ packed.elementType then
    throw s!"{instrName}: Expected the source and the destination to have the same element type"

/--
  Verify a `linalg.pack` operation, following upstream's verifier for static tiles (see
  `verifyRelayout`): its operands are the source, the destination, and the padding value if
  `hasPaddingValue`, which has the element type of the source; its result has the type of the
  destination. Without a padding value, every tile must be complete: the tiles divide the
  dimensions they tile (upstream's `requirePaddingValue`).
-/
def Linalg.verifyPack {OpInfo : Type} [IsOpCode OpInfo] [HasDialect OpInfo Linalg]
    (op : OperationPtr) (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) :
    Except String PUnit := do
  let instrName := "linalg.pack"
  let props := op.getProperties! ctx.raw Linalg.pack
  op.verifyPlainOpCounts ctx opIn (if props.hasPaddingValue then 3 else 2) 1
  let operandTypes := op.getOperandTypes! ctx.raw
  let source ← operandTypes[0]!.verifyTensorType s!"{instrName}: Expected the source to be a tensor"
  let dest ← operandTypes[1]!.verifyTensorType
    s!"{instrName}: Expected the destination to be a tensor"
  if (op.getResultTypes! ctx.raw).map (·.val) ≠ #[operandTypes[1]!.val] then
    throw s!"{instrName}: Expected the result to have the type of the destination"
  Linalg.verifyRelayout instrName source dest props.innerDimsPos props.staticInnerTiles
    props.outerDimsPerm
  if props.hasPaddingValue then
    if operandTypes[2]!.val ≠ source.elementType then
      throw s!"{instrName}: expected padding_value has {source.elementType} but got: \
        {operandTypes[2]!}"
  else
    let tiles := props.staticInnerTiles
    for h : j in [0:props.innerDimsPos.size] do
      let dim := source.shape[props.innerDimsPos[j].toNat]!
      if (dim : Int) % tiles[j]! ≠ 0 then
        throw s!"{instrName}: invalid tile factor or output size provided. Only full tiles are \
          supported when padding_value is not set"

/--
  Verify a `linalg.unpack` operation, following upstream's verifier for static tiles (see
  `verifyRelayout`): its operands are the source (the packed tensor) and the destination, and its
  result has the type of the destination.
-/
def Linalg.verifyUnpack {OpInfo : Type} [IsOpCode OpInfo] [HasDialect OpInfo Linalg]
    (op : OperationPtr) (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) :
    Except String PUnit := do
  let instrName := "linalg.unpack"
  let props := op.getProperties! ctx.raw Linalg.unpack
  op.verifyPlainOpCounts ctx opIn 2 1
  let operandTypes := op.getOperandTypes! ctx.raw
  let source ← operandTypes[0]!.verifyTensorType s!"{instrName}: Expected the source to be a tensor"
  let dest ← operandTypes[1]!.verifyTensorType
    s!"{instrName}: Expected the destination to be a tensor"
  if (op.getResultTypes! ctx.raw).map (·.val) ≠ #[operandTypes[1]!.val] then
    throw s!"{instrName}: Expected the result to have the type of the destination"
  Linalg.verifyRelayout instrName dest source props.innerDimsPos props.staticInnerTiles
    props.outerDimsPerm
/-- Verify the local invariants of a `linalg` operation. -/
def Linalg.verifyLocalInvariants {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Linalg] (opType : Linalg) (op : OperationPtr)
    (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  match opType with
  | .generic => Linalg.verifyGeneric op ctx opIn
  | .yield => Linalg.verifyYield op ctx opIn
  | .pack => Linalg.verifyPack op ctx opIn
  | .unpack => Linalg.verifyUnpack op ctx opIn

instance : HasOpInfo Linalg where
  verifyLocalInvariants := Linalg.verifyLocalInvariants
  getEffects := Linalg.getEffects
  isConstantLike := Linalg.isConstantLike
  hasSSADominance := Linalg.hasSSADominance
  isTerminator := Linalg.isTerminator

end

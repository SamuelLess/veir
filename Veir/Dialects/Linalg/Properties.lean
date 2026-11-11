module

public import Veir.IR.Attribute
public import Std.Data.HashMap

namespace Veir

public section

/--
  Properties of the `linalg.generic` operation.

  The operands are split into `numInputs` inputs followed by `numOutputs` outputs,
  with one indexing map per operand. MLIR spells this split as the
  `operandSegmentSizes` dense array `[numInputs, numOutputs]`, which is decoded when
  parsing and rebuilt when printing, so that rewrites and proofs work with plain
  numbers. The number of outputs is stored rather than derived from the operands, as
  printing does not see them, and the verifier checks both against the operands.
-/
structure LinalgGenericProperties where
  indexingMaps : Array AffineMapAttr
  iteratorTypes : Array Linalg.IteratorType
  numInputs : Nat
  numOutputs : Nat
  doc : Option StringAttr := none
  libraryCall : Option StringAttr := none
deriving Inhabited, Repr, Hashable, DecidableEq

/-- The property names `linalg.generic` accepts, as spelled in MLIR. -/
private def linalgGenericPropertyNames : List ByteArray :=
  ["indexing_maps", "iterator_types", "operandSegmentSizes", "doc", "library_call"].map
    (·.toUTF8)

/-- Read an optional string property of `linalg.generic`. -/
private def linalgGenericStringProperty (attrDict : Std.HashMap ByteArray Attribute)
    (field : String) : Except String (Option StringAttr) :=
  match attrDict[field.toUTF8]? with
  | none => pure none
  | some (.stringAttr attr) => pure (some attr)
  | some attr =>
    throw s!"linalg.generic: expected '{field}' to be a string attribute, but got {attr}"

def LinalgGenericProperties.fromAttrDict (attrDict : Std.HashMap ByteArray Attribute) :
    Except String LinalgGenericProperties := do
  if let some (key, _) := attrDict.toArray.find? (fun (key, _) =>
      !linalgGenericPropertyNames.contains key) then
    throw s!"linalg.generic: unexpected property '{String.fromUTF8! key}'"

  let some mapsAttr := attrDict["indexing_maps".toUTF8]?
    | throw "linalg.generic: requires attribute 'indexing_maps'"
  let .arrayAttr mapsAttr := mapsAttr
    | throw s!"linalg.generic: expected 'indexing_maps' to be an array attribute, but got {mapsAttr}"
  let indexingMaps ← mapsAttr.value.mapM fun
    | .affineMapAttr map => pure map
    | attr => throw s!"linalg.generic: expected 'indexing_maps' to contain affine maps, but got {attr}"

  let some iteratorsAttr := attrDict["iterator_types".toUTF8]?
    | throw "linalg.generic: requires attribute 'iterator_types'"
  let .arrayAttr iteratorsAttr := iteratorsAttr
    | throw s!"linalg.generic: expected 'iterator_types' to be an array attribute, but got {iteratorsAttr}"
  let iteratorTypes ← iteratorsAttr.value.mapM fun
    | .linalgIteratorTypeAttr iterator => pure iterator.value
    | attr => throw s!"linalg.generic: expected 'iterator_types' to contain iterator types, but got {attr}"

  -- Only the encoding of the segment sizes is checked here; the verifier checks them
  -- against the operands, as MLIR does.
  let some sizesAttr := attrDict["operandSegmentSizes".toUTF8]?
    | throw "linalg.generic: requires attribute 'operandSegmentSizes'"
  let .denseArrayAttr sizes := sizesAttr
    | throw s!"linalg.generic: expected 'operandSegmentSizes' to be a dense array attribute, but got {sizesAttr}"
  if sizes.elementType ≠ .signless 32 then
    throw "linalg.generic: Expected 'operandSegmentSizes' to be an i32 dense array attribute"
  let #[numInputs, numOutputs] := sizes.values
    | throw s!"linalg.generic: operandSegmentSizes expected 2 entries, got {sizes.values.size}"
  if let some size := sizes.values.find? (· < 0) then
    throw s!"linalg.generic: operandSegmentSizes contains negative size {size}"

  let doc ← linalgGenericStringProperty attrDict "doc"
  let libraryCall ← linalgGenericStringProperty attrDict "library_call"

  return {
    indexingMaps, iteratorTypes, numInputs := numInputs.toNat,
    numOutputs := numOutputs.toNat, doc, libraryCall }

def LinalgGenericProperties.toAttrDict (props : LinalgGenericProperties) :
    Std.HashMap ByteArray Attribute := Id.run do
  let mut dict : Std.HashMap ByteArray Attribute := Std.HashMap.emptyWithCapacity 5
  dict := dict.insert "indexing_maps".toUTF8
    (.arrayAttr ⟨props.indexingMaps.map .affineMapAttr⟩)
  dict := dict.insert "iterator_types".toUTF8
    (.arrayAttr ⟨props.iteratorTypes.map (.linalgIteratorTypeAttr ⟨·⟩)⟩)
  dict := dict.insert "operandSegmentSizes".toUTF8
    (.denseArrayAttr ⟨.signless 32, #[props.numInputs, props.numOutputs]⟩)
  if let some doc := props.doc then
    dict := dict.insert "doc".toUTF8 (.stringAttr doc)
  if let some libraryCall := props.libraryCall then
    dict := dict.insert "library_call".toUTF8 (.stringAttr libraryCall)
  return dict

/--
  The size of loop `i` of a `linalg.generic` and the operand it is taken from, given the
  indexing map and static shape of every operand: the first operand dimension, in operand
  order and then in dimension order, that is indexed by the plain dimension `d<i>`.
-/
@[expose]
def LinalgGenericProperties.loopSource? (operands : Array (AffineMapAttr × Array Nat))
    (i : Nat) : Option (Nat × Nat) :=
  operands.zipIdx.findSome? fun ((map, shape), k) =>
    (map.results.zip shape).findSome? fun
      | (.dim j, size) => if j.val = i then some (size, k) else none
      | (.const _, _) => none

/--
  The size of every loop of a `linalg.generic` and the operand it is taken from, given
  the static shapes of its operands in operand order, with `#[]` for a scalar operand.

  The size of a loop is the first operand dimension it indexes as a plain dimension
  `d<i>` (see `loopSource?`), and it is `none` if no indexing map contains `d<i>`.
-/
@[expose]
def LinalgGenericProperties.loopSizes (props : LinalgGenericProperties)
    (operandShapes : Array (Array Nat)) : Array (Option (Nat × Nat)) :=
  (Array.range props.iteratorTypes.size).map
    (loopSource? (props.indexingMaps.zip operandShapes))

/--
  The size of every loop of a `linalg.generic`, given the static shapes of its
  operands as for `loopSizes`, or `none` if some loop appears in no indexing map.

  The verifier rejects the latter, so a verified operation has loop bounds, and a
  rewrite and its proof can both use this function.
-/
@[expose]
def LinalgGenericProperties.loopBounds (props : LinalgGenericProperties)
    (operandShapes : Array (Array Nat)) : Option (List Nat) :=
  (props.loopSizes operandShapes).toList.mapM (·.map (·.1))

/--
  Verify the indexing maps of a `linalg.generic` against the static shapes of its
  operands, given in operand order, with `#[]` for a scalar operand.

  This mirrors MLIR's `IndexingMapOpInterface::verifyImpl`. Every loop must appear as
  a plain dimension `d<i>` in some indexing map, and its size is taken from the first
  operand dimension it indexes. Every other dimension indexed by `d<i>` must agree with
  that size, and a constant must lie within the dimension it indexes. As in MLIR,
  operand dimensions of size 0 are not checked.
-/
def LinalgGenericProperties.verifyIndexingMaps (props : LinalgGenericProperties)
    (operandShapes : Array (Array Nat)) : Except String Unit := do
  let numLoops := props.iteratorTypes.size
  if props.indexingMaps.size ≠ operandShapes.size then
    throw s!"expected the number of indexing maps ({props.indexingMaps.size}) to be equal \
      to the number of operands ({operandShapes.size})"
  let operands := props.indexingMaps.zip operandShapes
  for h : k in [0:operands.size] do
    let (map, shape) := operands[k]
    if map.numDims ≠ numLoops then
      throw s!"expected indexing map #{k} to have {numLoops} dim(s) to match the number of loops"
    if map.results.size ≠ shape.size then
      throw s!"expected operand #{k} rank ({shape.size}) to match the result rank of \
        indexing map #{k} ({map.results.size})"
  let bounds := props.loopSizes operandShapes
  for h : i in [0:bounds.size] do
    if bounds[i].isNone then
      throw s!"d{i} does not appear in any indexing map"
  for h : k in [0:operands.size] do
    let (map, shape) := operands[k]
    for (result, size) in map.results.zip shape do
      if size = 0 then
        continue
      match result with
      | .dim i =>
        let (loopSize, source) := bounds[i.val]!.get!
        if loopSize ≠ size then
          throw s!"d{i} has size {loopSize} from operand {source} but {size} from operand {k}"
      | .const c =>
        if c < 0 ∨ c ≥ size then
          throw s!"constant {c} in indexing map #{k} is out of bounds for a dimension of size {size}"

/-! ## `linalg.pack` and `linalg.unpack`

`linalg.pack` and `linalg.unpack` relayout a tensor into tiles and back (see
`Veir/Dialects/Linalg/Relayout.lean`). VeIR supports static tile sizes only, i.e. no
`inner_tiles` operands: `static_inner_tiles` holds every tile size.
-/

/-- Properties of `linalg.pack`. `outer_dims_perm` is empty if absent. The `operandSegmentSizes`
of MLIR, `[1, 1, p, 0]`, is decoded into `hasPaddingValue` (`p = 1`). -/
structure LinalgPackProperties where
  innerDimsPos : Array Int
  staticInnerTiles : Array Int
  outerDimsPerm : Array Int := #[]
  hasPaddingValue : Bool := false
deriving Inhabited, Repr, Hashable, DecidableEq

/-- Properties of `linalg.unpack`. `outer_dims_perm` is empty if absent. -/
structure LinalgUnpackProperties where
  innerDimsPos : Array Int
  staticInnerTiles : Array Int
  outerDimsPerm : Array Int := #[]
deriving Inhabited, Repr, Hashable, DecidableEq

/-- Read the `i64` dense array property `field` of the operation `instrName`, if present. -/
def Linalg.optionalDenseI64Property (instrName field : String)
    (attrDict : Std.HashMap ByteArray Attribute) : Except String (Option (Array Int)) := do
  let some attr := attrDict[field.toUTF8]? | return none
  let .denseArrayAttr array := attr
    | throw s!"{instrName}: expected '{field}' to be a dense array attribute, but got {attr}"
  if array.elementType ≠ .signless 64 then
    throw s!"{instrName}: expected '{field}' to be an i64 dense array attribute"
  return some array.values

/-- Read the properties shared by `linalg.pack` and `linalg.unpack`: `inner_dims_pos`,
`static_inner_tiles` and the optional `outer_dims_perm`. -/
def Linalg.relayoutFromAttrDict (instrName : String) (names : List String)
    (attrDict : Std.HashMap ByteArray Attribute) :
    Except String (Array Int × Array Int × Array Int) := do
  if let some (key, _) := attrDict.toArray.find? (fun (key, _) =>
      !names.contains (String.fromUTF8! key)) then
    throw s!"{instrName}: unexpected property '{String.fromUTF8! key}'"
  let some innerDimsPos ← Linalg.optionalDenseI64Property instrName "inner_dims_pos" attrDict
    | throw s!"{instrName}: requires attribute 'inner_dims_pos'"
  let some staticInnerTiles ←
      Linalg.optionalDenseI64Property instrName "static_inner_tiles" attrDict
    | throw s!"{instrName}: requires attribute 'static_inner_tiles'"
  let outerDimsPerm ← Linalg.optionalDenseI64Property instrName "outer_dims_perm" attrDict
  return (innerDimsPos, staticInnerTiles, outerDimsPerm.getD #[])

def LinalgPackProperties.fromAttrDict (attrDict : Std.HashMap ByteArray Attribute) :
    Except String LinalgPackProperties := do
  let instrName := "linalg.pack"
  let (innerDimsPos, staticInnerTiles, outerDimsPerm) ← Linalg.relayoutFromAttrDict instrName
    ["inner_dims_pos", "static_inner_tiles", "outer_dims_perm", "operandSegmentSizes"] attrDict
  let some sizesAttr := attrDict["operandSegmentSizes".toUTF8]?
    | throw s!"{instrName}: requires attribute 'operandSegmentSizes'"
  let .denseArrayAttr sizes := sizesAttr
    | throw s!"{instrName}: expected 'operandSegmentSizes' to be a dense array attribute, \
        but got {sizesAttr}"
  if sizes.elementType ≠ .signless 32 then
    throw s!"{instrName}: expected 'operandSegmentSizes' to be an i32 dense array attribute"
  let #[1, 1, padding, tiles] := sizes.values
    | throw s!"{instrName}: expected 'operandSegmentSizes' to be [1, 1, 0 or 1, 0], \
        but got {sizes.values}"
  if tiles ≠ 0 then
    throw s!"{instrName}: dynamic inner tiles are not supported"
  if padding ≠ 0 ∧ padding ≠ 1 then
    throw s!"{instrName}: expected at most one padding value"
  return { innerDimsPos, staticInnerTiles, outerDimsPerm, hasPaddingValue := padding = 1 }

/-- The shared properties of `linalg.pack` and `linalg.unpack`, as MLIR spells them;
`outer_dims_perm` is omitted when empty. -/
def Linalg.relayoutToAttrDict (innerDimsPos staticInnerTiles outerDimsPerm : Array Int) :
    Std.HashMap ByteArray Attribute := Id.run do
  let mut dict : Std.HashMap ByteArray Attribute := Std.HashMap.emptyWithCapacity 4
  dict := dict.insert "inner_dims_pos".toUTF8
    (.denseArrayAttr { elementType := .signless 64, values := innerDimsPos })
  dict := dict.insert "static_inner_tiles".toUTF8
    (.denseArrayAttr { elementType := .signless 64, values := staticInnerTiles })
  if !outerDimsPerm.isEmpty then
    dict := dict.insert "outer_dims_perm".toUTF8
      (.denseArrayAttr { elementType := .signless 64, values := outerDimsPerm })
  return dict

def LinalgPackProperties.toAttrDict (props : LinalgPackProperties) :
    Std.HashMap ByteArray Attribute :=
  let padding : Int := if props.hasPaddingValue then 1 else 0
  (Linalg.relayoutToAttrDict props.innerDimsPos props.staticInnerTiles props.outerDimsPerm).insert
    "operandSegmentSizes".toUTF8
    (.denseArrayAttr { elementType := .signless 32, values := #[1, 1, padding, 0] })

def LinalgUnpackProperties.fromAttrDict (attrDict : Std.HashMap ByteArray Attribute) :
    Except String LinalgUnpackProperties := do
  let (innerDimsPos, staticInnerTiles, outerDimsPerm) ← Linalg.relayoutFromAttrDict
    "linalg.unpack" ["inner_dims_pos", "static_inner_tiles", "outer_dims_perm"] attrDict
  return { innerDimsPos, staticInnerTiles, outerDimsPerm }

def LinalgUnpackProperties.toAttrDict (props : LinalgUnpackProperties) :
    Std.HashMap ByteArray Attribute :=
  Linalg.relayoutToAttrDict props.innerDimsPos props.staticInnerTiles props.outerDimsPerm

end

end Veir

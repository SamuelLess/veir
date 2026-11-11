module

public import Veir.Dialects.Linalg.OpInfo
public import Veir.Dialects.Linalg.Relayout
public import Veir.Data.Tensor
public import Veir.Dialects.Linalg.Interpreter

public section

/-!
  # Semantics of `linalg.pack` and `linalg.unpack`

  Both operations move the elements of a tensor between the unpacked and the packed layout
  of a `Linalg.Relayout` (see `Veir/Dialects/Linalg/Relayout.lean`), on tensor values stored
  as flat row-major arrays:

  * `Linalg.Relayout.packData` reads, for every packed index `p`, the source at
    `unpackIndex p`, or the padding value if that index is outside the unpacked shape;
  * `Linalg.Relayout.unpackData` reads, for every unpacked index `u`, the source at
    `packIndex u`.

  Shapes and tiles are static, so every element of the result is written and the value of the
  destination operand is not used: it only gives the result its type, as in MLIR.

  The unpacked shape of a pack is the shape of its source, which the result type does not
  determine when the last tile of a dimension is padded. `Linalg.interpretPack` therefore
  takes the types of the operands, and is run by the interpreters that have them
  (`Veir.CTree.interpretRegionOp'`), not by the pure `Veir.interpretOp'`.
  `Linalg.interpretUnpack` only needs the result type, and is run in the same place.
-/

namespace Veir

open Veir.Data

namespace Linalg.Relayout

variable (L : Linalg.Relayout)

/-- Whether a pack with this layout pads: some tile does not divide the dimension it tiles
(upstream's `PackOp::requirePaddingValue` for static shapes). -/
@[expose]
def needsPadding : Bool :=
  (List.range L.numTiles).any fun j => L.unpacked[L.innerPos[j]!]! % L.tiles[j]! != 0

/--
  The elements of the packed tensor, in row-major order, for the elements `src` of the
  unpacked tensor: the packed index `p` holds the element of `src` at `unpackIndex p`, or
  `pad` if that index is outside the unpacked shape.
-/
@[expose]
def packData {α : Type} [Inhabited α] (src : Array α) (pad : α) : Array α :=
  ((Tensor.indices L.packedShape.toList).map fun p =>
    if Tensor.InBounds (L.unpackIndex p.toArray).toList L.unpacked.toList then
      src[Tensor.linearIndex L.unpacked.toList (L.unpackIndex p.toArray).toList]!
    else pad).toArray

/--
  The elements of the unpacked tensor, in row-major order, for the elements `src` of the
  packed tensor: the unpacked index `u` holds the element of `src` at `packIndex u`.
-/
@[expose]
def unpackData {α : Type} [Inhabited α] (src : Array α) : Array α :=
  ((Tensor.indices L.unpacked.toList).map fun u =>
    src[Tensor.linearIndex L.packedShape.toList (L.packIndex u.toArray).toList]!).toArray

end Linalg.Relayout

/--
  The layout of a pack or unpack with the properties `innerDimsPos`, `staticInnerTiles` and
  `outerDimsPerm`, whose unpacked shape is `unpacked`, or `none` if they are inconsistent
  (which the verifier rules out).
-/
@[expose]
def Linalg.Relayout.ofProperties (innerDimsPos staticInnerTiles outerDimsPerm : Array Int)
    (unpacked : Array Nat) : Option Linalg.Relayout :=
  Linalg.Relayout.mk? innerDimsPos staticInnerTiles
    (Linalg.fullOuterPerm outerDimsPerm unpacked.size) unpacked

/-- The tensor type `type`, if it is one. -/
@[expose]
def Linalg.tensorType? (type : TypeAttr) : Option TensorType :=
  match type.val with
  | .tensorType tensor => some tensor
  | _ => none

/--
  Interpret a `linalg.pack` with the properties `props` on the operands `operands` (the
  source, the destination, and the padding value if `props.hasPaddingValue`) of types
  `operandTypes`. Only the type of the source is used. The result is the packed tensor.

  It fails on what the verifier rejects: types and properties that are not a layout whose
  packed shape is the shape of the result, and a pack that needs padding but has no padding
  value. It also fails on a source that is not a tensor value of the shape of its type.
-/
@[expose]
def Linalg.interpretPack (props : LinalgPackProperties) (resultTypes operandTypes : Array TypeAttr)
    (operands : Array RuntimeValue) : Interp (Array RuntimeValue) :=
  match operandTypes[0]?.bind Linalg.tensorType?, resultTypes[0]?.bind Linalg.tensorType?,
    operands[0]? with
  | some source, some dest, some (RuntimeValue.tensor shape elements) =>
    match Linalg.Relayout.ofProperties props.innerDimsPos props.staticInnerTiles
      props.outerDimsPerm source.shape with
    | some layout =>
      if operands.size ≠ (if props.hasPaddingValue then 3 else 2) ∨
          dest.shape ≠ layout.packedShape ∨ shape ≠ source.shape ∨
          elements.size ≠ Tensor.numElems source.shape.toList ∨
          (props.hasPaddingValue = false ∧ layout.needsPadding = true) then .fail none
      else
        let results := #[RuntimeValue.tensor layout.packedShape
          (layout.packData elements (operands[2]?.getD default))]
        if RuntimeValue.ArrayConforms results resultTypes then .ok results else .fail none
    | none => .fail none
  | _, _, _ => .fail none

/--
  Interpret a `linalg.unpack` with the properties `props` on the operands `operands` (the
  source, which is the packed tensor, and the destination). The result is the unpacked tensor,
  whose shape is the shape of the result type, which also determines the shape of the source.

  It fails on what the verifier rejects: a result type and properties that are not a layout,
  and on a source that is not a tensor value of the packed shape.
-/
@[expose]
def Linalg.interpretUnpack (props : LinalgUnpackProperties) (resultTypes : Array TypeAttr)
    (operands : Array RuntimeValue) : Interp (Array RuntimeValue) :=
  match resultTypes[0]?.bind Linalg.tensorType?, operands[0]? with
  | some dest, some (RuntimeValue.tensor shape elements) =>
    match Linalg.Relayout.ofProperties props.innerDimsPos props.staticInnerTiles
      props.outerDimsPerm dest.shape with
    | some layout =>
      if operands.size ≠ 2 ∨ shape ≠ layout.packedShape ∨
          elements.size ≠ Tensor.numElems layout.packedShape.toList then
        .fail none
      else
        let results := #[RuntimeValue.tensor dest.shape (layout.unpackData elements)]
        if RuntimeValue.ArrayConforms results resultTypes then .ok results else .fail none
    | none => .fail none
  | _, _ => .fail none

end Veir

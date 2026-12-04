module

public import Veir.IR.Attribute

namespace Veir

public section

/-!
  # The layout of `linalg.pack` and `linalg.unpack`

  `linalg.pack` turns a tensor of the *unpacked* shape `U` (rank `n`) into a tensor of the
  *packed* shape `P` (rank `n + k`), and `linalg.unpack` turns it back. Both are described by
  the `k` tile sizes `tiles`, the `k` distinct unpacked dimensions `innerPos` that they tile, and
  a permutation `perm` of the `n` outer dimensions (`outer_dims_perm`, the identity if absent).

  The unpacked index `u` is at the packed index `packIndex u`:
  * its outer part is `o[perm[i]]` at position `i < n`, where `o[d] = u[d] / tiles[j]` if
    `d = innerPos[j]` is tiled, and `o[d] = u[d]` otherwise;
  * its inner part is `u[innerPos[j]] % tiles[j]` at position `n + j`.

  So `P[i] = O[perm[i]]` for `i < n` and `P[n + j] = tiles[j]`, where `O[d]` is
  `⌈U[d] / tiles[j]⌉` if `d = innerPos[j]` and `U[d]` otherwise, as in upstream's
  `PackOp::inferPackedShape`. The positions of `P` that no in-range unpacked index reaches are
  the padding of the last, incomplete, tile of a tiled dimension.

  `unpackIndex` is the inverse of `packIndex`: `unpackIndex (packIndex u) = u` for an in-range
  `u`, and `packIndex (unpackIndex p) = p` for an in-range `p`, whose `unpackIndex` may however
  be out of range (padding). See `Veir/Dialects/Linalg/RelayoutLemmas.lean`.

  A `Linalg.Relayout` holds this data with the inverse `inv` of `perm` and the map `tileOf` from
  an unpacked dimension to the tile that tiles it, once `Linalg.Relayout.mk?` has checked that
  they are consistent (`Linalg.Relayout.valid`).
-/

/-- The outer permutation `outer_dims_perm` of a pack or unpack of unpacked rank `rank`: the
identity if it is empty. -/
@[expose]
def Linalg.fullOuterPerm (perm : Array Int) (rank : Nat) : Array Nat :=
  if perm.isEmpty then Array.range rank else perm.map Int.toNat

/-- The layout of a pack or an unpack. See the module documentation. -/
structure Linalg.Relayout where
  /-- The unpacked shape `U`. -/
  unpacked : Array Nat
  /-- The tile sizes. -/
  tiles : Array Nat
  /-- The unpacked dimension tiled by each tile. -/
  innerPos : Array Nat
  /-- The permutation of the outer dimensions. -/
  perm : Array Nat
  /-- The inverse of `perm`. -/
  inv : Array Nat
  /-- The tile that tiles each unpacked dimension, if any. -/
  tileOf : Array (Option Nat)
deriving Inhabited, Repr, DecidableEq

namespace Linalg.Relayout

variable (L : Linalg.Relayout)

/-- The unpacked rank `n`. -/
@[expose]
def rank : Nat := L.unpacked.size

/-- The number of tiles `k`. -/
@[expose]
def numTiles : Nat := L.tiles.size

/-- Whether the layout is consistent: `perm` is a permutation of the `n` outer dimensions with
the inverse `inv`, `innerPos` holds distinct dimensions, `tileOf` maps them to their tile and the
others to `none`, and the tiles are positive. -/
@[expose]
def valid : Bool :=
  L.perm.size == L.rank && L.inv.size == L.rank && L.tileOf.size == L.rank &&
  L.innerPos.size == L.numTiles &&
  (List.range L.rank).all (fun i => decide (L.perm[i]! < L.rank) && L.inv[L.perm[i]!]! == i) &&
  (List.range L.rank).all (fun d => decide (L.inv[d]! < L.rank) && L.perm[L.inv[d]!]! == d) &&
  (List.range L.numTiles).all (fun j =>
    decide (L.innerPos[j]! < L.rank) && L.tileOf[L.innerPos[j]!]! == some j) &&
  (List.range L.rank).all (fun d => match L.tileOf[d]! with
    | some j => decide (j < L.numTiles) && L.innerPos[j]! == d
    | none => true) &&
  (List.range L.numTiles).all (fun j => decide (0 < L.tiles[j]!))

/-- The outer dimension `d` of the index `u`. -/
@[expose]
def outerIdx (u : Array Nat) (d : Nat) : Nat :=
  match L.tileOf[d]! with
  | some j => u[d]! / L.tiles[j]!
  | none => u[d]!

/-- The packed index of the unpacked index `u`. -/
@[expose]
def packIndex (u : Array Nat) : Array Nat :=
  Array.ofFn (n := L.rank + L.numTiles) fun i =>
    if i.val < L.rank then L.outerIdx u L.perm[i.val]!
    else u[L.innerPos[i.val - L.rank]!]! % L.tiles[i.val - L.rank]!

/-- The unpacked index of the packed index `p`, which may be out of range (padding). -/
@[expose]
def unpackIndex (p : Array Nat) : Array Nat :=
  Array.ofFn (n := L.rank) fun d =>
    match L.tileOf[d.val]! with
    | some j => p[L.inv[d.val]!]! * L.tiles[j]! + p[L.rank + j]!
    | none => p[L.inv[d.val]!]!

/-- The outer shape `O` before the permutation: tiled dimensions are divided by their tile,
rounding up. -/
@[expose]
def outerShape : Array Nat :=
  Array.ofFn (n := L.rank) fun d =>
    match L.tileOf[d.val]! with
    | some j => (L.unpacked[d.val]! + L.tiles[j]! - 1) / L.tiles[j]!
    | none => L.unpacked[d.val]!

/-- The packed shape `P`, as upstream's `PackOp::inferPackedShape`. -/
@[expose]
def packedShape : Array Nat :=
  Array.ofFn (n := L.rank + L.numTiles) fun i =>
    if i.val < L.rank then L.outerShape[L.perm[i.val]!]!
    else L.tiles[i.val - L.rank]!

end Linalg.Relayout

/--
  The layout of a pack or unpack with the properties `innerDimsPos`, `staticInnerTiles` and the
  outer permutation `perm` (see `Linalg.fullOuterPerm`), whose unpacked shape is `unpacked`, or
  `none` if they are inconsistent (which the verifier rules out).
-/
@[expose]
def Linalg.Relayout.mk? (innerDimsPos staticInnerTiles : Array Int) (perm : Array Nat)
    (unpacked : Array Nat) : Option Linalg.Relayout :=
  if innerDimsPos.any (· < 0) || staticInnerTiles.any (· < 0) then none else
  let innerPos := innerDimsPos.map Int.toNat
  let L : Linalg.Relayout := {
    unpacked
    tiles := staticInnerTiles.map Int.toNat
    innerPos
    perm
    inv := Array.ofFn (n := unpacked.size) fun d => (perm.findIdx? (· == d.val)).getD 0
    tileOf := Array.ofFn (n := unpacked.size) fun d => innerPos.findIdx? (· == d.val)
  }
  if L.valid then some L else none

end

end Veir

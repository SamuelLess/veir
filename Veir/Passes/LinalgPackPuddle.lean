module

public import Veir.Pass
public import Veir.PatternRewriter.Puddle.Builders
public import Veir.PatternRewriter.Puddle.Execution
public import Veir.PatternRewriter.Puddle.StaticInfo
public import Veir.PatternRewriter.Puddle.CTreeSemantics
public import Veir.PatternRewriter.Puddle.CTreeValidityTactics
public import Veir.Dialects.Linalg.PackLemmas
meta import Veir.PatternRewriter.Puddle.Validity
import all Veir.PatternRewriter.Puddle.Validity
import all Veir.PatternRewriter.Puddle.CTreeValidity
import all Veir.PatternRewriter.Puddle.Definitions
import all Veir.GlobalOpInfo
import all Veir.Dialects.Linalg.OpInfo

/-!
  # `linalg.pack` and `linalg.unpack` rewrites in Puddle

  The round-trip folds of upstream MLIR's `UnPackOp::canonicalize` and `PackOp::canonicalize`
  (`mlir/lib/Dialect/Linalg/IR/LinalgOps.cpp`), for the static shapes and tiles of VeIR:

  * `foldUnpackOfPack`: `unpack(pack(x))` is replaced by `x`;
  * `foldPackOfUnpack`: `pack(unpack(x))` is replaced by `x`;
  * `foldUnpackOfPaddedPack`: `unpack(pack(x, padding))` is replaced by `x`. Upstream does not
    fold a pack with a padding value, although the unpack drops the padding.

  And one of the folds of an unpack into its destination, upstream's
  `unpack(destinationStyleOp(x)) -> unpack(x)`, which needs no guard:

  * `bypassUnpackDestUnpack`, `bypassUnpackDestPack`: the destination of an unpack that is
    the result of an unpack or of a pack is replaced by the destination of that operation.

  The guards are the ones of upstream:

  * the pack has no padding value (except in `foldUnpackOfPaddedPack`);
  * `Linalg.hasSameInnerOuterAttribute`: the same `inner_dims_pos`, and the same
    `outer_dims_perm` or both an identity permutation, absent or not;
  * `Linalg.haveSameTiles`: the same `static_inner_tiles`;
  * for `unpack(pack(x))`, the type of `x` is the type of the destination of the unpack
    (upstream's `packOp.getSourceType() == unPackOp.getDestType()`), and for `pack(unpack(x))`,
    the type of `x` is the type of the destination of the pack
    (`unPackOp.getSourceType() == packOp.getDestType()`). The value handles share a type handle.

  Two guards are not upstream's, and hold in every verified program:

  * the result of the outer operation has the type of its destination, as the pattern gives
    them the same type handle;
  * the static information of the pack gives its source the type that the pattern binds
    (`packSourceIs`). The semantics of a `linalg.pack` depend on the type of its source
    (`Linalg.interpretPack`), which Puddle takes from the static information, universally
    quantified in the semantics. The matcher reads the actual operand types
    (`OperationPtr.staticInfo!`).

  Puddle's CTree semantics interpret the two operations with their models
  (`CTree.opSemantics_pack`, `CTree.opSemantics_unpack`), so validity reduces to
  `Linalg.interpretUnpack_of_pack` and `Linalg.interpretPack_of_unpack`. A source whose model
  fails admits any target.
  Neither operation has a region: the patterns are compiled with `Pattern.compile`, which
  erases the root. The inner operation stays, and is dead if it has no other use.
-/

namespace Veir

public section

open Puddle

/--
  The static information of a `linalg.pack` whose source has type `source`. This always holds
  at runtime, but the static information is universally quantified in the semantics of Puddle.
-/
@[expose]
def packSourceIs (info : OpStaticInfo) (source : TypeAttr) : Bool :=
  info.operandTypes[0]? == some source

/-! ## `unpack(pack(x))` -/

/--
  Replace `unpack(pack(x))` by `x`, when the pack has no padding value and the same layout as
  the unpack, and `x` has the type of the destination of the unpack (see the module
  documentation).
-/
@[expose]
def foldUnpackOfPack : Pattern OpCode :=
  Pattern.Builder
    (do
      let unpackedTy ← MatchProg.type (Attr := TensorType)
      let packedTy ← MatchProg.type (Attr := TensorType)
      let x ← MatchProg.value unpackedTy
      let packDest ← MatchProg.value packedTy
      let pack ← MatchProg.operation (.linalg .pack) #[x, packDest] #[packedTy]
        (fun props => !props.hasPaddingValue)
      -- The destination of the unpack shares the type handle of `x`.
      let unpackDest ← MatchProg.value unpackedTy
      let root ← MatchProg.root (.linalg .unpack) #[pack.res[0]!, unpackDest] #[unpackedTy]
      let info ← MatchProg.staticInfo pack.op
      MatchProg.matchNative (info, unpackedTy, pack.properties, root.properties)
        (fun (info, unpackedTy, pack, unpack) =>
          packSourceIs info unpackedTy && Linalg.hasSameInnerOuterAttribute pack unpack &&
            Linalg.haveSameTiles pack unpack)
      return x)
    pure
    (fun x => x)

/--
  Replace `unpack(pack(x, padding))` by `x`, when the pack has the same layout as the unpack,
  and `x` has the type of the destination of the unpack. Upstream does not fold this case.
-/
@[expose]
def foldUnpackOfPaddedPack : Pattern OpCode :=
  Pattern.Builder
    (do
      let unpackedTy ← MatchProg.type (Attr := TensorType)
      let packedTy ← MatchProg.type (Attr := TensorType)
      let paddingTy ← MatchProg.type (Attr := TypeAttr)
      let x ← MatchProg.value unpackedTy
      let packDest ← MatchProg.value packedTy
      let padding ← MatchProg.value paddingTy
      let pack ← MatchProg.operation (.linalg .pack) #[x, packDest, padding] #[packedTy]
      let unpackDest ← MatchProg.value unpackedTy
      let root ← MatchProg.root (.linalg .unpack) #[pack.res[0]!, unpackDest] #[unpackedTy]
      let info ← MatchProg.staticInfo pack.op
      MatchProg.matchNative (info, unpackedTy, pack.properties, root.properties)
        (fun (info, unpackedTy, pack, unpack) =>
          packSourceIs info unpackedTy && Linalg.hasSameInnerOuterAttribute pack unpack &&
            Linalg.haveSameTiles pack unpack)
      return x)
    pure
    (fun x => x)

example : foldUnpackOfPack.StructurallyWellFormed := by native_decide

example : foldUnpackOfPaddedPack.StructurallyWellFormed := by native_decide

example : foldUnpackOfPack.matcher.ConstrainsRoot := by cbv

example : foldUnpackOfPaddedPack.matcher.ConstrainsRoot := by cbv

/--
  An unpack of a pack of `x` with the same layout returns `x`, in the semantics of Puddle,
  whatever the operands of the pack after its source are: replacing it by `x` is valid.
-/
theorem sim_unpack_of_pack {pack : propertiesOf (.linalg .pack : OpCode)}
    {unpack : propertiesOf (.linalg .unpack : OpCode)} {packInfo unpackInfo : OpStaticInfo}
    {unpackedTy packedTy : TypeAttr} {packOperands : Array RuntimeValue}
    {x packed unpackDest : RuntimeValue} (memory : MemoryState)
    (hinfo : packSourceIs packInfo unpackedTy = true)
    (hattr : Linalg.hasSameInnerOuterAttribute pack unpack = true)
    (htiles : Linalg.haveSameTiles pack unpack = true)
    (hx : packOperands[0]? = some x)
    (hpack : CTree.CanInterpretTo (.linalg .pack) pack packInfo #[packedTy] packOperands
      (.ok #[packed])) :
    _root_.CTree.Sim CTree.Refines
      (_root_.CTree.CTree.ret (#[x], memory, none) : FunctionTree _)
      (CTree.opSemantics (.linalg .unpack) unpack unpackInfo #[unpackedTy] #[packed, unpackDest]
        memory) := by
  rw [CTree.opSemantics_unpack]
  refine CTree.sim_ret_of_model_eq (_root_.CTree.Sim.refl Eq (fun _ => rfl) _) fun b hb => ?_
  obtain ⟨results, hunpack, rfl⟩ := Interp.map_eq_ok.mp hb
  obtain ⟨result, rfl⟩ := Linalg.interpretUnpack_eq_singleton hunpack
  rw [Linalg.interpretUnpack_of_pack hattr htiles (by simpa [packSourceIs] using hinfo) (by simp)
    hx (by simp) (CTree.canInterpretTo_pack.mp hpack) hunpack]

theorem foldUnpackOfPack_valid : CTree.Pattern.Valid foldUnpackOfPack := by
  simp only [foldUnpackOfPack]
  simpPuddleValid
  intro _ _ x _ packDest _ pack packInfo _ _ packed hpack unpackDest _ unpack unpackInfo _ hinfo
    hattr htiles memory
  exact sim_unpack_of_pack memory hinfo hattr htiles (by simp) hpack

theorem foldUnpackOfPaddedPack_valid : CTree.Pattern.Valid foldUnpackOfPaddedPack := by
  simp only [foldUnpackOfPaddedPack]
  simpPuddleValid
  intro _ _ _ x _ packDest _ padding _ pack packInfo _ packed hpack unpackDest _ unpack unpackInfo
    _ hinfo hattr htiles memory
  exact sim_unpack_of_pack memory hinfo hattr htiles (by simp) hpack

/-! ## `pack(unpack(x))` -/

/--
  Replace `pack(unpack(x))` by `x`, when the pack has no padding value and the same layout as
  the unpack, and `x` has the type of the destination of the pack (see the module
  documentation).
-/
@[expose]
def foldPackOfUnpack : Pattern OpCode :=
  Pattern.Builder
    (do
      let packedTy ← MatchProg.type (Attr := TensorType)
      let unpackedTy ← MatchProg.type (Attr := TensorType)
      let x ← MatchProg.value packedTy
      let unpackDest ← MatchProg.value unpackedTy
      let unpack ← MatchProg.operation (.linalg .unpack) #[x, unpackDest] #[unpackedTy]
      -- The destination of the pack shares the type handle of `x`.
      let packDest ← MatchProg.value packedTy
      let root ← MatchProg.root (.linalg .pack) #[unpack.res[0]!, packDest] #[packedTy]
        (fun props => !props.hasPaddingValue)
      let info ← MatchProg.staticInfo root.op
      MatchProg.matchNative (info, unpackedTy, root.properties, unpack.properties)
        (fun (info, unpackedTy, pack, unpack) =>
          packSourceIs info unpackedTy && Linalg.hasSameInnerOuterAttribute pack unpack &&
            Linalg.haveSameTiles pack unpack)
      return x)
    pure
    (fun x => x)

example : foldPackOfUnpack.StructurallyWellFormed := by native_decide

example : foldPackOfUnpack.matcher.ConstrainsRoot := by cbv

/--
  A pack without a padding value of an unpack of `x` with the same layout returns `x`, in the
  semantics of Puddle: replacing it by `x` is valid.
-/
theorem sim_pack_of_unpack {pack : propertiesOf (.linalg .pack : OpCode)}
    {unpack : propertiesOf (.linalg .unpack : OpCode)} {packInfo unpackInfo : OpStaticInfo}
    {unpackedTy packedTy : TypeAttr} {x unpacked unpackDest packDest : RuntimeValue}
    (memory : MemoryState) (hpad : pack.hasPaddingValue = false)
    (hinfo : packSourceIs packInfo unpackedTy = true)
    (hattr : Linalg.hasSameInnerOuterAttribute pack unpack = true)
    (htiles : Linalg.haveSameTiles pack unpack = true)
    (hunpack : CTree.CanInterpretTo (.linalg .unpack) unpack unpackInfo #[unpackedTy]
      #[x, unpackDest] (.ok #[unpacked])) :
    _root_.CTree.Sim CTree.Refines
      (_root_.CTree.CTree.ret (#[x], memory, none) : FunctionTree _)
      (CTree.opSemantics (.linalg .pack) pack packInfo #[packedTy] #[unpacked, packDest]
        memory) := by
  rw [CTree.opSemantics_pack]
  refine CTree.sim_ret_of_model_eq (_root_.CTree.Sim.refl Eq (fun _ => rfl) _) fun b hb => ?_
  obtain ⟨results, hpack, rfl⟩ := Interp.map_eq_ok.mp hb
  obtain ⟨result, rfl⟩ := Linalg.interpretPack_eq_singleton hpack
  rw [Linalg.interpretPack_of_unpack (x := x) hattr htiles hpad (by simpa [packSourceIs] using hinfo)
    (by simp) (by simp) (by simp) (CTree.canInterpretTo_unpack.mp hunpack) hpack]

theorem foldPackOfUnpack_valid : CTree.Pattern.Valid foldPackOfUnpack := by
  simp only [foldPackOfUnpack]
  simpPuddleValid
  intro _ _ x _ unpackDest _ unpack unpackInfo _ unpacked hunpack packDest _ pack packInfo hpad _
    hinfo hattr htiles memory
  exact sim_pack_of_unpack memory hpad hinfo hattr htiles hunpack

/-! ## The destination of an unpack -/

/--
  Replace `unpack(x into unpack(y into d))` by `unpack(x into d)`: an unpack does not read its
  destination. This is upstream's `unpack(destinationStyleOp(x)) -> unpack(x)`, for a
  destination produced by a `linalg.unpack`.
-/
@[expose]
def bypassUnpackDestUnpack : Pattern OpCode :=
  Pattern.Builder
    (do
      let packedTy ← MatchProg.type (Attr := TensorType)
      let innerPackedTy ← MatchProg.type (Attr := TensorType)
      let unpackedTy ← MatchProg.type (Attr := TensorType)
      let y ← MatchProg.value innerPackedTy
      let dest ← MatchProg.value unpackedTy
      let inner ← MatchProg.operation (.linalg .unpack) #[y, dest] #[unpackedTy]
      let x ← MatchProg.value packedTy
      let root ← MatchProg.root (.linalg .unpack) #[x, inner.res[0]!] #[unpackedTy]
      return (x, dest, unpackedTy, root.properties))
    (fun (x, dest, unpackedTy, props) =>
      CreateProg.operation (.linalg .unpack) #[x, dest] #[unpackedTy] (.inr props))
    (fun op => op)

example : bypassUnpackDestUnpack.StructurallyWellFormed := by native_decide

example : bypassUnpackDestUnpack.matcher.ConstrainsRoot := by cbv

/--
  An unpack into `dest` has the behaviors of an unpack of the same source into `dest'`: it does
  not read its destination.
-/
theorem sim_unpack_dest {unpack : propertiesOf (.linalg .unpack : OpCode)}
    {info info' : OpStaticInfo} {unpackedTy : TypeAttr} {x dest dest' : RuntimeValue}
    (memory : MemoryState) :
    _root_.CTree.Sim CTree.Refines
      (_root_.CTree.bind (CTree.opSemantics (.linalg .unpack) unpack info #[unpackedTy] #[x, dest]
          memory)
        fun r => (_root_.CTree.CTree.ret (#[r.1[0]!], r.2.1, none) : FunctionTree _))
      (CTree.opSemantics (.linalg .unpack) unpack info' #[unpackedTy] #[x, dest'] memory) := by
  rw [CTree.opSemantics_unpack, CTree.opSemantics_unpack,
    Linalg.interpretUnpack_dest unpack _ x dest dest']
  refine CTree.sim_of_models (CTree.sim_bind_ret_first (_root_.CTree.Sim.refl Eq (fun _ => rfl) _))
    (_root_.CTree.Sim.refl Eq (fun _ => rfl) _) fun b hb => ?_
  obtain ⟨results, hm, rfl⟩ := Interp.map_eq_ok.mp hb
  obtain ⟨result, rfl⟩ := Linalg.interpretUnpack_eq_singleton hm
  exact ⟨_, by simp [hm, Interp.map], OperationResult.isRefinedBy_refl _⟩

theorem bypassUnpackDestUnpack_valid : CTree.Pattern.Valid bypassUnpackDestUnpack := by
  simp only [bypassUnpackDestUnpack]
  simpPuddleValid
  intro _ _ _ y _ dest _ inner innerInfo _ unpacked _ x _ unpack unpackInfo _ memory
  exact sim_unpack_dest memory

/--
  Replace `unpack(x into pack(y into d))` by `unpack(x into d)`: the same for a destination
  produced by a `linalg.pack` without a padding value.
-/
@[expose]
def bypassUnpackDestPack : Pattern OpCode :=
  Pattern.Builder
    (do
      let packedTy ← MatchProg.type (Attr := TensorType)
      let innerSourceTy ← MatchProg.type (Attr := TensorType)
      let unpackedTy ← MatchProg.type (Attr := TensorType)
      let y ← MatchProg.value innerSourceTy
      let dest ← MatchProg.value unpackedTy
      let inner ← MatchProg.operation (.linalg .pack) #[y, dest] #[unpackedTy]
      let x ← MatchProg.value packedTy
      let root ← MatchProg.root (.linalg .unpack) #[x, inner.res[0]!] #[unpackedTy]
      return (x, dest, unpackedTy, root.properties))
    (fun (x, dest, unpackedTy, props) =>
      CreateProg.operation (.linalg .unpack) #[x, dest] #[unpackedTy] (.inr props))
    (fun op => op)

example : bypassUnpackDestPack.StructurallyWellFormed := by native_decide

example : bypassUnpackDestPack.matcher.ConstrainsRoot := by cbv

theorem bypassUnpackDestPack_valid : CTree.Pattern.Valid bypassUnpackDestPack := by
  simp only [bypassUnpackDestPack]
  simpPuddleValid
  intro _ _ _ y _ dest _ inner innerInfo _ packed _ x _ unpack unpackInfo _ memory
  exact sim_unpack_dest memory

end

end Veir

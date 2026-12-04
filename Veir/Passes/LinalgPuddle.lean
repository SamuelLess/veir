module

public import Veir.Pass
public import Veir.PatternRewriter.Puddle.Execution
public import Veir.Passes.LinalgPackPuddle

/-!
  # `linalg` rewrites in Puddle

  The pass `linalg-puddle` applies the verified `linalg` rewrites written in Puddle, greedily:

  * the folds of `linalg.pack` and `linalg.unpack` (`Veir/Passes/LinalgPackPuddle.lean`).
-/

namespace Veir

public section

open Puddle

/-! ## The pass -/

/--
  The folds of `linalg.pack` and `linalg.unpack` (`Veir/Passes/LinalgPackPuddle.lean`): the
  round trips, see `foldUnpackOfPack_valid`, `foldUnpackOfPaddedPack_valid` and
  `foldPackOfUnpack_valid`, and the destination of an unpack, see
  `bypassUnpackDestUnpack_valid` and `bypassUnpackDestPack_valid`.
  Their roots have no regions, and are erased.
-/
private def foldPackUnpackCompiled : Array (CompiledPattern OpCode) :=
  #[foldUnpackOfPack, foldUnpackOfPaddedPack, foldPackOfUnpack, bypassUnpackDestUnpack,
    bypassUnpackDestPack].map (·.compile)

def LinalgPuddlePass.impl (_ : PassOptions) (ctx : WfIRContext OpCode)
    (op : OperationPtr) (_ : op.InBounds ctx.raw) :
    ExceptT String IO (WfIRContext OpCode) := do
  let pattern := RewritePattern.GreedyRewritePattern (foldPackUnpackCompiled.map (·.run))
  let some ctx := RewritePattern.applyInContext pattern ctx op
    | throw "Error while applying linalg Puddle patterns"
  return ctx

/-- Verified `linalg` rewrites written in Puddle. -/
public def LinalgPuddlePass : Pass OpCode :=
  { name := "linalg-puddle"
    description := "Apply linalg rewrites written in Puddle: fold linalg.unpack of linalg.pack \
      and linalg.pack of linalg.unpack, and bypass the destination of a linalg.unpack."
    run := LinalgPuddlePass.impl }

end

end Veir

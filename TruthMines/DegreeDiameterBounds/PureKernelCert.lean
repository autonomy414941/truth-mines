import TruthMines.Core.Verification.PureKernelStreamEngine
import TruthMines.Core.Verification.PureKernelGraphCert

set_option autoImplicit false
set_option Elab.async false

/-!
# Pure-Kernel Radix-Tree and Coprime-Product Certificate Evaluator Re-Exports

Re-exports the zero-Mathlib pure-`Init` radix-tree (`TruthMines.Core.Verification.PureKernelStreamEngine`) and
simple-graph degree/diameter certificate primitives (`TruthMines.Core.PureKernelGraphCert`) for the
`TruthMines.DegreeDiameterBounds` witness modules (`WitnessDeg19Diam3`, `WitnessDeg20Diam3`).
-/

namespace TruthMines.DegreeDiameterBounds

export TruthMines.PureKernelStream (
  forceNatK forceNatK_eq listLen natLt memSorted
  PTree ptreeLookupFast splitEO strictListNat strictPTreeList strictPTreeNat
)

namespace PTree
export TruthMines.PureKernelStream.PTree (empty leaf node lookup ofList mapFalse markTrue)
end PTree

export TruthMines.PureKernelGraph (
  rawAdj rawAdjFast checkNeighborsFast checkAllAdjFast verifyAdjSliceFast
  primes2909 prodList checkCoprimeSeq verifyWeightsListFast verifyWeightsFast
  mulLookupsFast buildMulStepFast iterateMulStepsFast checkFinalMulFast checkB3MulFast
  verifyDiamMulSliceWithWeightsFast verifyDiamMulSliceFast verifyDiam3MulSliceFast
)

end TruthMines.DegreeDiameterBounds

import TruthMines.RealGrothendieckConstant.OuterHermiteTransitionSymChecker

/-!
# Outer Hermite Recurrence Conjugate-Symmetry and Headroom Pure-Kernel Certificate (`0 ≤ k ≤ 2942`)

Aggregates the fundamental-, low-degree-, and transition-band conjugate-symmetry certificates and
certifies the remaining high-degree band (`2207 ≤ k ≤ 2942`).
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

theorem outerSymHighDegreeBase_ok : runSymSlice 184 2207 outerCheckpointState2207 = true := by decide +kernel
theorem outerSymHighDegreeLowerMid_ok : runSymSlice 184 2391 outerCheckpointState2391 = true := by decide +kernel
theorem outerSymHighDegreeUpperMid_ok : runSymSlice 184 2575 outerCheckpointState2575 = true := by decide +kernel
theorem outerSymHighDegreeFinal_ok : runSymSlice 184 2759 outerCheckpointState2759 = true := by decide +kernel

end TruthMines.RealGrothendieckConstant

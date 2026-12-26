module

public import TruthMines.Results.EuclideanRamseySimplices.GolayChecker

/-!
# Zero-Mathlib Pure-Kernel Weight & Table Certificates for `𝒢₂₄`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

theorem golay_weights_0_2048_valid : checkGolayRange 0 2048 = true := by decide +kernel
theorem golay_weights_2048_4096_valid : checkGolayRange 2048 2048 = true := by decide +kernel
theorem golay_all_ones_4095_valid : checkAllTrue24 4095 24 = true := by decide +kernel
theorem golay_octads_759_valid : checkOctadTable759 = true := by decide +kernel
theorem golay_pairs_276_valid : checkPairsTable276 = true := by decide +kernel

end TruthMines.Results.EuclideanRamseySimplices

end

import TruthMines.TutteFiveFlowUnitVectors.SphereConfigData

/-!
# Witness Zero-Sum Flow Verification on `X_238` (`SphereConfigWitnessOpeningCert`)

Pure-kernel (`decide +kernel`) verification of the nowhere-zero mod-`6` and integer `7`-flow
witnesses on `X_238`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowUnitVectors

theorem witnesses_outer_alpha : checkOuterSlice 0 27 = true := by
  decide +kernel
theorem witnesses_outer_beta : checkOuterSlice 27 27 = true := by
  decide +kernel
theorem witnesses_outer_gamma : checkOuterSlice 54 27 = true := by
  decide +kernel

end TruthMines.TutteFiveFlowUnitVectors

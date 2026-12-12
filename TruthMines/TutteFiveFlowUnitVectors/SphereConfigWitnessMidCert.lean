import TruthMines.TutteFiveFlowUnitVectors.SphereConfigData

/-!
# Witness Zero-Sum Flow Verification on `X_238` (`SphereConfigWitnessMidCert`)

Pure-kernel (`decide +kernel`) verification of the nowhere-zero mod-`6` and integer `7`-flow
witnesses on `X_238`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowUnitVectors

theorem witnesses_outer_delta : checkOuterSlice 81 27 = true := by
  decide +kernel
theorem witnesses_outer_epsilon : checkOuterSlice 108 27 = true := by
  decide +kernel
theorem witnesses_outer_zeta : checkOuterSlice 135 27 = true := by
  decide +kernel

end TruthMines.TutteFiveFlowUnitVectors

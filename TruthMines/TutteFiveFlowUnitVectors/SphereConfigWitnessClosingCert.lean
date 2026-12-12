import TruthMines.TutteFiveFlowUnitVectors.SphereConfigData

/-!
# Witness Zero-Sum Flow Verification on `X_238` (`SphereConfigWitnessClosingCert`)

Pure-kernel (`decide +kernel`) verification of the nowhere-zero mod-`6` and integer `7`-flow
witnesses on `X_238` for outer signed-entry indices `219 .. 237`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowUnitVectors

theorem witnesses_outer_kappa : checkOuterSlice 219 10 = true := by
  decide +kernel

theorem witnesses_outer_lambda : checkOuterSlice 229 9 = true := by
  decide +kernel

end TruthMines.TutteFiveFlowUnitVectors

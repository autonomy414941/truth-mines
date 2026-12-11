import TruthMines.TutteFiveFlowUnitVectors.SphereConfigData

/-!
# Witness Zero-Sum Flow Verification on `X_238` (`SphereConfigWitnessLateCert`)

Pure-kernel (`decide +kernel`) verification of the nowhere-zero mod-`6` and integer `7`-flow
witnesses on `X_238` for outer signed-entry indices `162 .. 199`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowUnitVectors

theorem witnesses_outer_eta : checkOuterSlice 162 19 = true := by
  decide +kernel

theorem witnesses_outer_theta : checkOuterSlice 181 19 = true := by
  decide +kernel

end TruthMines.TutteFiveFlowUnitVectors

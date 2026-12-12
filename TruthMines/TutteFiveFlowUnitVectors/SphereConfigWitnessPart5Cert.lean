import TruthMines.TutteFiveFlowUnitVectors.SphereConfigData

/-!
# Witness Zero-Sum Flow Verification on `X_238` (`SphereConfigWitnessPart5Cert`)

Pure-kernel (`decide +kernel`) verification of the nowhere-zero mod-`6` and integer `7`-flow
witnesses on `X_238` for outer signed-entry indices `219 .. 237`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowUnitVectors

theorem witnesses_outer_10 : checkOuterSlice 219 10 = true := by
  decide +kernel

theorem witnesses_outer_11 : checkOuterSlice 229 9 = true := by
  decide +kernel

end TruthMines.TutteFiveFlowUnitVectors

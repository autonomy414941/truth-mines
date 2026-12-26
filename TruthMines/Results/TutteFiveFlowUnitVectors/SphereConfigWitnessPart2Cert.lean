module

public import TruthMines.Results.TutteFiveFlowUnitVectors.SphereConfigData

/-!
# Witness Zero-Sum Flow Verification on `X_238` (`SphereConfigWitnessPart2Cert`)

Pure-kernel (`decide +kernel`) verification of the nowhere-zero mod-`6` and integer `7`-flow
witnesses on `X_238` for outer signed-entry indices `81 .. 161`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowUnitVectors

theorem witnesses_outer_4 : checkOuterSlice 81 27 = true := by
  decide +kernel
theorem witnesses_outer_5 : checkOuterSlice 108 27 = true := by
  decide +kernel
theorem witnesses_outer_6 : checkOuterSlice 135 27 = true := by
  decide +kernel

end TruthMines.Results.TutteFiveFlowUnitVectors

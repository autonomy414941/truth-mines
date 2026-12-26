module

public import TruthMines.Results.TutteFiveFlowUnitVectors.SphereConfigData

/-!
# Witness Zero-Sum Flow Verification on `X_238` (`SphereConfigWitnessPart1Cert`)

Pure-kernel (`decide +kernel`) verification of the nowhere-zero mod-`6` and integer `7`-flow
witnesses on `X_238` for outer signed-entry indices `0 .. 80`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowUnitVectors

theorem witnesses_outer_1 : checkOuterSlice 0 27 = true := by
  decide +kernel
theorem witnesses_outer_2 : checkOuterSlice 27 27 = true := by
  decide +kernel
theorem witnesses_outer_3 : checkOuterSlice 54 27 = true := by
  decide +kernel

end TruthMines.Results.TutteFiveFlowUnitVectors

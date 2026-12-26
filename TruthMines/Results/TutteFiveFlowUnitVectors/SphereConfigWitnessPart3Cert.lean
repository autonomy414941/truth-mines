module

public import TruthMines.Results.TutteFiveFlowUnitVectors.SphereConfigData

/-!
# Witness Zero-Sum Flow Verification on `X_238` (`SphereConfigWitnessPart3Cert`)

Pure-kernel (`decide +kernel`) verification of the nowhere-zero mod-`6` and integer `7`-flow
witnesses on `X_238` for outer signed-entry indices `162 .. 199`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowUnitVectors

theorem witnesses_outer_7 : checkOuterSlice 162 19 = true := by
  decide +kernel

theorem witnesses_outer_8 : checkOuterSlice 181 19 = true := by
  decide +kernel

end TruthMines.Results.TutteFiveFlowUnitVectors

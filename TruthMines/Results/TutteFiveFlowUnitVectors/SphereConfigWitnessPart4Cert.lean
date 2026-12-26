module

public import TruthMines.Results.TutteFiveFlowUnitVectors.SphereConfigData

/-!
# Witness Zero-Sum Flow Verification on `X_238` (`SphereConfigWitnessPart4Cert`)

Pure-kernel (`decide +kernel`) verification of the nowhere-zero mod-`6` and integer `7`-flow
witnesses on `X_238` for outer signed-entry indices `200 .. 218`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowUnitVectors

theorem witnesses_outer_9 : checkOuterSlice 200 19 = true := by
  decide +kernel

end TruthMines.Results.TutteFiveFlowUnitVectors

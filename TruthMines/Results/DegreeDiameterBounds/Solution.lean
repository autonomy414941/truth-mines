module

public import TruthMines.Results.DegreeDiameterBounds.Statement
import TruthMines.Results.DegreeDiameterBounds.DiameterThreeCertificate
import TruthMines.Results.DegreeDiameterBounds.WitnessDeg19Diam3
import TruthMines.Results.DegreeDiameterBounds.WitnessDeg20Diam3

/-!
# Proofs for Degree-Diameter Problem Lower Bounds at Diameter 3 (`N(19, 3)` and `N(20, 3)`)
-/

namespace TruthMines.Results.DegreeDiameterBounds

/-- Pure-kernel machine-checked lower bound `N(19, 3) ≥ 2,828`. -/
public theorem degreeDiameter_19_3_ge_2828 : Claim.degreeDiameter_19_3_ge_2828 :=
  degreeDiameterLowerBound_of_twoSlices 12 19 2828 1414 adjDeg19Diam3
    adjDeg19Diam3_len (by omega)
    adjDeg19Diam3_adjSlice1 adjDeg19Diam3_adjSlice2
    adjDeg19Diam3_weights
    adjDeg19Diam3_b3Slice1 adjDeg19Diam3_b3Slice2

/-- Pure-kernel machine-checked proof of `N(19, 3) ≥ 2,828`. -/
public theorem degreeDiameterBound19_3_proved : Claim.degreeDiameterBound19_3_proved :=
  degreeDiameter_19_3_ge_2828

/-- Pure-kernel machine-checked lower bound `N(20, 3) ≥ 2,909`. -/
public theorem degreeDiameter_20_3_ge_2909 : Claim.degreeDiameter_20_3_ge_2909 :=
  degreeDiameterLowerBound_of_twoSlices 12 20 2909 1455 adjDeg20Diam3
    adjDeg20Diam3_len (by omega)
    adjDeg20Diam3_adjSlice1 adjDeg20Diam3_adjSlice2
    adjDeg20Diam3_weights
    adjDeg20Diam3_b3Slice1 adjDeg20Diam3_b3Slice2

/-- Pure-kernel machine-checked proof of `N(20, 3) ≥ 2,909`. -/
public theorem degreeDiameterBound20_3_proved : Claim.degreeDiameterBound20_3_proved :=
  degreeDiameter_20_3_ge_2909

end TruthMines.Results.DegreeDiameterBounds

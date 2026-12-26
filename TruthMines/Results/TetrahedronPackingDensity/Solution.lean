module

public import TruthMines.Results.TetrahedronPackingDensity.Statement
import TruthMines.Results.TetrahedronPackingDensity.LocalUncoveredBound
import TruthMines.Results.TetrahedronPackingDensity.GlobalPackingDensity

/-!
# Proofs for Regular Tetrahedron Packing Density in `ℝ³`
-/

set_option autoImplicit false

namespace TruthMines.Results.TetrahedronPackingDensity

public theorem regularTetrahedronUniformUpperBallPackingDensityBound_proved :
    Claim.regularTetrahedronUniformUpperBallPackingDensityBound_proved :=
  fun _ _ _ ha hpack => uniformUpperBallPackingDensity_le ha hpack

public theorem regularTetrahedronUniformUpperCubePackingDensityBound_proved :
    Claim.regularTetrahedronUniformUpperCubePackingDensityBound_proved :=
  fun _ _ _ ha hpack => uniformUpperCubePackingDensity_le ha hpack

public theorem regularTetrahedronLocalEdgeBallVoidBound_proved :
    Claim.regularTetrahedronLocalEdgeBallVoidBound_proved :=
  fun _ K => K.localVoidFraction_le_uncoveredFraction

end TruthMines.Results.TetrahedronPackingDensity

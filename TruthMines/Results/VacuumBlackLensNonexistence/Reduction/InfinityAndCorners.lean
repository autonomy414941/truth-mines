module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.SpatialInfinity
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.SmoothCorners
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.LapseBounded
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.NondegenerateHorizon

/-!
# Seam C3: Spatial Infinity Asymptotics, Smooth Corners, Local Lapse & Nondegenerate Horizon

Unconditionally constructs `InfinityAndCornersData S c1 c2` from any
`(S : SmoothVacuumBlackHoleExterior)`, `(c1 : OrbitManifoldData S)`, and
`(c2 : GlobalWeylMapData S c1)`, discharging all 12 Seam C3 fields:
* `flat` and `lapseFar` (`SpatialInfinity.spatial_infinity_asymptotics`);
* `fixed`, `outer`, `first`, `next`, and `away_currentBound` (`SmoothCorners`);
* `lapseBounded` (`LapseBounded.lapseBounded_of_data`);
* `nondeg_segment`, `nondeg_midCont`, `nondeg_midAngPos`, and `nondeg_currentBound`
  (`NondegenerateHorizon`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction

open TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners

/-- Unconditional construction of the Seam C3 package `InfinityAndCornersData S c1 c2`. -/
theorem infinityAndCornersData_exists (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) :
    Nonempty (InfinityAndCornersData S c1 c2) := by
  have hinf := spatial_infinity_asymptotics S c1 c2
  exact ⟨{
    flat := hinf.1
    fixed := smooth_corners_fixed S c1 c2
    outer := smooth_corners_outer S c1 c2
    first := smooth_corners_first S c1 c2
    next := smooth_corners_next S c1 c2
    lapseBounded := lapseBounded_of_data S c1 c2
    lapseFar := hinf.2
    away_currentBound := away_currentBound_of_data S c1 c2
    nondeg_segment := nondeg_segment_of_data S c1 c2
    nondeg_midCont := nondeg_midCont_of_data S c1 c2
    nondeg_midAngPos := nondeg_midAngPos_of_data S c1 c2
    nondeg_currentBound := nondeg_currentBound_of_data S c1 c2 }⟩

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction

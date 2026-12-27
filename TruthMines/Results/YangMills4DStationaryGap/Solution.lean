/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.Statement
import TruthMines.Results.YangMills4DStationaryGap.CenterFlipWitness
import TruthMines.Results.YangMills4DStationaryGap.VacuumIsolation
import TruthMines.Results.YangMills4DStationaryGap.TwoPiSqFloor
import TruthMines.Results.YangMills4DStationaryGap.StationaryMinimum

/-!
# Solution: `2 π²` Small-Curvature Asymptotic Lower Bound, Quantitative Small-Defect Isolation, and Minimal Stationary Attainment for 4D `SU(2)` Lattice Yang–Mills on `ℤ⁴`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

public theorem smallCurvatureStationaryActionGapSU2 :
    Claim.smallCurvatureStationaryActionGapSU2 :=
  ⟨exists_stationary_not_pureGauge_action_twelve,
   small_curvature_vacuum_isolation_twelve_pi_sq_div_eleven,
   small_curvature_stationary_action_floor_two_pi_sq,
   global_stationary_action_gap_su2,
   exists_minimal_stationary_not_pureGauge_su2⟩

end TruthMines.Results.YangMills4DStationaryGap

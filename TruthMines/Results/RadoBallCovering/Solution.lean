module

public import TruthMines.Results.RadoBallCovering.Statement
import TruthMines.Results.RadoBallCovering.Defs
import TruthMines.Results.RadoBallCovering.MainBound
import TruthMines.Results.RadoBallCovering.NeighborDilation

/-!
# Solutions for Radó's Covering Problem on 3D and Higher-Dimensional Euclidean Balls
-/

set_option autoImplicit false

namespace TruthMines.Results.RadoBallCovering

public theorem radoUnitBalls3DBeatsFCC : Claim.radoUnitBalls3DBeatsFCC :=
  ⟨9661 / 100000, fcc_bound_lt_9661_100000, unitBallCoveringRatio_3_9661_100000⟩

public theorem radoUnitBalls3DSymbolicBound : Claim.radoUnitBalls3DSymbolicBound :=
  unitBallCoveringRatio_3_symbolic

public theorem radoUnitBalls3D9661Div100000 : Claim.radoUnitBalls3D9661Div100000 :=
  unitBallCoveringRatio_3_9661_100000

public theorem ballCoveringRatio_reflected : Claim.ballCoveringRatio_reflected :=
  fun d _ => ballCoveringRatio_reflected_proof d

public theorem reflected_le_radoUnitBallConstant : Claim.reflected_le_radoUnitBallConstant :=
  fun d _ => reflected_le_radoUnitBallConstant_proof d

public theorem eventually_ballCoveringRatio : Claim.eventually_ballCoveringRatio :=
  fun hb => eventually_ballCoveringRatio_proof hb

public theorem two_neighbor_bound_lt_reflected : Claim.two_neighbor_bound_lt_reflected :=
  fun hd => two_neighbor_bound_lt_reflected_proof hd

public theorem eventually_neighborDilation_ge_sqrt_seven :
    Claim.eventually_neighborDilation_ge_sqrt_seven :=
  fun hb hbase => eventually_neighborDilation_ge_sqrt_seven_proof hb hbase

public theorem eventually_neighborDilation_gt_reflected :
    Claim.eventually_neighborDilation_gt_reflected :=
  eventually_neighborDilation_gt_reflected_proof

end TruthMines.Results.RadoBallCovering

module

public import TruthMines.Core.Geometry.RadoBallCovering
public import TruthMines.Core.Geometry.QuaternionRotation
public import TruthMines.Results.RadoBallCovering.Statement

/-!
# General-Dimension Definitions and Basic Bounds for Radó's Covering Problem on Unit Balls

Re-exports the general-dimension Radó unit-ball covering predicates and bounds from
`TruthMines.Core.RadoBallCovering` together with the 3D and 4D closed-ball volume formulas from
`TruthMines.Core.QuaternionRotation`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RadoBallCovering

export TruthMines.Core.Geometry.RadoCovering (
  UnitBallCoveringRatio radoUnitBallConstant unitBallCoveringRatio_mono
  disjoint_closedBall_iff disjoint_closedBall_one_iff
  volume_closedBall_eq_pow_mul volume_closedBall_one_pos volume_closedBall_one_ne_top
  volume_unionClosedBalls_pairwiseDisjoint
  unitBallCoveringRatio_le_inv_two_pow bddAbove_unitBallCoveringRatio
  radoUnitBallConstant_le_inv_two_pow le_radoUnitBallConstant
  unitBallCoveringRatio_closedBalls_of_pos unitBallCoveringRatio_openBalls_of_pos
)

export TruthMines.Core.Geometry.QuaternionRotation (
  volume_closedBall_three volume_closedBall_three_one
  volume_closedBall_four volume_closedBall_four_one
)

end TruthMines.Results.RadoBallCovering

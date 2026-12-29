module

public import TruthMines.Results.TuranPowerSum.Statement
import TruthMines.Results.TuranPowerSum.MainTheorem

/-!
# Proofs for Turán's Pure Power-Sum Constants (`R_n ≥ 101 / 200` and `C_42 ≥ 101 / 200`)
-/

set_option autoImplicit false

namespace TruthMines.Results.TuranPowerSum

public theorem maxPowerSum_gt_101_200 : Claim.maxPowerSum_gt_101_200 :=
  fun hn z hz0 => TruthMines.TuranPowerSum.maxPowerSum_gt_101_200 hn z hz0

public theorem maxPowerSum_gt_101_200_of_maxCoordNorm :
    Claim.maxPowerSum_gt_101_200_of_maxCoordNorm :=
  fun hn z hz => TruthMines.TuranPowerSum.maxPowerSum_gt_101_200_of_maxCoordNorm hn z hz

public theorem turanR_ge_101_200 : Claim.turanR_ge_101_200 :=
  TruthMines.TuranPowerSum.turanR_ge_101_200

public theorem turanR_le_one : Claim.turanR_le_one :=
  TruthMines.TuranPowerSum.turanR_le_one

public theorem turanC42_ge_101_200 : Claim.turanC42_ge_101_200 :=
  TruthMines.TuranPowerSum.turanC42_ge_101_200

public theorem turanC42_le_one : Claim.turanC42_le_one :=
  TruthMines.TuranPowerSum.turanC42_le_one

end TruthMines.Results.TuranPowerSum

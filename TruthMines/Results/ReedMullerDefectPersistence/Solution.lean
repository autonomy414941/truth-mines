/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ReedMullerDefectPersistence.Statement
import TruthMines.Results.ReedMullerDefectPersistence.TwoDefectPersistence

/-!
# Proof Entrypoint for `TruthMines.Results.ReedMullerDefectPersistence`

Exports tactic-free proof witnesses in exact 1-to-1 bijection with the claims declared in
`Statement.lean`:
- `rankSixQuadraticTwoDefectPersistence : Claim.rankSixQuadraticTwoDefectPersistence`
- `degreeThreeBinaryFieldMultiplicationComplexitySix :
    Claim.degreeThreeBinaryFieldMultiplicationComplexitySix`
-/

@[expose] public section

namespace TruthMines.Results.ReedMullerDefectPersistence

theorem rankSixQuadraticTwoDefectPersistence :
    Claim.rankSixQuadraticTwoDefectPersistence :=
  rank_six_quadratic_two_defect_persistence_holds

theorem degreeThreeBinaryFieldMultiplicationComplexitySix :
    Claim.degreeThreeBinaryFieldMultiplicationComplexitySix :=
  degree_three_binary_field_multiplication_complexity_six_holds

end TruthMines.Results.ReedMullerDefectPersistence

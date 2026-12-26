/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ReedMullerDefectPersistence.Statement
import TruthMines.Results.ReedMullerDefectPersistence.MonomialBifurcation
import TruthMines.Results.ReedMullerDefectPersistence.TwoDefectPersistence

/-!
# Proof Entrypoint for `TruthMines.Results.ReedMullerDefectPersistence`

Exports tactic-free proof witnesses in exact 1-to-1 bijection with the claims declared in
`Statement.lean`:
- `rankFourAndSixQuadraticDefectPersistence : Claim.rankFourAndSixQuadraticDefectPersistence`
- `finiteFieldMultiplicationDefectPersistence : Claim.finiteFieldMultiplicationDefectPersistence`
- `gatedMonomialBifurcationAndPolymonomialAdditivity : Claim.gatedMonomialBifurcationAndPolymonomialAdditivity`
-/

@[expose] public section

namespace TruthMines.Results.ReedMullerDefectPersistence

theorem rankFourAndSixQuadraticDefectPersistence :
    Claim.rankFourAndSixQuadraticDefectPersistence :=
  rank_four_and_six_quadratic_defect_persistence_holds

theorem finiteFieldMultiplicationDefectPersistence :
    Claim.finiteFieldMultiplicationDefectPersistence :=
  finite_field_multiplication_defect_persistence_holds

theorem gatedMonomialBifurcationAndPolymonomialAdditivity :
    Claim.gatedMonomialBifurcationAndPolymonomialAdditivity :=
  gated_monomial_bifurcation_and_polymonomial_additivity_holds

end TruthMines.Results.ReedMullerDefectPersistence

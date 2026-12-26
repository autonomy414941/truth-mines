/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.EllipticHeightMatrixIndependence.Statement
import TruthMines.Results.EllipticHeightMatrixIndependence.HeightMatrixMain

/-!
# Proof Entrypoint for `TruthMines.Results.EllipticHeightMatrixIndependence`

Exports tactic-free witnesses for both theorems declared in `Statement.lean`:
- `rationalHeightMatrixPeriodPiAlgebraicIndependence : Claim.rationalHeightMatrixPeriodPiAlgebraicIndependence`
- `multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence : Claim.multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence`
-/

@[expose] public noncomputable section

namespace TruthMines.Results.EllipticHeightMatrixIndependence

theorem rationalHeightMatrixPeriodPiAlgebraicIndependence :
    Claim.rationalHeightMatrixPeriodPiAlgebraicIndependence :=
  rationalHeightMatrixPeriodPiAlgebraicIndependence_holds

theorem multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence :
    Claim.multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence :=
  multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence_holds

end TruthMines.Results.EllipticHeightMatrixIndependence

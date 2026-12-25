module

public import TruthMines.Results.PolynomialCollatz.Statement
import TruthMines.Results.PolynomialCollatz.Defs
import TruthMines.Results.PolynomialCollatz.StoppingBounds

/-!
# Proofs for the Polynomial Collatz Map over `𝔽_p[X]`
-/

namespace TruthMines.Results.PolynomialCollatz

public theorem isPreperiodic : Claim.isPreperiodic :=
  fun {_} _ f => isPreperiodic_proof f

public theorem hasStoppingTime_stoppingTime : Claim.hasStoppingTime_stoppingTime :=
  fun {_} _ f => hasStoppingTime_stoppingTime_proof f

public theorem stoppingTime_witnessPoly_ge : Claim.stoppingTime_witnessPoly_ge :=
  fun {_} _ hp {_} hs => stoppingTime_witnessPoly_ge_proof hp hs

public theorem stoppingTime_witnessPolyOfDeg_ge : Claim.stoppingTime_witnessPolyOfDeg_ge :=
  fun {_} _ hp d => stoppingTime_witnessPolyOfDeg_ge_proof hp d

public theorem eventually_stoppingTime_gt_linear : Claim.eventually_stoppingTime_gt_linear :=
  fun {_} _ hp M => eventually_stoppingTime_gt_linear_proof hp M

public theorem stoppingTime_witnessPoly_three_eq : Claim.stoppingTime_witnessPoly_three_eq :=
  fun hs => stoppingTime_witnessPoly_three_eq_proof hs

public theorem eventually_three_stoppingTime_sq_gt_cube :
    Claim.eventually_three_stoppingTime_sq_gt_cube :=
  fun M => eventually_three_stoppingTime_sq_gt_cube_proof M

public theorem eventually_three_stoppingTime_gt_three_halves :
    Claim.eventually_three_stoppingTime_gt_three_halves :=
  fun C => eventually_three_stoppingTime_gt_three_halves_proof C

end TruthMines.Results.PolynomialCollatz

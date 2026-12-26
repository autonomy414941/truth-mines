module

public import TruthMines.Results.TorusPolynomialBounds.Statement
import TruthMines.Results.TorusPolynomialBounds.Defs
import TruthMines.Results.TorusPolynomialBounds.Conjecture4Counterexample
import TruthMines.Results.TorusPolynomialBounds.ErrorDegreeTradeoff

/-!
# Solutions for Symmetric Torus Polynomial Approximations and Dual Nullspace Framework
-/

set_option autoImplicit false

namespace TruthMines.Results.TorusPolynomialBounds

public theorem not_isSymmetricTorusApprox_of_odd_dual :
    Claim.not_isSymmetricTorusApprox_of_odd_dual :=
  fun {_ _} f {_ _} hψ hOdd herr => not_isSymmetricTorusApprox_of_odd_dual_proof f hψ hOdd herr

public theorem not_isSymmetricTorusApprox_boolAnd_of_odd_last :
    Claim.not_isSymmetricTorusApprox_boolAnd_of_odd_last :=
  fun hψ hOdd herr => not_isSymmetricTorusApprox_boolAnd_of_odd_last_proof hψ hOdd herr

public theorem nullspace_33_27_classification : Claim.nullspace_33_27_classification :=
  fun hψ0 hψ => nullspace_33_27_classification_proof hψ0 hψ

public theorem odd_last_l1Norm_ge_10073820_33_27 : Claim.odd_last_l1Norm_ge_10073820_33_27 :=
  fun hψ hOdd => odd_last_l1Norm_ge_10073820_33_27_proof hψ hOdd

public theorem exact_min_odd_last_l1Norm_33_27 : Claim.exact_min_odd_last_l1Norm_33_27 :=
  exact_min_odd_last_l1Norm_33_27_proof

public theorem not_kvConjecture4 : Claim.not_kvConjecture4 :=
  not_kvConjecture4_proof

public theorem not_isSymmetricTorusApprox_boolAnd_tradeoff :
    Claim.not_isSymmetricTorusApprox_boolAnd_tradeoff :=
  fun hε hexp hRm hd herr =>
    not_isSymmetricTorusApprox_boolAnd_tradeoff_proof hε hexp hRm hd herr

public theorem not_isSymmetricTorusApprox_boolAnd_dyadic_family :
    Claim.not_isSymmetricTorusApprox_boolAnd_dyadic_family :=
  fun hs hR hn hε_nonneg hε_lt =>
    not_isSymmetricTorusApprox_boolAnd_dyadic_family_proof hs hR hn hε_nonneg hε_lt

end TruthMines.Results.TorusPolynomialBounds

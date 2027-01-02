module

public import TruthMines.Analysis.PolynomialDerivativeZeros.Statement
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.HigherDerivativeRadius
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.ShiftedTrinomialLowerBound
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.WeightedOriginKernel
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.AsymptoticSendovConjecture
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.CodimensionTwoUpperBound
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.ChiralEvenDisproof

/-!
# Theorems on Higher-Derivative Extremal Radii of Complex Polynomials
-/

set_option autoImplicit false

namespace TruthMines.Analysis.PolynomialDerivativeZeros

open scoped Polynomial
open Polynomial

public theorem sendovConjectureFiveAsymptoticLimit :
    Claim.sendovConjectureFiveAsymptoticLimit :=
  fun _ hs1 => tendsto_sendovNormalizedRadius_one hs1

public theorem higherDerivativeSendovTwoSidedBounds :
    Claim.higherDerivativeSendovTwoSidedBounds :=
  ⟨fun _ _ hs2 hsn => one_add_inv_linear_lt_sendovNormalizedRadius hs2 hsn,
   fun _ _ hs2 hr6 hrfac => (sendovNormalizedRadius_two_sided_sandwich hs2 hr6 hrfac).2⟩

public theorem sendovOddCodimensionTwoConjecture :
    Claim.sendovOddCodimensionTwoConjecture :=
  ⟨fun _ hm1 => sendovNormalizedRadius_odd_codimTwo_eq hm1,
   fun _ _ _ hm1 hp ha => odd_codimTwo_extremal_iff hm1 hp ha,
   fun _ _ _ hm1 hp ha hext => odd_codimTwo_conjecture_four hm1 hp ha hext⟩

public theorem sendovEvenCodimensionTwoConjecture_false_for_all_ge_six :
    Claim.sendovEvenCodimensionTwoConjecture_false_for_all_ge_six := by
  intro m hm2 n
  have hsub : n - 2 = 2 * m := by dsimp [n]; omega
  refine ⟨isSendovMinimalDiskPoly_chiralEvenPoly (by omega),
    by simp [chiralEvenPoly, IsRoot.def], ?_,
    (sendov_even_codimTwo_conjecture_false_for_all_ge_six hm2).1, ?_⟩
  · rw [hsub]
    exact (chiralEvenPoly_collapsed_deriv_and_dist (by omega)).2
  · rw [hsub]
    exact chiral_le_sendovNormalizedRadius_even (by omega)

public theorem sendovEvenCodimensionTwoConjecture_disproved :
    Claim.sendovEvenCodimensionTwoConjecture_disproved := by
  intro hconj
  have h2 := hconj 2 (by omega)
  have ⟨_, _, _, hlt, hle⟩ :=
    sendovEvenCodimensionTwoConjecture_false_for_all_ge_six 2 (by omega)
  dsimp only at h2 hlt hle
  linarith

end TruthMines.Analysis.PolynomialDerivativeZeros

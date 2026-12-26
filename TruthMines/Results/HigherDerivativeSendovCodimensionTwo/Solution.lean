module

public import TruthMines.Results.HigherDerivativeSendovCodimensionTwo.Statement
import TruthMines.Results.HigherDerivativeSendovCodimensionTwo.ChiralEvenDisproof

/-!
# Solutions for Higher-Derivative Sendov Codimension-Two Conjectures
-/

set_option autoImplicit false

namespace TruthMines.Results.HigherDerivativeSendovCodimensionTwo

open scoped Polynomial
open Polynomial
open TruthMines.Results.HigherDerivativeSendovAsymptotics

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

end TruthMines.Results.HigherDerivativeSendovCodimensionTwo

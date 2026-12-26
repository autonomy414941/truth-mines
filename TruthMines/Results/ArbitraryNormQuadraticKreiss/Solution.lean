module

public import TruthMines.Results.ArbitraryNormQuadraticKreiss.Statement
import TruthMines.Results.ArbitraryNormQuadraticKreiss.Main

/-!
# Proofs for the Optimal 2D Arbitrary-Norm Kreiss Constant (`C(2) = 4`)
-/

set_option autoImplicit false

namespace TruthMines.Results.ArbitraryNormQuadraticKreiss

public theorem exactArbitraryNormQuadraticKreissConstant_proved :
    Claim.exactArbitraryNormQuadraticKreissConstant_proved := by
  refine ⟨fun E _ _ _ A K hquad hK1 hA k =>
      norm_pow_le_four_mul_banach_quadratic hquad hK1 hA k,
    fun E _ _ _ => ⟨fun hle => ⟨powerSup_div_kreissConstant_le_four_of_finrank_le_two hle,
      normKreissMultiplier_le_four_of_finrank_le_two hle⟩,
      four_le_normKreissMultiplier_of_two_le_finrank,
      normKreissMultiplier_eq_four_of_finrank_eq_two⟩,
    arbitraryNormKreissConstant_two,
    arbitraryNormKreissConstant_two_lt_spijker⟩

end TruthMines.Results.ArbitraryNormQuadraticKreiss

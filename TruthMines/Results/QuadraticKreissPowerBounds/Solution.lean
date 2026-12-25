module

public import TruthMines.Results.QuadraticKreissPowerBounds.Statement
import TruthMines.Results.QuadraticKreissPowerBounds.Main

/-!
# Solution for the Sharp Quadratic Kreiss Power Bound
-/

set_option autoImplicit false

open scoped ENNReal

namespace TruthMines.Results.QuadraticKreissPowerBounds

public theorem sharpQuadraticKreissEuclideanEnvelope :
    Claim.sharpQuadraticKreissEuclideanEnvelope := by
  refine ⟨fun K hK1 => ?_, euclideanKreissMultiplier_eq_four, powerSup_div_kreissConstant_lt_four⟩
  have hP2 : 2 ≤ sharpKreissBound K := two_le_sharpKreissBound hK1
  have hP0 : 0 ≤ sharpKreissBound K := by linarith
  refine ⟨euclideanFixedKEnvelope_eq hK1,
    (kreissConstant_squareZeroOp_le_iff hP0 hK1).mpr le_rfl, ?_, ?_⟩
  · rw [norm_squareZeroOp, Complex.norm_real, Real.norm_of_nonneg hP0]
  · rw [powerSup_squareZeroOp hP0, max_eq_right (by linarith)]

public theorem sharpQuadraticKreissHilbertOperators.{u} :
    Claim.sharpQuadraticKreissHilbertOperators.{u} := by
  intro H _ _ _ A K hK1 hA
  exact ⟨norm_le_sharpKreissBound_of_hilbert hK1 hA,
    fun hquad k => norm_pow_le_sharpKreissBound_hilbert_quadratic hquad hK1 hA k⟩

public theorem quadraticKreissArbitraryNormBound.{u} :
    Claim.quadraticKreissArbitraryNormBound.{u} := by
  refine ⟨?_, ?_, banach_const_lt_five, five_lt_two_mul_exp_one⟩
  · intro E _ _ _ A K hK1 hA
    exact ⟨norm_le_four_mul_of_banach hK1 hA,
      fun hquad k => norm_pow_le_banach_quadratic hquad hK1 hA k⟩
  · intro E _ _ _ hdim A hfin
    exact powerSup_div_kreissConstant_le_arbitrary_norm_dim2 hdim A hfin

end TruthMines.Results.QuadraticKreissPowerBounds

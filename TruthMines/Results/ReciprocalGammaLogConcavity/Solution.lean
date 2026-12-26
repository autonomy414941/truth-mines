module

public import TruthMines.Results.ReciprocalGammaLogConcavity.Statement
import TruthMines.Results.ReciprocalGammaLogConcavity.SubcriticalAndLogConcavity

set_option autoImplicit false

namespace TruthMines.Results.ReciprocalGammaLogConcavity

public theorem reciprocalGammaTuranianClassification_proved :
    Claim.reciprocalGammaTuranianClassification_proved := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a α β ha hα hβ h hh x
    exact hasSum_turanCoeff ha hα hβ hh x
  · intro a α β ha hα hβ
    exact turanian_three_way_equiv ha hα hβ
  · intro a α β ha hα hβ hd h hh
    refine ⟨fun m ↦ turanCoeff_pos_iff_of_one_le_d ha hα hβ hd hh m, fun m hnone ↦ ?_,
      fun x hx ↦ turanian_pos_of_one_le_d ha hα hβ hd hh hx⟩
    exact le_antisymm
      (not_lt.mp (mt (turanCoeff_pos_iff_of_one_le_d ha hα hβ hd hh m).mp hnone))
      (turanCoeff_nonneg_of_one_le_d ha hα hβ hd hh m)
  · intro a α β ha hα hβ hd
    have hz := turanian_unit_unique_simple_pos_zero ha hα hβ hd
    exact ⟨turanCoeff_unit_singleSignChange_of_d_lt_one ha hα hβ hd, hz.1, hz.2⟩
  · intro u₀ hu₀
    exact logConcavity_halfline_iff hu₀
  · intro u₀ hu₀ h hh x hx u₁ u₂ t hu₁ hu₂ ht0 ht1
    exact reciprocalGammaSeries_mulLogConcave_of_one_le hu₀ hh hx hu₁ hu₂ ht0 ht1

end TruthMines.Results.ReciprocalGammaLogConcavity

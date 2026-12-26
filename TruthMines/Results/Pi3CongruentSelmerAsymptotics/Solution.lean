module

public import TruthMines.Results.Pi3CongruentSelmerAsymptotics.Statement
import TruthMines.Results.Pi3CongruentSelmerAsymptotics.LinkedJacobiOscillation

/-!
# Proofs for Exact `2`-Selmer Asymptotics and Corrected Rank-Density Corollaries for `(π/3)`-Congruent Elliptic Curves
-/

namespace TruthMines.Results.Pi3CongruentSelmerAsymptotics

/-- Machine-checked proof of `Pi3CongruentAdelicTwoDescentModel`. -/
public theorem pi3CongruentAdelicTwoDescentModel_proved :
    Claim.pi3CongruentAdelicTwoDescentModel_proved :=
  ⟨fun m hm ↦
    ⟨pi3CongruentCurveIsElliptic (six_mul_cast_ne_zero (K := ℚ) hm),
     fun P ↦ by convert ker_pi3KummerHom_eq_double_range (six_mul_cast_ne_zero (K := ℚ) hm) P,
     fun P ↦ pi3KummerHom_mem_selmer2 hm P⟩,
   fun hh hn ↦ (selmerCardPi3_eq_four_mul_two_pow hh hn).1⟩

/-- Machine-checked proof of `Pi3CongruentSelmerMomentReplacement`. -/
public theorem pi3CongruentSelmerMomentReplacement_proved :
    Claim.pi3CongruentSelmerMomentReplacement_proved := by
  refine ⟨?_, card_pi3SampleFinset_lower_bound, fun hh ↦ tendsto_avg_two_pow_selmerRankPi3 hh⟩
  obtain ⟨C, hC_pos, hC⟩ := abs_sum_two_pow_selmerRankPi3_sub_main_le
  refine ⟨C, hC_pos, fun {h} hh X hX16 ↦ ⟨hC hh X hX16, ?_⟩⟩
  simpa only [mul_assoc] using abs_sum_selmerCardPi3_sub_main_le_of_rank_bound hh (hC hh X hX16)

/-- Machine-checked proof of `Pi3CongruentParityAndRankDensities`. -/
public theorem pi3CongruentParityAndRankDensities_proved :
    Claim.pi3CongruentParityAndRankDensities_proved :=
  ⟨fun _ hn ↦ even_selmerRankPi3_of_admissible_five hn,
   fun _ hn ↦ odd_selmerRankPi3_of_admissible_thirteen hn,
   density_selmerRankPi3_eq_one_on_thirteen,
   density_selmerRankPi3_le_two_on_five,
   mean_selmerRankPi3_le⟩

end TruthMines.Results.Pi3CongruentSelmerAsymptotics

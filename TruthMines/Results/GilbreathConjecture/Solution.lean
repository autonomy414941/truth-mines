module

public import TruthMines.Results.GilbreathConjecture.Statement
import TruthMines.Results.GilbreathConjecture.Core
import TruthMines.Results.GilbreathConjecture.CroftBoundedGapPhaseTransition
import TruthMines.Results.GilbreathConjecture.TowerEnumerationAndFailureBound
import TruthMines.Results.GilbreathConjecture.LinearThresholdSharpness

set_option autoImplicit false

namespace TruthMines.Results.GilbreathConjecture

public theorem chaseHunterTaoLinearThresholdSharpness :
    Claim.chaseHunterTaoLinearThresholdSharpness := by
  refine ⟨fun ν hν ε hsep => @eps_of_2_separated_le_half ν hν ε hsep, ?_⟩
  intro ε hε_pos hε_lt
  refine ⟨gilbreathLinearMeasure hε_pos hε_lt, fun i ω => spikeValMap i (ω i), ?_⟩
  exact chase_hunter_tao_linear_threshold_sharpness hε_pos hε_lt

public theorem croftBoundedGap6And8PhaseTransition :
    Claim.croftBoundedGap6And8PhaseTransition := by
  refine ⟨fun _ hp0 hp1 hp2 hodd hGap4 =>
      croft_gap_6_absorbing_wall hp0 hp1 hp2 hodd hGap4,
    fun _ hp0 hp1 hp2 hp3 hp4 hodd =>
      croft_gap_6_from_first_5_primes hp0 hp1 hp2 hp3 hp4 hodd,
    ⟨croftGap8Seq,
      croftGap8Seq_strictMono_and_gaps.1,
      rfl, rfl, rfl, rfl, rfl,
      ?_,
      croftGap8Seq_strictMono_and_gaps.2.1,
      croftGap8Seq_strictMono_and_gaps.2.2.1,
      croftGap8Seq_strictMono_and_gaps.2.2.2,
      croft_gap_8_eventual_2_counterexample.1⟩⟩
  intro k hk
  interval_cases k
  · exact croftGap8Seq_first_5_primes.2.1
  · exact croftGap8Seq_first_5_primes.2.2.2.1
  · exact croftGap8Seq_first_5_primes.2.2.2.2.2.1
  · exact croftGap8Seq_first_5_primes.2.2.2.2.2.2.2.1
  · exact croftGap8Seq_first_5_primes.2.2.2.2.2.2.2.2.2

public theorem improvedGilbreathTowerEntropyAndFailureBound :
    Claim.improvedGilbreathTowerEntropyAndFailureBound :=
  ⟨fun {n k} hk2 hkn =>
    ⟨spatialTowers_card_le_choose_2_mul (by omega) (by omega),
     (spatialTowers_card_lt_chase_hunter_tao hk2 hkn).1,
     (spatialTowers_card_lt_chase_hunter_tao hk2 hkn).2⟩,
   fun hn2 hD3 => improvedTowerPrefactor_lt_chaseHunterTao hn2 hD3,
   fun hn p hp_nn hp_sum ρ hρ_nn hρ_le1 hρ_sep =>
     gilbreath_failure_prob_sq_le_improved hn p hp_nn hp_sum ρ hρ_nn hρ_le1 hρ_sep⟩

end TruthMines.Results.GilbreathConjecture

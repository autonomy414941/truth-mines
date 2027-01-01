module

public import TruthMines.Results.BinaryMultiplyingChannel.Statement
import TruthMines.Results.BinaryMultiplyingChannel.Numbers

/-!
# An integer alphabet and a rational rate

Work with actual symbol counts. All rounding in the entropy calculation
is downwards, by truncating series of nonnegative terms.
-/

noncomputable section

namespace TruthMines.Results.BinaryMultiplyingChannel

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Real Filter TruthMines.BMC

private theorem opening_entropy : 108.141750 ≤ ent 121 54 := by
  apply ent_lower (by norm_num) (by norm_num) 12
  norm_num [partialLog, sum_range_succ]

private theorem gap_entropy : 61.479113 ≤ ent 54 37 := by
  apply ent_lower (by norm_num) (by norm_num) 9
  norm_num [partialLog, sum_range_succ]

private theorem left_entropy : 97.80383 ≤ ent 84 60 := by
  apply ent_lower (by norm_num) (by norm_num) 10
  norm_num [partialLog, sum_range_succ]

private theorem right_entropy : 34.646478 ≤ ent 32 20 := by
  apply ent_lower (by norm_num) (by norm_num) 9
  norm_num [partialLog, sum_range_succ]

private theorem price_bound : price * log 2 < 1000000 / 631837 := by
  obtain ⟨e⟩ : Nonempty (Fin 60 ↪ Pole.Stamp (Fin 20) (Fin 32)) :=
    Function.Embedding.nonempty_of_card_le (by simp [Pole.Stamp])
  have hs := strategy (U := Fin 54) (T := Fin 37) (D := Pole.Stamp (Fin 20) (Fin 32))
    (by norm_num [mass, Elbow, Light, Gap, Pole.Stamp]) (Pole.bound e)
  norm_num [baseGain, Opening.bill, Pole.gain, mass, Light, Gap, Pole.Stamp] at hs
  linarith only [hs,
    mul_le_mul_of_nonneg_left opening_entropy price_nonneg,
    mul_le_mul_of_nonneg_left gap_entropy price_nonneg,
    mul_le_mul_of_nonneg_left left_entropy price_nonneg,
    mul_le_mul_of_nonneg_left right_entropy price_nonneg,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le price_nonneg]

/-- At least 0.631837 bits per channel use in each direction on Blackwell's
binary multiplying channel, with arbitrarily small joint average error. -/
public theorem symmetric_rate : Claim.symmetric_rate := by
  intro ε hε
  let δ := min ε (1000000 / 631837 - price * log 2)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr price_bound)
  filter_upwards [price_possible δ hδ] with m hm
  obtain ⟨k, hk, p, q, ht, he⟩ := hm
  refine ⟨k, ?_, p, q, ht, he.trans (min_le_left _ _)⟩
  have hc : price * log 2 + δ ≤ 1000000 / 631837 := by
    exact (le_sub_iff_add_le'.mp (min_le_right _ _))
  linarith only [hk, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)]

end TruthMines.Results.BinaryMultiplyingChannel

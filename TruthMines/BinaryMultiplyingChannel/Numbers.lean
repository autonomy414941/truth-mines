module

public import TruthMines.BinaryMultiplyingChannel.Synthesis
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An integer alphabet and a rational rate

Work with actual symbol counts. All rounding in the entropy calculation
is downwards, by truncating series of nonnegative terms.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Real Filter

private def partialLog (x : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (2 : ℝ) * (1 / (2 * k + 1)) * (x / (x + 2)) ^ (2 * k + 1)

private theorem partial_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    partialLog (b / a) n ≤ log (a + b) - log a := by
  have hh := hasSum_log_one_add (div_nonneg hb.le ha.le)
  rw [← log_div (by positivity) ha.ne', add_div, div_self ha.ne', ← hh.tsum_eq]
  exact hh.summable.sum_le_tsum (range n) (by intros; positivity)

private theorem ent_lower {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (hl : c ≤ a * partialLog (b / a) n + b * partialLog (a / b) n) :
    c ≤ ent a b := by
  refine hl.trans (add_le_add (mul_le_mul_of_nonneg_left (partial_le ha hb _) ha.le) ?_)
  rw [add_comm a b]
  exact mul_le_mul_of_nonneg_left (partial_le hb ha _) hb.le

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
theorem symmetric_rate (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ k : ℕ, (k : ℝ) * (631837 / 1000000) ≤ m ∧ Code m k ε := by
  let δ := min ε (1000000 / 631837 - price * log 2)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr price_bound)
  filter_upwards [price_possible δ hδ] with m hm
  obtain ⟨k, hk, p, q, ht, he⟩ := hm
  refine ⟨k, ?_, p, q, ht, he.trans (min_le_left _ _)⟩
  have hc : price * log 2 + δ ≤ 1000000 / 631837 := by
    exact (le_sub_iff_add_le'.mp (min_le_right _ _))
  linarith only [hk, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)]

end TruthMines.BMC

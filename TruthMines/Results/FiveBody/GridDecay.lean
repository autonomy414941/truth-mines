module

public import TruthMines.Results.FiveBody.ShellGrid

/-!
# The polynomial shell count is absorbed by one power of the scale
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

theorem grid_decay :
    Tendsto (fun n => (Fintype.card (Grid n) : ℝ) / scale n) atTop (𝓝 0) := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 10
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have he : Tendsto (fun n : ℕ => 20001^10*((n:ℝ)^10 * (1/2)^n)) atTop (𝓝 0) := by
    simpa using ht.const_mul (20001^10 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun n => by
    have := scale_pos n
    positivity) ?_ he
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hn
  dsimp only [Grid,Level,scale]
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,div_eq_mul_inv,
    one_div,inv_pow,← mul_assoc,← mul_pow]
  push_cast
  gcongr
  linarith

lemma grid_decay_ennreal :
    Tendsto (fun n => (Fintype.card (Grid n) : ENNReal) * ENNReal.ofReal (1 / scale n))
      atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal grid_decay
  simp only [ENNReal.ofReal_zero] at h
  convert h using 1
  funext n
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),mul_one_div]

end PhaseChange
end TruthMines.FiveBody

module

public import TruthMines.Results.SpinTransport.Statement
import TruthMines.Results.SpinTransport.SumRule

/-!
# Proof of Superdiffusive Spin Transport in the Infinite XXX Heisenberg Chain
-/

noncomputable section

namespace TruthMines.Results.SpinTransport

private lemma moment_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun d : ℕ => (d : ℝ) ^ 2 * max (shell t d) 0) (positiveMoment t) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le ?_ ?_ (shell_summable ht.le 2))
  · intro d
    exact mul_nonneg (sq_nonneg _) (le_max_right _ _)
  · intro d
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (sq_nonneg _)

private lemma variance_le_moment {t : ℝ} (ht : 0 < t) (k l : ℕ) :
    variance t k l ≤ 4 * l * positiveMoment t := by
  refine hasSum_le ?_ (variance_formula ht k l) ((moment_sum ht).mul_left (4 * (l : ℝ)))
  intro d
  obtain ⟨hl, hu⟩ := weight_cost k l d
  calc
    _ ≤ 2 * ((weight k l 0 - weight k l d) * max (shell t d) 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left ..) hl) (by norm_num)
    _ ≤ 2 * ((2 * l * (d : ℝ) ^ 2) * max (shell t d) 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (le_max_right ..)) (by norm_num)
    _ = _ := by ring

private lemma late {j r : ℕ} (hr : 100 ≤ r) (ht : gain r ^ 2 < 16 * 2 ^ j) : r < j := by
  have hb : (2 : ℝ) ^ 52 * (r : ℝ) ^ 2 ≤ 2 ^ r := by
    clear ht
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      have hr' : (100 : ℝ) ≤ r := by exact_mod_cast hr
      rw [Nat.cast_succ, pow_succ _ r]
      nlinarith only [ih, hr', mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 100) hr',
        show 0 ≤ ((r : ℝ) - 100) ^ 2 by positivity]
  have hl : (16 : ℝ) * 2 ^ r ≤ gain r ^ 2 := by
    have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    rw [gain, div_pow, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ 2 ^ r by positivity)]
  by_contra! h
  exact not_lt.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h)
    (by norm_num : (0 : ℝ) ≤ 16)) (hl.trans_lt ht)

public theorem superdiffusive_moment : Claim.superdiffusive_moment := by
  intro r hr
  obtain ⟨j, k, l, hj, ht, hl, hf⟩ := bulk_fast hr
  refine ⟨j, late hr ht, hj, ?_⟩
  have hh : (gain r) ^ 2 * 2 ^ j ≤ 4 * positiveMoment (2 ^ j) := by
    apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < l by exact_mod_cast hl)).mp
    exact hf.trans ((variance_le_moment (by positivity) k l).trans_eq (by ring))
  rw [← gain_mul hr (rfl : (2 : ℝ) ^ r = 2 ^ r)]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (2 ^ 24 * (r : ℝ)) ^ 2 by positivity)]

end TruthMines.Results.SpinTransport

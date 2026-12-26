module

public import TruthMines.Results.OddCycleCapacity.Recurrence

/-! A characteristic inequality for the variable lengths. -/

@[expose] public noncomputable section

open Finset
namespace TruthMines.Results.OddCycleCapacity

variable {k d : ℕ} {z C : ℝ}

private theorem tangent (hz : 2 < z) (n : ℕ) :
    (1/2 : ℝ)^n - (1-2/z) * ((1/2 : ℝ)^n * n) ≤ (1/z)^n := by
  have h0 : 0 < z := by linarith
  have h := one_add_mul_le_pow (a := 2/z - 1) (by linarith [show 0 < 2/z by positivity]) n
  rw [show 1 + (2/z - 1) = 2/z by ring] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (1/2 : ℝ)^n by positivity)
  rw [← mul_pow, show (1/2 : ℝ) * (2/z) = 1/z by ring] at hh
  linarith

private theorem tangent_sum (hz : 2 < z) (A : Family k d) :
    A.mass - (1-2/z) * (A.cost/2) ≤ ∑ i, (1/z)^(A.pat i).fixed := by
  unfold Family.mass Family.cost
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => tangent hz _

private theorem little (hC : 1 ≤ C) (hz : 2 < z) (he : (z-2) * C * 2^d = 1) :
    (1-2/z) * ((1/2 : ℝ)^d * d + C) < (1/2 : ℝ)^d := by
  have h0 : 0 < z := by linarith
  have hl : 0 < 1-2/z := sub_pos.mpr ((div_lt_one h0).mpr hz)
  have hd : (1/2 : ℝ)^d * d ≤ 1 := by
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast Nat.lt_two_pow_self.le
  calc
    _ ≤ (1-2/z) * (2*C) := mul_le_mul_of_nonneg_left (by linarith) hl.le
    _ = (2/z) * (1/2 : ℝ)^d := by
      rw [div_pow, one_pow]
      field_simp
      linarith
    _ < _ := mul_lt_of_lt_one_left (by positivity) ((div_lt_one h0).mpr hz)

theorem characteristic {A : Block k 1 d} (h : A.Bound C) (hC : 1 ≤ C)
    (hz : 2 < z) (he : (z-2) * C * 2^d = 1) :
    1 < (1/z)^d + ∑ i, (1/z)^(A.base.pat i).fixed := by
  have hl : 0 < 1-2/z := sub_pos.mpr ((div_lt_one (by linarith : 0 < z)).mpr hz)
  have hc : A.base.cost / 2 ≤ C := by linarith [Block.cost_base h]
  have hs := tangent_sum hz A.base
  rw [A.mass_base] at hs
  linarith only [hs, tangent hz d, little hC hz he, mul_le_mul_of_nonneg_left hc hl.le]

end TruthMines.Results.OddCycleCapacity

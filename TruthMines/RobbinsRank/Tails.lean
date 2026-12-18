module

public import TruthMines.RobbinsRank.Allowance
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Estimates outside the Robbins integration grid
-/

@[expose] public section

namespace TruthMines.RobbinsRank

noncomputable section

open Finset

open Real

variable {ρ θ x d : ℝ}

/-- The two costs used to override a rule at a cheap record or
a cheap arrival with one lower score. -/
theorem guard_constants :
    max (1 + 3/2 - exp (-(3/2))) (2 + 1 - 2*exp (-1)) < 57/25 := by
  have he : exp 1 < 68/25 := by linarith [exp_one_lt_d9]
  have h₁ : 9/25 < exp (-1) := by
    rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)]
    linarith
  have h₂ : 11/50 < exp (-(3/2)) := by
    rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)]
    have hh : exp (3/2)^2 < (68/25)^3 := by
      rw [← exp_nat_mul, show ((2 : ℕ) : ℝ)*(3/2) = ((3 : ℕ) : ℝ)*1 by norm_num,
        exp_nat_mul]
      exact pow_lt_pow_left₀ he (exp_pos _).le (by decide)
    nlinarith [exp_pos (3/2)]
  apply max_lt <;> linarith

def meanJump (x θ : ℝ) : ℝ := 2 - x + θ^2/6 - max (θ-x) 0

lemma mean_low (ht' : θ ≤ 3/2) :
    min (2-x) (7/8) ≤ meanJump x θ := by
  unfold meanJump
  rcases le_total θ x with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact (min_le_left _ _).trans (by nlinarith [sq_nonneg θ])
  · rw [max_eq_left (sub_nonneg.mpr h)]
    apply (min_le_right _ _).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (by linarith : 0 ≤ 9/2 - θ)]

/-- Bound on the log moment generating function on the left of the
reference threshold for v at least 256. The variance term uses the
whole unconditioned half-line. -/
theorem late_left (hr : 255 ≤ ρ) (ht' : θ ≤ 3/2)
    (hx : 0 ≤ x) (hx' : x ≤ 2) :
    2/5 * ((1+ρ)/40 + 1/3 - ρ*meanJump x θ - (1+ρ)*max (11/50-(2-x)) 0) +
      3/5 * (2/5)^2 * ρ * (28/27 - x + x^2/3) ≤ -ρ/25 := by
  have hr' : 0 ≤ ρ := by linarith
  have hm := mean_low (x := x) ht'
  have ht0 := le_max_right (11/50-(2-x)) (0 : ℝ)
  have ht1 := le_max_left (11/50-(2-x)) (0 : ℝ)
  rcases le_total x 1 with h | h
  · have h₁ : 7/8 ≤ meanJump x θ := (le_min (by linarith) le_rfl).trans hm
    have h₂ : 28/27-x+x^2/3 ≤ 28/27 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₁ hr', mul_le_mul_of_nonneg_left h₂ hr',
      mul_nonneg hr' ht0]
  · have h₁ : 11/50 ≤ meanJump x θ + max (11/50-(2-x)) 0 := by
      rcases le_total (2-x) (7/8) with hu | hu
      · rw [min_eq_left hu] at hm
        linarith
      · rw [min_eq_right hu] at hm
        linarith
    have h₂ : 28/27-x+x^2/3 ≤ 10/27 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₁ hr', mul_le_mul_of_nonneg_left h₂ hr']

/-- The factor from the empty region below θ pays for the increase
in the mean on the right of the reference threshold. -/
theorem late_right (hr : 0 ≤ ρ) (ht : 0 ≤ θ) (ht' : θ ≤ 3/2) :
    -ρ*θ + 2/5 * (ρ*(-d+θ^2/6) - (1+ρ)*(1/40 + max (11/50-d) 0)) +
      3/5 * (2/5)^2 * ρ * (10/27+d) ≤ -ρ/25 := by
  have hu : 2/5*(θ^2/6) ≤ θ := by nlinarith
  have h : 2/5 * (-d - (1/40 + max (11/50-d) 0)) +
      3/5 * (2/5)^2 * (10/27+d) ≤ -(1/25) := by
    linarith [le_max_left (11/50-d) (0 : ℝ), le_max_right (11/50-d) (0 : ℝ)]
  linarith [mul_le_mul_of_nonneg_left hu hr, mul_le_mul_of_nonneg_left h hr,
    le_max_right (11/50-d) (0 : ℝ)]

lemma combined_tails :
    exp (-(27/2))/9 + (375/256)*exp (-(255/25)) < 1/10000 := by
  have he : exp (-10) < 1/20000 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    have hu := pow_lt_pow_left₀ (show 27/10 < exp 1 by linarith [exp_one_gt_d9])
      (by norm_num) (by decide : (10 : ℕ) ≠ 0)
    rw [← exp_nat_mul] at hu
    norm_num at hu
    linarith
  linarith [exp_lt_exp.mpr (by norm_num : -(27/2 : ℝ) < -10),
    exp_lt_exp.mpr (by norm_num : -(255/25 : ℝ) < -10)]

end

end TruthMines.RobbinsRank

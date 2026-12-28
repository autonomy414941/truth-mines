module

public import TruthMines.Results.PositiveTwists.RegularPrime

/-! # One logarithmic coefficient for every modulus and finite cutoff -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic
open scoped ComplexConjugate

namespace Prime

open scoped Classical

variable {m : ℕ} {z : ℂ}

def offset (S : Finset Nat.Primes) :=
  (∑' p, cost S p) + (∑' p, lp p * pweight p 2) + 1

private theorem cost_pos (S : Finset Nat.Primes) (p : Nat.Primes) : 0 ≤ cost S p := by
  have := lp_pos p
  have := pw_pos p (7/5)
  have := sub_pos.mpr ratio_lt
  unfold cost
  positivity

theorem offset_pos (S : Finset Nat.Primes) : 0 ≤ offset S := by
  have h₁ : 0 ≤ ∑' p, cost S p := tsum_nonneg (cost_pos S)
  have h₂ : 0 ≤ ∑' p, lp p * pweight p 2 := tsum_nonneg (fun p => (mul_pos (lp_pos p) (pw_pos p 2)).le)
  unfold offset
  positivity

variable (S : Finset Nat.Primes) [NeZero m] (χ : DirichletCharacter ℂ m)

theorem regular_right (hz : 1 ≤ z.re) : ‖regular S χ z‖ ≤ offset S := by
  have hh := regular_expansion S χ (zero_lt_one.trans_le hz)
  have hr : regular S χ z =
      (∑' p, mainTerm S χ p z) - (if χ = 1 then z⁻¹ else 0) := by rw [hh.tsum_eq, add_sub_cancel_right]
  have hs : ‖if χ = 1 then z⁻¹ else (0:ℂ)‖ ≤ 1 := by
    split
    · rw [norm_inv]
      exact inv_le_one_of_one_le₀ (hz.trans (re_le_norm z))
    · norm_num
  rw [hr, offset]
  refine (norm_sub_le _ _).trans (add_le_add
    (le_trans ?_ (le_add_of_nonneg_left (tsum_nonneg (cost_pos S)))) hs)
  apply bound_series (lp_pw_sum (by norm_num : (1:ℝ) < 2))
  intro p
  exact (main_bound S χ p z).trans
    (mul_le_mul_of_nonneg_left (pw_anti p (by linarith)) (lp_pos _).le)

theorem log_two (x : ℝ) : Real.log (|x|+2) ≤ 1 + Real.log (1+|x|) := by
  have h := Real.log_le_log (by positivity : (0:ℝ) < |x|+2)
    (show |x|+2 ≤ 2*(1+|x|) by linarith [abs_nonneg x])
  rw [Real.log_mul two_ne_zero (by positivity)] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem regular_bound (hz : -(11/40:ℝ) < z.re) :
    ‖regular S χ z‖ ≤ 3000 * (1 + Real.log m + Real.log (1+|z.im|)) + offset S := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have h1 := Real.log_nonneg hm
  have h2 := Real.log_nonneg (show 1 ≤ 1+|z.im| by simp)
  rcases le_total 1 z.re with hr|hr
  · exact (regular_right S χ hr).trans (le_add_of_nonneg_left (by positivity))
  have hh := norm_logDeriv_poleFreeLFunction_le χ (s := 1+z)
    (by norm_num : (0:ℝ) < 1/5) (by rw [add_re,one_re]; linarith)
    (by rw [add_re,one_re]; linarith)
  rw [add_im, one_im, zero_add] at hh
  norm_num at hh
  unfold regular
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  apply add_le_add
  · linarith [log_two z.im]
  · refine (bound_series (cost_sum S) (fun p => correction_bound S χ p z hz)).trans ?_
    unfold offset
    have h₂ : 0 ≤ ∑' p, lp p * pweight p 2 := tsum_nonneg (fun p => (mul_pos (lp_pos p) (pw_pos p 2)).le)
    linarith

end Prime

end TruthMines.Results.PositiveTwists

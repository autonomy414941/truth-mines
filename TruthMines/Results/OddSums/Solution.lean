module

import TruthMines.Core.Analysis.PolynomialExponentialDecay
public import TruthMines.Results.OddSums.Statement
import TruthMines.Results.OddSums.Balance
import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Proofs for upper rates of odd-order binary subset-sum designs
-/

noncomputable section

namespace TruthMines.Results.OddSums

open Finset Function Real Filter
open scoped Classical
open EvenSums TruthMines.Core.InformationTheory.SubsetSum
open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Grid

section
variable {s : ℕ} {t R p r : ℝ}

private theorem eventual_tests (hs : 2 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h1 : p * log (base s) ≤ s * R) (h2 : (1-p)*log (budget s t) ≤ (s-1:ℝ) * R)
    (hr : R < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests (2*s-1) f → (Fintype.card A : ℝ) ≤ exp (n*r) := by
  let K := constant s t + 2 * labels s * budget s t
  have hb : 0 < budget s t := lt_of_lt_of_le zero_lt_one (budget_ge hs ht)
  have hl := labels_nonneg s
  have hc : 0 < K := add_pos_of_pos_of_nonneg (constant_pos _ ht) (by positivity)
  have hsp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  apply eventually_atTop.1
  filter_upwards [TruthMines.Core.Analysis.eventually_pow_add_one_mul_exp_neg_le s (mul_pos hsp (sub_pos.mpr hr))
    (inv_pos.mpr hc)] with n hn
  intro A _ f hf
  by_cases hm : (Fintype.card A : ℝ) ≤ exp (n*R)
  · exact hm.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg _)))
  have hh : K * ((n:ℝ)+1)^s ≤ exp (n * (s * (r-R))) := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
      inv_mul_eq_div, le_div_iff₀ hc, mul_comm] at hn
    exact hn
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  obtain ⟨a,b,he,h3,h4⟩ := split_length hs ht hp hp' h1 h2 n
  have hz : 2 * labels s * budget s t + coeff s b t ^ s ≤ K * ((n:ℝ)+1)^s := by
    have hg := poly_bound (s := s) ht (show b ≤ n by omega)
    have hma := mass_pos s t
    have hn' := mul_le_mul_of_nonneg_left (one_le_pow₀ (by simp : (1:ℝ) ≤ n+1) (n := s))
      (show 0 ≤ 2 * labels s * budget s t by positivity)
    unfold K
    linarith [show 0 ≤ 2 * labels s * mass s t by positivity]
  refine le_trans (b := (2 * labels s * budget s t + coeff s b t ^ s) * exp (n*R)^s) ?_ ?_
  · subst n
    exact above hs ht hf (exp_pos _) (lt_of_not_ge hm) h3 h4
  refine (mul_le_mul_of_nonneg_right (hz.trans hh) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

end

public theorem odd_design_rate : Claim.odd_design_rate := by
  intro s t r hs ht hr
  let X := log (base s)
  let Y := log (budget s t)
  have hx : 0 < X := log_pos (base_gt hs)
  have hy : 0 ≤ Y := log_nonneg (budget_ge hs ht)
  have hh : (2:ℝ) ≤ s := by exact_mod_cast hs
  have h' : 0 < (s:ℝ)-1 := by linarith
  have hz : 0 < s*Y + ((s:ℝ)-1)*X := by positivity
  have hp : (s:ℝ)*Y / (s*Y + ((s:ℝ)-1)*X) ≤ 1 :=
    (div_le_one hz).mpr (le_add_of_nonneg_right (by positivity))
  refine eventual_tests hs ht (div_nonneg (by positivity) hz.le) hp ?_ ?_ hr
  · change _ * X ≤ s * (X*Y / (s*Y + ((s:ℝ)-1)*X))
    exact le_of_eq (by ring)
  · change _ * Y ≤ ((s:ℝ)-1) * (X*Y / (s*Y + ((s:ℝ)-1)*X))
    exact le_of_eq (by field_simp; ring)


private theorem prefix_estimate : log (base 2) ≤ 0.980829254 := by
  have he := log_upper (n := 8) (d := 3) (x := 980829254) (by decide +kernel)
  have hc : base 2 = 8/3 := by norm_num [base, Nat.choose]
  rw [hc]
  norm_num [Grid.val, Grid.scale] at he ⊢
  exact he

private theorem three_budget : budget 2 (log 3/2) = base 2 * exp (log 3/4) := by
  unfold budget
  change (∑ i : Fin 4, edge (s := 2) (log 3/2) i) = _
  have hb : base 2 = 8/3 := by norm_num [base, Nat.choose]
  rw [hb]
  have h : exp (-(log 3*3/4)) = exp (log 3/4) / 3 := by
    rw [show -(log 3 * 3 / 4) = log 3 / 4 - log 3 by ring, exp_sub,
      exp_log (by norm_num : (0:ℝ) < 3)]
  norm_num [Fin.sum_univ_succ, edge, meanCost, square, centered]
  ring_nf at h ⊢
  rw [h]
  ring

private theorem three_comparison : oddBound 2 (log 3/2) < 0.50877991 * log 2 := by
  have hl := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  have hu := log_upper (n := 3) (d := 1) (x := 1098612290) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hl hu
  let X := log (base 2)
  let Y := log (budget 2 (log 3/2))
  have hx : 0 < X := log_pos (base_gt (by norm_num))
  have hy : 0 ≤ Y := log_nonneg (budget_ge (by norm_num) (by positivity))
  have hp : 0.719104483 * X < 2 * (0.50877991 * log 2) := by
    unfold X
    linarith [prefix_estimate]
  have hq : (1 - 0.719104483) * Y < 0.50877991 * log 2 := by
    unfold Y
    rw [three_budget, log_mul (base_pos _).ne' (exp_pos _).ne', log_exp]
    linarith [prefix_estimate]
  unfold oddBound
  norm_num only [Nat.cast_ofNat, show (2:ℝ)-1 = 1 by norm_num, one_mul]
  apply (div_lt_iff₀ (show 0 < 2*Y+X by positivity)).mpr
  change X*Y < _
  linarith [mul_le_mul_of_nonneg_right hp.le hy, mul_lt_mul_of_pos_right hq hx]

/-- Every length-n binary counting design identifying all three-element
subsets has at most 2^(0.50877991 n) items for all sufficiently large n. -/
public theorem three_design_rate : Claim.three_design_rate :=
  odd_design_rate (by decide) (by positivity) three_comparison

end TruthMines.Results.OddSums

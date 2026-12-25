module

public import TruthMines.Results.RobbinsRank.Statement
import TruthMines.Results.RobbinsRank.Hinges
import TruthMines.Results.RobbinsRank.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Proofs for Analytic Bounds in Robbins' Expected-Rank Problem
-/

namespace TruthMines.Results.RobbinsRank

noncomputable section

open Finset MeasureTheory Real

public theorem joint_loss : Claim.joint_loss := by
  intro x ws hw
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hw
    specialize ih hw.2
    have hu := loss_mono (show x - w ≤ x by linarith [hw.1])
      (List.sum_nonneg hw.2)
    simp only [List.map_cons, List.sum_cons]
    rw [← sub_sub]
    linarith

public theorem omitted : Claim.omitted := by
  intro x y z h h'
  unfold hinge
  apply max_le <;> linarith [le_max_left z 0, le_max_right z 0]

public theorem inside_panel : Claim.inside_panel := by
  intro ι _ t x y R q d r ht ht' hc hm n z hz hR h
  exact (sample_mono _ _ hz).trans
    ((common_crossing q d r ht ht' hc hm n _).trans
      (sample_chord q ht ht' hR h n n (Nat.cast_nonneg _)))

public theorem policy_comparison : Claim.policy_comparison := by
  intro μ D φ accept C U hd hφ hg hr hs hu
  let left := decide (D 2 ≤ C)
  have he (x : ℝ) : gain D accept C x ≤ residual D φ C x + side φ left x := by
    have hp : 0 ≤ residual D φ C x := le_max_right _ _
    have hq := hφ x
    by_cases hx : x ≤ 2
    · have h := hd hx
      by_cases hl : D 2 ≤ C
      · have hk : C - D x - φ x ≤ residual D φ C x := by
          simp only [residual, hx, ite_true]
          exact le_max_left _ _
        cases ha : accept x <;> simp only [gain, ha, hx, side, left, hl, decide_true, ite_true,
          Bool.false_eq_true, ite_false] <;> linarith
      · cases ha : accept x <;> simp [gain, ha, hx, side, left, hl] <;> linarith
    · have h := hd (le_of_not_ge hx)
      by_cases hl : D 2 ≤ C
      · cases ha : accept x <;> simp [gain, ha, hx, side, left, hl] <;> linarith
      · have hk : D x - C - φ x ≤ residual D φ C x := by
          simp only [residual, hx, ite_false]
          exact le_max_left _ _
        cases ha : accept x <;> simp [gain, ha, hx, side, left, hl] <;> linarith
  have hh := integral_mono hg (hr.add (hs left)) he
  rw [Pi.add_def, integral_add hr (hs left)] at hh
  linarith [hu left]

public theorem time_chord : Claim.time_chord := by
  intro a b c l r t ht ht'
  dsimp only
  apply le_trans _ (hinge_chord ht ht')
  apply hinge_mono
  have he := mul_le_mul_of_nonneg_right (neg_le_abs a) (mul_nonneg
    (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (r - l)))
  have hh := mul_le_mul_of_nonneg_right (show t * (1 - t) ≤ 1 / 4 by nlinarith [sq_nonneg (t - 1 / 2)])
    (mul_nonneg (abs_nonneg a) (sq_nonneg (r - l)))
  unfold quadratic blend
  linarith

public theorem weighted_chord : Claim.weighted_chord := by
  intro w₀ w₁ f₀ f₁ hw hf
  linarith [mul_nonneg (sub_nonneg.mpr hw) hf]

public theorem guard_constants : Claim.guard_constants := by
  have he : exp 1 < 68 / 25 := by linarith [exp_one_lt_d9]
  have h₁ : 9 / 25 < exp (-1) := by
    rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)]
    linarith
  have h₂ : 11 / 50 < exp (-(3 / 2)) := by
    rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)]
    have hh : exp (3 / 2) ^ 2 < (68 / 25) ^ 3 := by
      rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) * 1 by norm_num,
        exp_nat_mul]
      exact pow_lt_pow_left₀ he (exp_pos _).le (by decide)
    nlinarith [exp_pos (3 / 2)]
  apply max_lt <;> linarith

private lemma mean_low {θ x : ℝ} (ht' : θ ≤ 3 / 2) :
    min (2 - x) (7 / 8) ≤ meanJump x θ := by
  unfold meanJump
  rcases le_total θ x with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact (min_le_left _ _).trans (by nlinarith [sq_nonneg θ])
  · rw [max_eq_left (sub_nonneg.mpr h)]
    apply (min_le_right _ _).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (by linarith : 0 ≤ 9 / 2 - θ)]

public theorem late_left : Claim.late_left := by
  intro ρ θ x hr ht' hx hx'
  have hr' : 0 ≤ ρ := by linarith
  have hm := mean_low (x := x) ht'
  have ht0 := le_max_right (11 / 50 - (2 - x)) (0 : ℝ)
  have ht1 := le_max_left (11 / 50 - (2 - x)) (0 : ℝ)
  rcases le_total x 1 with h | h
  · have h₁ : 7 / 8 ≤ meanJump x θ := (le_min (by linarith) le_rfl).trans hm
    have h₂ : 28 / 27 - x + x ^ 2 / 3 ≤ 28 / 27 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₁ hr', mul_le_mul_of_nonneg_left h₂ hr',
      mul_nonneg hr' ht0]
  · have h₁ : 11 / 50 ≤ meanJump x θ + max (11 / 50 - (2 - x)) 0 := by
      rcases le_total (2 - x) (7 / 8) with hu | hu
      · rw [min_eq_left hu] at hm
        linarith
      · rw [min_eq_right hu] at hm
        linarith
    have h₂ : 28 / 27 - x + x ^ 2 / 3 ≤ 10 / 27 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₁ hr', mul_le_mul_of_nonneg_left h₂ hr']

public theorem late_right : Claim.late_right := by
  intro ρ θ d hr ht ht'
  have hu : 2 / 5 * (θ ^ 2 / 6) ≤ θ := by nlinarith
  have h : 2 / 5 * (-d - (1 / 40 + max (11 / 50 - d) 0)) +
      3 / 5 * (2 / 5) ^ 2 * (10 / 27 + d) ≤ -(1 / 25) := by
    linarith [le_max_left (11 / 50 - d) (0 : ℝ), le_max_right (11 / 50 - d) (0 : ℝ)]
  linarith [mul_le_mul_of_nonneg_left hu hr, mul_le_mul_of_nonneg_left h hr,
    le_max_right (11 / 50 - d) (0 : ℝ)]

public theorem combined_tails : Claim.combined_tails := by
  unfold Claim.combined_tails
  have he : exp (-10) < 1 / 20000 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    have hu := pow_lt_pow_left₀ (show 27 / 10 < exp 1 by linarith [exp_one_gt_d9])
      (by norm_num) (by decide : (10 : ℕ) ≠ 0)
    rw [← exp_nat_mul] at hu
    norm_num at hu
    linarith
  linarith [exp_lt_exp.mpr (by norm_num : -(27 / 2 : ℝ) < -10),
    exp_lt_exp.mpr (by norm_num : -(255 / 25 : ℝ) < -10)]

end

end TruthMines.Results.RobbinsRank

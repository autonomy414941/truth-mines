module

public import TruthMines.Results.BlackwellSharp.Forecasts

/-!
# Covering the error of the tangent at a fair input

For s large, b exp(−s/b) is well approximated away from one by its
tangent at one half. Its quadratic error is absorbed by the weighted
saving of the right's own prediction. Near one the cost can be as
large as exp(−s), and we use the full saving there.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical

open Converse

namespace Outer

def slope (s : ℝ) := exp (-2*s) * (1+2*s)

def line (s b : ℝ) := exp (-2*s)/2 + slope s * (b-1/2)

def premium (s e : ℝ) := exp (-s)/(log 2 - binEntropy e)

structure Range (s e : ℝ) : Prop where
  large : 1 ≤ s
  small : 16*(1+2*s)*exp (-s) ≤ 1
  middle : 32*s^2*exp (-e*s) ≤ 1
  pos : 0 < e
  half : e ≤ 1/2
  gap : binEntropy e < log 2

variable {s e b : ℝ}

theorem slope_pos (hs : 0 ≤ s) : 0 < slope s := by unfold slope; positivity

theorem Range.paid (h : Range s e) : exp (-s) ≤ premium s e := by
  have hh := binEntropy_nonneg h.pos.le (show e ≤ 1 by linarith [h.half])
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [premium,le_div_iff₀ (sub_pos.mpr h.gap)]
  exact mul_le_of_le_one_right (exp_pos _).le (by linarith)

theorem Range.slope_small (h : Range s e) : 16*slope s ≤ exp (-s) := by
  unfold slope
  have hh := mul_le_mul_of_nonneg_right h.small (exp_pos (-s)).le
  rw [mul_assoc,← exp_add,show -s + -s = -2*s by ring] at hh
  linarith

private theorem exp_tangent {z w : ℝ} (hz : z ≤ w) (hw : 0 ≤ w) :
    exp z ≤ 1 + z + z^2*exp w := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-z)) (exp_pos z).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h
  rcases le_total z 0 with hn | hp
  · linarith [mul_le_mul_of_nonpos_left (add_one_le_exp z) hn,
      mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr hw) (sq_nonneg z)]
  · linarith [mul_le_mul_of_nonneg_left h hp,
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hz) (sq_nonneg z)]

private theorem moderate (h : Range s e) (hb : 1/4 ≤ b) (hu : b < 1-e) :
    residual s b ≤ line s b + premium s e * (log 2 - (own e b).mean b) := by
  have hs : 0 < s := by linarith [h.large]
  have hp : 0 < b := by linarith
  let z := 2*s-s/b
  have hz : z ≤ (1-e)*s := by
    have hh : (1+e)*b ≤ 1 := by
      linarith [sq_nonneg e,mul_le_mul_of_nonneg_left hu.le (show 0 ≤ 1+e by linarith [h.pos])]
    have hc : (1+e)*s ≤ s/b := (le_div_iff₀ hp).mpr
      (by linarith [mul_le_mul_of_nonneg_left hh hs.le])
    unfold z
    linarith
  have hw : 0 ≤ (1-e)*s := mul_nonneg (by linarith [h.half]) hs.le
  have h₁ : residual s b = b*exp (-2*s)*exp z := by
    rw [residual,mul_assoc,← exp_add]
    unfold z
    congr 2
    ring
  have h₂ : b * exp (-2*s) * (1+z) = line s b := by
    unfold z line slope
    field_simp
    ring
  have h₃ : b * z^2 ≤ 16 * s^2 * (b-1/2)^2 := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,← sq,← mul_pow]
    have he : b*z = 2*s*(b-1/2) := by unfold z; field_simp
    rw [he]
    linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ s^2*(b-1/2)^2 by positivity)]
  have he : exp (-2*s)*exp ((1-e)*s) = exp (-s)*exp (-e*s) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [h₁,own_gap hu]
  refine (mul_le_mul_of_nonneg_left (exp_tangent hz hw) (by positivity :
    0 ≤ b*exp (-2*s))).trans ?_
  rw [mul_add,h₂]
  apply add_le_add le_rfl
  calc
    _ = b*z^2 * (exp (-s)*exp (-e*s)) := by rw [← he]; ring
    _ ≤ 16 * s^2 * (b-1/2)^2 * (exp (-s)*exp (-e*s)) :=
      mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ ≤ exp (-s) * ((b-1/2)^2/2) := by
      linarith [mul_le_mul_of_nonneg_left h.middle
        (show 0 ≤ exp (-s)*(b-1/2)^2 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right h.paid (by positivity)

private theorem small (h : Range s e) (hb : 0 ≤ b) (hu : b < 1/4) :
    residual s b ≤ line s b + premium s e * (log 2 - (own e b).mean b) := by
  have hs : 0 < s := by linarith [h.large]
  have hh : residual s b ≤ exp (-2*s)/2 := by
    rcases hb.eq_or_lt with rfl | hp
    · simp [residual]; positivity
    have he : -(s/b) ≤ -2*s := by
      rw [← neg_div,div_le_iff₀ hp]
      nlinarith
    exact (mul_le_mul (show b ≤ 1/2 by linarith) (exp_le_exp.mpr he) (exp_pos _).le
      (by norm_num)).trans_eq (by ring)
  rw [line,own_gap (by linarith [h.half])]
  have hw : 1/16 ≤ (b-1/2)^2 := by nlinarith
  have ht := h.paid
  linarith [h.slope_small,mul_nonneg (slope_pos hs.le).le hb,
    mul_le_mul_of_nonneg_left hw ((exp_pos _).le.trans ht)]

theorem residual_bound (h : Range s e) (hb : 0 ≤ b) (hu : b ≤ 1) :
    residual s b ≤ line s b + premium s e * (log 2 - (own e b).mean b) := by
  rcases lt_or_ge b (1-e) with ht | ht
  · rcases lt_or_ge b (1/4) with hw | hw
    · exact small h hb hw
    · exact moderate h hw ht
  have hs : 0 < s := by linarith [h.large]
  have hp : 0 < b := by linarith [h.half]
  have he : residual s b ≤ exp (-s) := by
    have hz : s ≤ s/b := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hs.le hu)
    exact (mul_le_of_le_one_left (exp_pos _).le hu).trans (exp_le_exp.mpr (neg_le_neg hz))
  have hv : 0 ≤ line s b := add_nonneg (by positivity) (mul_nonneg (slope_pos hs.le).le
    (by linarith [h.half]))
  have hd : premium s e * (log 2 - binEntropy e) = exp (-s) :=
    div_mul_cancel₀ _ (sub_pos.mpr h.gap).ne'
  rw [own,ite_eq_left ht]
  linarith [mul_le_mul_of_nonneg_left (leanOne_mean h.pos h.half ht)
    ((exp_pos _).le.trans h.paid)]

end Outer

end TruthMines.BMC.Corner.Sharp

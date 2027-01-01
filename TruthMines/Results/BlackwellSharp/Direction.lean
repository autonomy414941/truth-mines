module

public import TruthMines.Results.BlackwellSharp.Tangent

/-!
# A support bound at every sufficiently large slope

A reverse prediction with a small tilt cancels the slope of the
forward tangent. This gives a constant simultaneous upper bound, for
either value of the left input, across the full frequency interval.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel (ln2_pos)
open scoped Classical

open Converse

namespace Outer

def price (s : ℝ) := (s+slope s/2) / log 2

def ceiling (s e : ℝ) :=
  (price s + premium s e) * log 2 + exp (-2*s)/2 + (slope s)^2

variable {s e b : ℝ}

theorem Range.price_ge (h : Range s e) : 1 ≤ price s := by
  rw [price,le_div_iff₀ ln2_pos]
  linarith [slope_pos (show 0 ≤ s by linarith [h.large]),h.large,
    log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem Range.price_eq (s : ℝ) : price s*log 2 = s+slope s/2 :=
  div_mul_cancel₀ _ ln2_pos.ne'

theorem Range.tilt_ok (h : Range s e) : (tilt (slope s/(2*price s))).Kraft := by
  have hs : 0 ≤ s := by linarith [h.large]
  have ha := slope_pos hs
  have hp := h.price_ge
  have ht := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  apply tilt_kraft
  · exact le_trans (by norm_num : (-1:ℝ)/2 ≤ 0) (by positivity)
  rw [div_le_iff₀ (by linarith : 0 < 2*price s)]
  linarith [h.slope_small]

theorem reverse_estimate (h : Range s e) (b : ℝ) :
    price s * (tilt (slope s/(2*price s))).mean b ≤ s + slope s * (1-b) + (slope s)^2 := by
  have hp : 0 < price s := zero_lt_one.trans_le h.price_ge
  have he : price s * (tilt (slope s/(2*price s))).mean b =
      price s * log 2 + (slope s)^2/(2*price s) + slope s/2*(1-2*b) := by
    rw [tilt_mean]
    field_simp
  have ha : (slope s)^2/(2*price s) ≤ (slope s)^2 :=
    div_le_self (sq_nonneg _) (by linarith [h.price_ge])
  rw [he,Range.price_eq]
  linarith

theorem price_rule (h : Range s e) : Nonempty (Support (premium s e) (price s) (ceiling s e)) := by
  refine ⟨tilt (slope s/(2*price s)),forecasts s e,h.tilt_ok,
    (fun b hb hu ↦ ⟨own_kraft h.pos h.half hb hu,odds_kraft _⟩),?_⟩
  intro b hb hu u
  have hs : 0 ≤ s := by linarith [h.large]
  have hr := residual_bound h hb hu
  unfold line at hr
  have hv := odds_loss hs hb u
  unfold ceiling
  rw [add_mul,Range.price_eq]
  cases u <;> simp only [forecasts,Bool.false_eq_true,ite_true,ite_false] at hv ⊢
  · linarith [sq_nonneg (slope s),mul_le_of_le_one_right (slope_pos hs).le hu]
  · linarith [reverse_estimate h b]

theorem operational (h : Range s e) {a : ℝ} (hr : Rates a ((1-exp (-2*s))*log 2) 1) :
    a ≤ exp (-2*s) * (s + slope s/2 + premium s e*log 2) +
      exp (-2*s)/2 + (slope s)^2 := by
  obtain ⟨r⟩ := price_rule h
  have hν := (exp_pos _).le.trans h.paid
  have hp := zero_le_one.trans h.price_ge
  have hc : 0 ≤ ceiling s e := by unfold ceiling; have := ln2_pos; positivity
  have hh := r.line hν hp hc hr
  unfold ceiling at hh
  linarith [congrArg (fun z ↦ exp (-2*s)*z) (Range.price_eq s)]

theorem entropy_estimate (s : ℝ) (hs : 0 < s) :
    exp (-2*s) * (1+2*s) - (exp (-2*s))^2 ≤ binEntropy (exp (-2*s)) := by
  have he : exp (-2*s) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hl := log_le_sub_one_of_pos (show 0 < 1-exp (-2*s) by linarith)
  rw [entropy_formula,log_exp]
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 - exp (-2*s) by linarith)]

def remainder (s : ℝ) := 2 * (1+2*s)^2 * exp (-s)

theorem upper_price (h : Range s e) {a : ℝ} (hr : Rates a ((1-exp (-2*s))*log 2) 1) :
    a ≤ binEntropy (exp (-2*s))/2 +
      (log 2/(log 2-binEntropy e)+remainder s)*exp (-2*s)*exp (-s) := by
  have hs : 0 < s := by linarith [h.large]
  have hg : exp (-2*s) ≤ slope s :=
    le_mul_of_one_le_right (exp_pos _).le (by linarith)
  have hp := exp_pos (-2*s)
  have he : remainder s * exp (-2*s) * exp (-s) = 2*(slope s)^2 := by
    rw [remainder,slope]
    have h₁ : exp (-s)*exp (-s) = exp (-2*s) := by rw [← exp_add]; congr 1; ring
    linear_combination 2 * (1+2*s)^2 * exp (-2*s) * h₁
  have hv : log 2/(log 2-binEntropy e)*exp (-2*s)*exp (-s) =
      exp (-2*s)*(premium s e * log 2) := by unfold premium; ring
  rw [add_mul,add_mul,hv,he]
  linarith [operational h hr,entropy_estimate s hs,
    mul_le_mul_of_nonneg_left hg hp.le,mul_le_mul_of_nonneg_right hg (slope_pos hs.le).le]

end Outer

end TruthMines.BMC.Corner.Sharp

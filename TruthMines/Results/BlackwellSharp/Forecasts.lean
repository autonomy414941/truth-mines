module

public import TruthMines.Results.BlackwellSharp.Prices
public import TruthMines.Results.BlackwellCorner.Balance

/-!
# Predictions for a one-way corner

Use a slightly tilted fair prediction at the left. On the right
predict a silence with odds exp(−s/b), where b is the observed input
frequency and s is large. For the right's own input a quadratic
saving near the fair point suffices. Near b = 1 use a fixed, nearly
deterministic prediction to save almost the full bit.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical

open Converse

namespace Outer

variable {b t e s : ℝ}

def tilt (t : ℝ) : Loss := ⟨log 2 + t + 2*t^2,log 2 - t + 2*t^2⟩

private theorem tilted (h : -1/2 ≤ t) :
    exp (-(log 2 - t + 2*t^2)) ≤ (1+t)/2 := by
  have hp : 0 < 1+t := by linarith
  rw [← le_log_iff_exp_le (by positivity),log_div hp.ne' (by norm_num)]
  have hh := cross hp one_pos
  rw [log_one] at hh
  have hb : (1+t) * (t - 2*t^2) ≤ (1+t) * log (1+t) := by
    linarith [mul_nonneg (show 0 ≤ 1+2*t by linarith) (sq_nonneg t)]
  linarith [(mul_le_mul_iff_right₀ hp).mp hb]

theorem tilt_kraft (h : -1/2 ≤ t) (h' : t ≤ 1/2) : (tilt t).Kraft := by
  have h₀ := tilted (t := -t) (by linarith)
  rw [sub_neg_eq_add,neg_sq] at h₀
  unfold Loss.Kraft tilt
  dsimp only
  linarith [tilted h]

theorem tilt_mean (t b : ℝ) : (tilt t).mean b = log 2 + 2*t^2 + t*(1-2*b) := by
  simp only [Loss.mean,tilt]
  ring

def leanOne (e : ℝ) : Loss := ⟨-log e,-log (1-e)⟩

theorem leanOne_kraft (he : 0 < e) (hu : e ≤ 1/2) : (leanOne e).Kraft := by
  simp only [Loss.Kraft,leanOne,neg_neg,exp_log he,exp_log (show 0 < 1-e by linarith)]
  linarith

theorem leanOne_mean (he : 0 < e) (hu : e ≤ 1/2) (hb : 1-e ≤ b) :
    (leanOne e).mean b ≤ binEntropy e := by
  have hh := log_le_log he (show e ≤ 1-e by linarith)
  simp only [entropy_formula,Loss.mean,leanOne]
  linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hh)]

def own (e b : ℝ) := if 1-e ≤ b then leanOne e else tilt ((b-1/2)/2)

theorem own_kraft (he : 0 < e) (hu : e ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (own e b).Kraft := by
  unfold own
  split
  · exact leanOne_kraft he hu
  · exact tilt_kraft (by linarith) (by linarith)

theorem own_gap (h : b < 1-e) :
    log 2 - (own e b).mean b = (b-1/2)^2/2 := by
  rw [own,ite_eq_right (not_le.mpr h),tilt_mean]
  ring

def odds (t : ℝ) : Loss := ⟨t + log (1+exp (-t)),log (1+exp (-t))⟩

theorem odds_kraft (t : ℝ) : (odds t).Kraft := by
  have h : 0 < 1 + exp (-t) := by positivity
  simp only [Loss.Kraft,odds,neg_add,exp_add,exp_neg (log _),exp_log h]
  rw [← add_one_mul,add_comm]
  exact (mul_inv_cancel₀ h.ne').le

def residual (s b : ℝ) := b * exp (-(s/b))

theorem odds_loss (hs : 0 ≤ s) (hb : 0 ≤ b) (u : Bool) :
    b * (odds (s/b)).atBit u ≤ residual s b + if u then 0 else s := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < 1 + exp (-(s/b)) by positivity)) hb
  have h' : b * (s/b) ≤ s := by
    rcases hb.eq_or_lt with rfl | hp
    · simpa using hs
    · exact (mul_div_cancel₀ _ hp.ne').le
  cases u <;> simp only [Loss.atBit,odds,residual,Bool.false_eq_true,ite_true,ite_false] <;> linarith

def forecasts (s e b : ℝ) : Forecast := ⟨own e b,odds (s/b)⟩

end Outer

end TruthMines.BMC.Corner.Sharp

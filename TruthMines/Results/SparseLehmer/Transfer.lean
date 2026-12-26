module

public import TruthMines.Results.SparseLehmer.Energy

/-!
# Transfer between two angular smoothing scales

A chord at radius `exp (-t)` has squared pair factor
`exp (-2t) * (X + (exp t - exp (-t))²)`, where `X` is the squared
distance on the circle. An elementary three-point comparison of logarithms
allows transfer to a much smaller smoothing parameter at logarithmic cost.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Core.NumberTheory.MahlerMeasure.LogKernel Real Finset
open scoped ComplexConjugate

private lemma log_three {x a b c L : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hab : a ≤ b)
    (hbc : 2 * b ≤ c) (hL : 1 + (log b - log a) ≤ L) :
    log (x + b) - log (x + a) ≤ 2 * L * (log (x + c) - log (x + b)) := by
  have hb := ha.trans_le hab
  have hxa : 0 < x + a := by positivity
  have hxb : 0 < x + b := by positivity
  have hxc : 0 < x + c := by linarith
  have hL0 : 0 ≤ L := by linarith [log_le_log ha hab]
  have h1 : (x + a) * (log (x + b) - log (x + a)) ≤ b - a := by
    have := log_le_sub_one_of_pos (div_pos hxb hxa)
    rw [log_div hxb.ne' hxa.ne', le_sub_iff_add_le, le_div_iff₀ hxa] at this
    nlinarith
  have h2 : log (x + b) - log (x + a) ≤ log b - log a := by
    rw [← log_div hxb.ne' hxa.ne', ← log_div hb.ne' ha.ne']
    apply log_le_log (div_pos hxb hxa)
    rw [div_le_div_iff₀ hxa ha]
    nlinarith
  have h3 := log_le_log hxa (add_le_add_right hab x)
  have hlo : (x + b) * (log (x + b) - log (x + a)) ≤ b * L := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hb.le, mul_le_mul_of_nonneg_left hL hb.le]
  have h4 : b / (x + b) / 2 ≤ log (x + c) - log (x + b) := by
    let r := b / (x + b)
    have hr : 0 < r := div_pos hb hxb
    have hr1 : r ≤ 1 := (div_le_one hxb).mpr (by linarith)
    rw [← log_div hxc.ne' hxb.ne']
    calc
      _ ≤ 2 * r / (r + 2) := by
        change r / 2 ≤ _
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      _ ≤ log (1 + r) := le_log_one_add_of_nonneg hr.le
      _ ≤ _ := by
        apply log_le_log (by positivity)
        rw [le_div_iff₀ hxb]
        dsimp [r]
        rw [add_mul, div_mul_cancel₀ _ hxb.ne']
        linarith
  calc
    _ ≤ 2 * L * (b / (x + b) / 2) := by
      rw [show 2 * L * (b / (x + b) / 2) = b * L / (x + b) by ring, le_div_iff₀ hxb]
      rwa [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

private def gap (t : ℝ) : ℝ := (exp t - exp (-t)) ^ 2

private lemma gap_lower {t : ℝ} (ht : 0 < t) : t ^ 2 ≤ gap t := by
  apply pow_le_pow_left₀ ht.le
  linarith [add_one_le_exp t, exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)]

private lemma gap_pos {t : ℝ} (ht : 0 < t) : 0 < gap t := (pow_pos ht _).trans_le (gap_lower ht)

private lemma gap_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : gap a ≤ gap b := by
  apply pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_exp.mpr (by linarith : -a ≤ a)))
  exact sub_le_sub (exp_le_exp.mpr hab) (exp_le_exp.mpr (neg_le_neg hab))

private lemma gap_double (t : ℝ) : 2 * gap t ≤ gap (2 * t) := by
  have he : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h' : (2 : ℝ) ≤ (exp t + exp (-t)) ^ 2 := by nlinarith [sq_nonneg (exp t - exp (-t))]
  have hh : exp (2 * t) - exp (-(2 * t)) = (exp t + exp (-t)) * (exp t - exp (-t)) := by
    rw [two_mul, neg_add, exp_add, exp_add]
    ring
  rw [gap, gap, hh, mul_pow]
  exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)

private lemma gap_upper {t : ℝ} (ht : 0 < t) :
    gap t ≤ (2 * t * exp t) ^ 2 := by
  apply pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_exp.mpr (by linarith : -t ≤ t)))
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(2 * t))) (exp_pos t).le
  rw [← exp_add, show -(2 * t) + t = -t by ring] at h
  linarith

private lemma log_gap {a b m : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2)
    (hm : 1 ≤ log m) (hm' : 0 < m) (hr : b ≤ m ^ 4 * a) :
    1 + (log (gap b) - log (gap a)) ≤ 16 * log m := by
  have hb' := ha.trans_le hab
  have hlo := log_le_log (pow_pos ha 2) (gap_lower ha)
  have hhi := log_le_log (gap_pos hb') (gap_upper hb')
  have hratio := log_le_log hb' hr
  rw [log_pow] at hlo
  rw [log_pow, log_mul (by positivity) (exp_pos b).ne', log_mul (by norm_num) hb'.ne',
    log_exp] at hhi
  rw [log_mul (by positivity) ha.ne', log_pow] at hratio
  norm_num at hlo hhi hratio
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma chord_exact {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : ℝ) :
    (exp t * ‖1 - ((exp (-t) : ℂ) * x) * conj ((exp (-t) : ℂ) * y)‖) ^ 2 =
      ‖x - y‖ ^ 2 + gap t := by
  have he : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hid : (exp t : ℂ) * (1 - ((exp (-t) : ℂ) * x) * conj ((exp (-t) : ℂ) * y)) =
      (exp t : ℂ) - (exp (-t) : ℂ) * (x * conj y) := by
    rw [map_mul, Complex.conj_ofReal, mul_sub, mul_one]
    have he' : (exp t : ℂ) * exp (-t) = 1 := by rw [← Complex.ofReal_mul, he]; norm_num
    linear_combination -(exp (-t) : ℂ) * x * conj y * he'
  have hn : ‖(exp t : ℂ)‖ = exp t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos t)]
  rw [← hn, ← norm_mul, hid, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
    Complex.normSq_sub]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_conj]
  simp only [Complex.normSq_eq_norm_sq, hx, hy, Complex.re_ofReal_mul, Complex.conj_re, gap]
  linear_combination 2 * (1 - (x * conj y).re) * he

private lemma angular_formula {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    kernel (↑(exp (-t)) * x) (↑(exp (-t)) * y) =
      t - log (‖x - y‖ ^ 2 + gap t) / 2 := by
  have hn := norm_ne_zero_iff.mpr (kernel_ne (norm_radius ht hx) (norm_radius ht hy))
  rw [kernel, ← chord_exact hx hy, log_pow, log_mul (exp_pos t).ne' hn, log_exp]
  push_cast
  ring

private lemma transfer_pair {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {a b m : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2)
    (hm : 1 ≤ log m) (hm' : 0 < m) (hr : b ≤ m ^ 4 * a) :
    kernel (↑(exp (-a)) * x) (↑(exp (-a)) * y) ≤
      kernel (↑(exp (-b)) * x) (↑(exp (-b)) * y) + 32 * log m *
        (kernel (↑(exp (-b)) * x) (↑(exp (-b)) * y) -
         kernel (↑(exp (-(2 * b))) * x) (↑(exp (-(2 * b))) * y) + b) := by
  have hb' := ha.trans_le hab
  rw [angular_formula hx hy ha, angular_formula hx hy hb', angular_formula hx hy (by positivity)]
  have he := log_three (sq_nonneg ‖x - y‖) (gap_pos ha) (gap_mono ha hab) (gap_double b)
    (log_gap ha hab hb hm hm' hr)
  linarith

theorem transfer_circleEnergy {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (hf : ∀ x ∈ s, ‖f x‖ = 1) {a b m : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2)
    (hm : 1 ≤ log m) (hm' : 0 < m) (hr : b ≤ m ^ 4 * a) :
    circleEnergy s f a ≤ circleEnergy s f b + 32 * log m *
      (circleEnergy s f b + (#s : ℝ) ^ 2 * b) := by
  have h := sum_le_sum (s := s) fun x hx ↦ sum_le_sum (s := s) fun y hy ↦
    transfer_pair (hf x hx) (hf y hy) ha hab hb hm hm' hr
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  have h2 := circleEnergy_nonneg (show 0 < 2 * b by linarith) hf
  unfold circleEnergy energy at h2 ⊢
  linarith [mul_nonneg (show 0 ≤ log m by linarith) h2]

end TruthMines.Results.SparseLehmer

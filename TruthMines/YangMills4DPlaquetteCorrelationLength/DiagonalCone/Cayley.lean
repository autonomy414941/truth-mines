module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Holomorphic tests for the lattice spectral cone
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone

open Complex
open scoped Real

/-- Map the open unit disk to the right half-plane. -/
def cayley (v : ℂ) : ℂ := (1 + v) / (1 - v)

theorem cayley_re (v : ℂ) :
    (cayley v).re = (1 - ‖v‖ ^ 2) / Complex.normSq (1 - v) := by
  rw [cayley, div_re, ← add_div]
  congr 1
  simp only [add_re, sub_re, add_im, sub_im, one_im, one_re]
  nlinarith [sq_norm_sub_sq_re v]

theorem cayley_im (v : ℂ) :
    (cayley v).im = (2 * v.im) / Complex.normSq (1 - v) := by
  rw [cayley, div_im, ← sub_div]
  congr 1
  simp only [add_re, sub_re, add_im, sub_im, one_im, one_re]
  ring

theorem sub_ne_zero_of_norm_lt {v : ℂ} (hv : ‖v‖ < 1) : 1 - v ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hv
  exact hv.false

theorem cayley_pos {v : ℂ} (hv : ‖v‖ < 1) : 0 < (cayley v).re := by
  rw [cayley_re, normSq_eq_norm_sq]
  exact div_pos (by nlinarith [norm_nonneg v])
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_norm_lt hv)) _)

theorem cayley_slit {v : ℂ} (hv : ‖v‖ < 1) : cayley v ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inl (cayley_pos hv))

theorem arg_sq_nonneg {z : ℂ} (hz : |z.arg| ≤ π / 4) :
    z.im ^ 2 ≤ z.re ^ 2 := by
  by_cases h : z = 0
  · simp [h]
  have he := Real.cos_nonneg_of_mem_Icc (x := 2 * z.arg)
    ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩
  rw [Real.cos_two_mul, cos_arg h, div_pow] at he
  have hpos : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr h) _
  have hle : 1 ≤ 2 * z.re ^ 2 / ‖z‖ ^ 2 := by rw [mul_div_assoc]; linarith
  nlinarith [(le_div_iff₀ hpos).mp hle, sq_norm_sub_sq_re z]

/-- Squaring a point in the 45-degree Cayley sector gives the sharp lattice cone. -/
theorem cone_of_arg_cayley {v : ℂ} (hv : ‖v‖ < 1) (ha : |(cayley v).arg| ≤ π / 4) :
    2 * (‖v^2‖ - (v^2).re) ≤ (1 - ‖v^2‖)^2 := by
  have h := arg_sq_nonneg ha
  rw [cayley_re, cayley_im, div_pow, div_pow] at h
  have hp : 0 < Complex.normSq (1 - v) ^ 2 := by
    rw [normSq_eq_norm_sq]
    exact pow_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_norm_lt hv)) _) _
  have hh := (div_le_div_iff_of_pos_right hp).mp h
  rw [norm_pow, sq v, mul_re]
  nlinarith [sq_norm_sub_sq_re v]

/-- The even sum of the two oscillatory powers of the Cayley transform.
It is bounded by 2 on the real diameter and grows exponentially off it. -/
def wave (t : ℝ) (v : ℂ) : ℂ :=
  exp (t * log (cayley v) * I) + exp (-(t * log (cayley v) * I))

theorem wave_even (t : ℝ) (v : ℂ) (hv : ‖v‖ < 1) : wave t (-v) = wave t v := by
  have he : cayley (-v) = (cayley v)⁻¹ := by simp [cayley, sub_eq_add_neg]
  rw [wave, wave, he, log_inv _ (slitPlane_arg_ne_pi (cayley_slit hv)),
    mul_neg, neg_mul, neg_neg, add_comm]

theorem wave_holomorphic (t : ℝ) : DifferentiableOn ℂ (wave t) (Metric.ball 0 1) := by
  intro v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hd : DifferentiableAt ℂ cayley v :=
    (differentiableAt_const 1 |>.add differentiableAt_id).div
      (differentiableAt_const 1 |>.sub differentiableAt_id) (sub_ne_zero_of_norm_lt hv)
  have h := ((hd.clog (cayley_slit hv)).const_mul (t : ℂ)).mul_const I
  exact (h.cexp.add h.neg.cexp).differentiableWithinAt

theorem wave_le {t : ℝ} (ht : 0 ≤ t) (v : ℂ) :
    ‖wave t v‖ ≤ 2 * Real.exp (t * |(cayley v).arg|) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_exp, norm_exp, neg_re, mul_I_re, im_ofReal_mul, log_im, neg_neg, two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) ht))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) ht))

theorem wave_ge {t : ℝ} (ht : 0 ≤ t) (v : ℂ) :
    Real.exp (t * |(cayley v).arg|) ≤ ‖wave t v‖ + 1 := by
  let w := t * log (cayley v) * I
  have h₁ : ‖exp w‖ = Real.exp (-(t * (cayley v).arg)) := by
    rw [norm_exp]; simp [w, log_im]
  have h₂ : ‖exp (-w)‖ = Real.exp (t * (cayley v).arg) := by
    rw [norm_exp, neg_re]; simp [w, log_im]
  rcases le_total 0 (cayley v).arg with ha | ha
  · rw [abs_of_nonneg ha, ← h₂]
    have h : ‖exp w‖ ≤ 1 := h₁.trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg ht ha)))
    have hh := norm_sub_norm_le (exp (-w)) (-exp w)
    rw [norm_neg, sub_neg_eq_add, add_comm] at hh
    exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl h)
  · rw [abs_of_nonpos ha, mul_neg, ← h₁]
    have h : ‖exp (-w)‖ ≤ 1 := h₂.trans_le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht ha))
    have hh := norm_sub_norm_le (exp w) (-exp (-w))
    rw [norm_neg, sub_neg_eq_add] at hh
    exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl h)

end TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone

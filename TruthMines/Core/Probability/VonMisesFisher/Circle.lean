/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Sharp circle Wirtinger inequality

The real angular estimate on a circle of circumference 2π is a
direct consequence of Mathlib's Fourier coefficient differentiation
and Parseval on an interval.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Set Filter _root_.MeasureTheory intervalIntegral AddCircle
open scoped Real Topology ENNReal

noncomputable section

private theorem memLp_two_on_period_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
  have hK : IsCompact (Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x ⟨hx.1.le,hx.2⟩)

/-- Mean-zero Wirtinger inequality on one full period. -/
theorem circle_wirtinger_complex {f f' : ℝ → ℂ}
    (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hperiod : f (2 * Real.pi) = f 0)
    (hzero : (∫ x in 0..2 * Real.pi, f x) = 0) :
    (∫ x in 0..2 * Real.pi, ‖f x‖ ^ 2) ≤
      ∫ x in 0..2 * Real.pi, ‖f' x‖ ^ 2 := by
  have hab : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsum := hasSum_sq_fourierCoeffOn hab (memLp_two_on_period_of_continuous hf)
  have hsum' := hasSum_sq_fourierCoeffOn hab (memLp_two_on_period_of_continuous hf')
  have hcoef₀ : fourierCoeffOn hab f 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp [hzero]
  have hcoef : ∀ n : ℤ, n ≠ 0 →
      fourierCoeffOn hab f' n = Complex.I * (n : ℂ) * fourierCoeffOn hab f n := by
    intro n hn
    have h := fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hd x)
      (hf'.intervalIntegrable _ _)
    simp only [hperiod, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero,
      Complex.ofReal_mul, Complex.ofReal_ofNat, one_div] at h
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hD : (-2 * (Real.pi : ℂ) * Complex.I * n) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hn'
    have hd' := (eq_inv_mul_iff_mul_eq₀ hD).mp h
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hπ)
    linear_combination hd'
  have hle : ∀ n : ℤ,
      ‖fourierCoeffOn hab f n‖ ^ 2 ≤ ‖fourierCoeffOn hab f' n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst n
      rw [hcoef₀, norm_zero, zero_pow (by decide)]
      exact sq_nonneg _
    · rw [hcoef n hn, norm_mul, norm_mul, Complex.norm_I, one_mul]
      have hnabs : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast (show (1 : ℤ) ≤ |n| by
          by_cases hp : 0 ≤ n
          · rw [abs_of_nonneg hp]; omega
          · rw [abs_of_neg (lt_of_not_ge hp)]; omega)
      exact pow_le_pow_left₀ (norm_nonneg _) (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hnabs (norm_nonneg (fourierCoeffOn hab f n))) 2
  have h := hsum.summable.tsum_le_tsum hle hsum'.summable
  rw [hsum.tsum_eq, hsum'.tsum_eq] at h
  simpa only [smul_eq_mul, sub_zero,
    mul_le_mul_iff_of_pos_left (inv_pos.mpr hab)] using h

/-- The real-valued version used for angular derivatives. -/
theorem circle_wirtinger {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hperiod : f (2 * Real.pi) = f 0)
    (hzero : (∫ x in 0..2 * Real.pi, f x) = 0) :
    (∫ x in 0..2 * Real.pi, f x ^ 2) ≤
      ∫ x in 0..2 * Real.pi, deriv f x ^ 2 := by
  let g : ℝ → ℂ := fun x => (f x : ℂ)
  let g' : ℝ → ℂ := fun x => ((deriv f x : ℝ) : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp hf.continuous
  have hg' : Continuous g' := Complex.continuous_ofReal.comp hf.continuous_deriv_one
  have hd : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    have h : HasDerivAt f (deriv f x) x := (hf.differentiable (by norm_num) x).hasDerivAt
    exact h.ofReal_comp
  have hper : g (2 * Real.pi) = g 0 := by simp [g,hperiod]
  have hz : (∫ x in 0..2 * Real.pi, g x) = 0 := by
    change (∫ x in 0..2 * Real.pi, (f x : ℂ)) = 0
    rw [intervalIntegral.integral_ofReal, hzero, Complex.ofReal_zero]
  simpa only [g,g',Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    circle_wirtinger_complex hg hg' hd hper hz

end
end TruthMines.Core.Probability.VonMisesFisher

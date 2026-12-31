/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.Statement
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bounded continuum Brillouin covariance integrands

The projected expression in the frozen statement is a bounded
nonnegative function even at the exceptional zeros of its
denominator. Its uniform estimate uses the actual antisymmetric
Fourier coefficients and the exact wavevector norm identity.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal ComplexConjugate

theorem brillouinWavehat_normSq (q : Fin 4→ℝ) (i : Fin 4) :
    Complex.normSq (brillouinWavehat q i)=4*(Real.sin (q i/2))^2 := by
  unfold brillouinWavehat
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have h := Real.sin_sq_add_cos_sq (q i)
  have hc := Real.cos_two_mul_eq_one_sub (q i/2)
  rw [show 2*(q i/2)=q i by ring] at hc
  nlinarith

theorem brillouinMomentumSq_eq_sum_normSq (q : Fin 4→ℝ) :
    brillouinMomentumSq q=∑ i, Complex.normSq (brillouinWavehat q i) := by
  simp [brillouinMomentumSq,brillouinWavehat_normSq]

theorem brillouinMomentumSq_nonneg (q : Fin 4→ℝ) : 0≤brillouinMomentumSq q :=
  sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)

theorem complex_normSq_sum_star_mul_le {ι : Type*} [Fintype ι]
    (a b : ι→ℂ) :
    Complex.normSq (∑ i, star (a i)*b i)≤
      (∑ i, Complex.normSq (a i))*(∑ i, Complex.normSq (b i)) := by
  have h : ‖∑ i, star (a i)*b i‖≤∑ i, ‖a i‖*‖b i‖ := by
    simpa only [norm_mul,norm_star] using norm_sum_le Finset.univ (fun i ↦ star (a i)*b i)
  calc
    _ = ‖∑ i, star (a i)*b i‖^2 := Complex.normSq_eq_norm_sq _
    _ ≤ (∑ i, ‖a i‖*‖b i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ (∑ i, ‖a i‖^2)*(∑ i, ‖b i‖^2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [Complex.normSq_eq_norm_sq]

/-- The exact projected quadratic numerator divided by the actual
lattice Laplacian symbol. The totalized value is zero at a zero
momentum symbol. -/
def brillouinProjectedQuadratic (q : Fin 4→ℝ) (Z : Fin 4→Fin 4→ℂ) : ℝ :=
  (1/brillouinMomentumSq q)*
    ∑ ν, Complex.normSq (∑ μ, star (brillouinWavehat q μ)*Z μ ν)

theorem brillouinProjectedQuadratic_nonneg (q : Fin 4→ℝ) (Z : Fin 4→Fin 4→ℂ) :
    0≤brillouinProjectedQuadratic q Z :=
  mul_nonneg (div_nonneg zero_le_one (brillouinMomentumSq_nonneg q))
    (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

theorem brillouinProjectedQuadratic_le (q : Fin 4→ℝ) (Z : Fin 4→Fin 4→ℂ) :
    brillouinProjectedQuadratic q Z≤∑ ν,∑ μ,Complex.normSq (Z μ ν) := by
  have hN : 0≤∑ ν,∑ μ,Complex.normSq (Z μ ν) :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  by_cases hzero : brillouinMomentumSq q=0
  · simpa [brillouinProjectedQuadratic,hzero] using hN
  have hp : 0<brillouinMomentumSq q :=
    lt_of_le_of_ne (brillouinMomentumSq_nonneg q) (Ne.symm hzero)
  unfold brillouinProjectedQuadratic
  calc
    _ ≤ (1/brillouinMomentumSq q)*(∑ ν, brillouinMomentumSq q*∑ μ,Complex.normSq (Z μ ν)) := by
      apply mul_le_mul_of_nonneg_left
      · exact sum_le_sum fun ν _ ↦ by
          rw [brillouinMomentumSq_eq_sum_normSq]
          exact complex_normSq_sum_star_mul_le (brillouinWavehat q) (fun μ ↦ Z μ ν)
      · positivity
    _ = _ := by rw [← Finset.mul_sum]; field_simp [hp.ne']

theorem antisymPlaquetteFourierZ4_norm_le (supp : Finset SiteZ4)
    (c : SiteZ4→Fin 4→Fin 4→ℝ) (q : Fin 4→ℝ) (μ ν : Fin 4) :
    ‖antisymPlaquetteFourierZ4 supp c q μ ν‖≤∑ x∈supp, |c x μ ν-c x ν μ| := by
  unfold antisymPlaquetteFourierZ4
  calc
    _ ≤ ∑ x∈supp, ‖((c x μ ν-c x ν μ:ℝ):ℂ)*
      Complex.exp (-((∑ γ : Fin 4, q γ*(x γ:ℝ):ℝ):ℂ)*Complex.I)‖ := norm_sum_le _ _
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      try simp

theorem brillouinFreeKernel_bounded (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ)
    (q : Fin 4→ℝ) :
    brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp c q)≤
      ∑ ν,∑ μ,(∑ x∈supp, |c x μ ν-c x ν μ|)^2 := by
  refine (brillouinProjectedQuadratic_le _ _).trans ?_
  apply sum_le_sum
  intro ν _
  apply sum_le_sum
  intro μ _
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (antisymPlaquetteFourierZ4_norm_le supp c q μ ν) 2

theorem measurable_brillouinFreeKernel (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    Measurable (fun q ↦ brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp c q)) := by
  unfold brillouinProjectedQuadratic
  have hq : Continuous brillouinMomentumSq := by unfold brillouinMomentumSq; fun_prop
  have hN : Continuous (fun q ↦ ∑ ν : Fin 4, Complex.normSq
      (∑ μ : Fin 4, star (brillouinWavehat q μ)*antisymPlaquetteFourierZ4 supp c q μ ν)) := by
    unfold brillouinWavehat antisymPlaquetteFourierZ4
    fun_prop
  exact (measurable_const.div hq.measurable).mul hN.measurable

theorem brillouinFreeKernel_integrableOn (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    IntegrableOn (fun q ↦ brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp c q))
      brillouinZone4D := by
  have hV : volume brillouinZone4D<∞ := by
    unfold brillouinZone4D
    rw [volume_pi_pi]
    simp only [Real.volume_Icc]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict brillouinZone4D) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  apply Integrable.of_bound (measurable_brillouinFreeKernel supp c).aestronglyMeasurable
    (∑ ν,∑ μ,(∑ x∈supp, |c x μ ν-c x ν μ|)^2)
  exact Filter.Eventually.of_forall fun q ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (brillouinProjectedQuadratic_nonneg _ _)]
    exact brillouinFreeKernel_bounded supp c q

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening

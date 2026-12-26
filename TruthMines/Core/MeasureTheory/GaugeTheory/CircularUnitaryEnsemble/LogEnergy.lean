/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LogKernelBoundary
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Logarithmic energy of circle probabilities

The radial logarithmic energy is conditionally negative definite on
differences of probabilities. Continuous log potentials of atomless
measures are recovered uniformly by the corrected radial kernels.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

def logPotential (μ : Measure (UN 1)) (u : UN 1) : ℝ :=
  ∫ v, circleLogKernel u v ∂μ

def regularPotential (μ : Measure (UN 1)) (r : ℝ) (u : UN 1) : ℝ :=
  ∫ v, regularLogKernel r u v ∂μ

def polynomialPotential (μ : Measure (UN 1)) (r : ℝ) (m : ℕ) (u : UN 1) : ℝ :=
  ∫ v, regularLogPolynomial r m u v ∂μ

def regularEnergy (μ ν : Measure (UN 1)) (r : ℝ) : ℝ :=
  ∫ u, regularPotential ν r u ∂μ

def polynomialEnergy (μ ν : Measure (UN 1)) (r : ℝ) (m : ℕ) : ℝ :=
  ∫ u, polynomialPotential ν r m u ∂μ

theorem continuous_regularPotential (μ : Measure (UN 1)) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0≤r) (hr1 : r<1) : Continuous (regularPotential μ r) := by
  unfold regularPotential
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous
      (μ:=μ) (s:=Set.univ) (continuous_regularLogKernel hr hr1) isCompact_univ)

theorem continuous_polynomialPotential (μ : Measure (UN 1)) [IsFiniteMeasure μ]
    (r : ℝ) (m : ℕ) : Continuous (polynomialPotential μ r m) := by
  unfold polynomialPotential
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous
      (μ:=μ) (s:=Set.univ) (continuous_regularLogPolynomial r m) isCompact_univ)

theorem regularPotential_polynomial_error (μ : Measure (UN 1)) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0≤r) (hr1 : r<1) (m : ℕ) (u : UN 1) :
    |regularPotential μ r u-polynomialPotential μ r m u|≤
      r^(m+1)*(1-r)⁻¹/(m+1) := by
  have h1 : Integrable (regularLogKernel r u) μ :=
    ((continuous_regularLogKernel hr hr1).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (regularLogPolynomial r m u) μ :=
    ((continuous_regularLogPolynomial r m).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold regularPotential polynomialPotential
  rw [← integral_sub h1 h2,← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ:=μ)
    (f:=fun v => regularLogKernel r u v-regularLogPolynomial r m u v)
    (C:=r^(m+1)*(1-r)⁻¹/(m+1)) (ae_of_all _ (fun v => by
      rw [Real.norm_eq_abs]; exact regularLogPolynomial_error hr hr1 m u v))
  simpa [measureReal_def] using h

theorem polynomialEnergy_tendsto (μ ν : Measure (UN 1)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    Tendsto (fun m => polynomialEnergy μ ν r m) atTop (𝓝 (regularEnergy μ ν r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := polynomial_error_tendsto hr hr1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) ht
  unfold polynomialEnergy regularEnergy
  rw [← integral_sub
    ((continuous_polynomialPotential ν r m).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_regularPotential ν hr hr1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  have h := norm_integral_le_of_norm_le_const (μ:=μ)
    (f:=fun u => polynomialPotential ν r m u-regularPotential ν r u)
    (C:=r^(m+1)*(1-r)⁻¹/(m+1)) (ae_of_all _ (fun u => by
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact regularPotential_polynomial_error ν hr hr1 m u))
  simpa [measureReal_def] using h

def realCircleMoment (μ : Measure (UN 1)) (j : ℕ) : ℝ :=
  ∫ u, (un1Entry u^j).re ∂μ

def imagCircleMoment (μ : Measure (UN 1)) (j : ℕ) : ℝ :=
  ∫ u, (un1Entry u^j).im ∂μ

private theorem integrable_real_harmonic (μ : Measure (UN 1)) [IsFiniteMeasure μ] (j : ℕ) :
    Integrable (fun u => (un1Entry u^j).re) μ :=
  (Complex.continuous_re.comp (continuous_un1Entry.pow _)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem integrable_imag_harmonic (μ : Measure (UN 1)) [IsFiniteMeasure μ] (j : ℕ) :
    Integrable (fun u => (un1Entry u^j).im) μ :=
  (Complex.continuous_im.comp (continuous_un1Entry.pow _)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem polynomialPotential_moments (ν : Measure (UN 1)) [IsFiniteMeasure ν]
    (r : ℝ) (m : ℕ) (u : UN 1) :
    polynomialPotential ν r m u = -∑ k ∈ Finset.range m, r^(k+1)/(k+1:ℕ)*
      ((un1Entry u^(k+1)).re*realCircleMoment ν (k+1)+
        (un1Entry u^(k+1)).im*imagCircleMoment ν (k+1)) := by
  unfold polynomialPotential regularLogPolynomial
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  rw [integral_neg,integral_finsetSum]
  · simp_rw [integral_const_mul,integral_add
      ((integrable_real_harmonic ν _).const_mul _)
      ((integrable_imag_harmonic ν _).const_mul _),integral_const_mul,
      realCircleMoment,imagCircleMoment]
  intro k _
  exact (((integrable_real_harmonic ν _).const_mul _).add
    ((integrable_imag_harmonic ν _).const_mul _)).const_mul _

theorem polynomialEnergy_moments (μ ν : Measure (UN 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (r : ℝ) (m : ℕ) :
    polynomialEnergy μ ν r m =
      -∑ k ∈ Finset.range m, r^(k+1)/(k+1:ℕ)*
        (realCircleMoment μ (k+1)*realCircleMoment ν (k+1)+
          imagCircleMoment μ (k+1)*imagCircleMoment ν (k+1)) := by
  unfold polynomialEnergy
  simp_rw [polynomialPotential_moments]
  rw [integral_neg,integral_finsetSum]
  · simp_rw [integral_const_mul,integral_add
      ((integrable_real_harmonic μ _).mul_const _)
      ((integrable_imag_harmonic μ _).mul_const _),
      integral_mul_const,realCircleMoment,imagCircleMoment]
  intro k _
  exact (((integrable_real_harmonic μ _).mul_const _).add
    ((integrable_imag_harmonic μ _).mul_const _)).const_mul _

theorem polynomialEnergy_negative (μ ν : Measure (UN 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0≤r) (m : ℕ) :
    polynomialEnergy μ μ r m + polynomialEnergy ν ν r m -
      2*polynomialEnergy μ ν r m≤0 := by
  simp_rw [polynomialEnergy_moments]
  have he : -∑ k ∈ Finset.range m, r^(k+1)/(k+1:ℕ)*
      (realCircleMoment μ (k+1)*realCircleMoment μ (k+1)+
        imagCircleMoment μ (k+1)*imagCircleMoment μ (k+1)) +
    (-∑ k ∈ Finset.range m, r^(k+1)/(k+1:ℕ)*
      (realCircleMoment ν (k+1)*realCircleMoment ν (k+1)+
        imagCircleMoment ν (k+1)*imagCircleMoment ν (k+1))) -
    2*(-∑ k ∈ Finset.range m, r^(k+1)/(k+1:ℕ)*
      (realCircleMoment μ (k+1)*realCircleMoment ν (k+1)+
        imagCircleMoment μ (k+1)*imagCircleMoment ν (k+1))) =
      -∑ k ∈ Finset.range m, r^(k+1)/(k+1:ℕ)*
        ((realCircleMoment μ (k+1)-realCircleMoment ν (k+1))^2+
          (imagCircleMoment μ (k+1)-imagCircleMoment ν (k+1))^2) := by
    simp only [mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  exact neg_nonpos.mpr (Finset.sum_nonneg (fun _ _ => by positivity))

/-- Negative definiteness for the difference of two genuine circle
probability measures, including discrete empirical measures. -/
theorem regularEnergy_negative (μ ν : Measure (UN 1)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    regularEnergy μ μ r+regularEnergy ν ν r-2*regularEnergy μ ν r≤0 := by
  have ht := ((polynomialEnergy_tendsto μ μ hr hr1).add
    (polynomialEnergy_tendsto ν ν hr hr1)).sub
      ((polynomialEnergy_tendsto μ ν hr hr1).const_mul 2)
  exact le_of_tendsto' ht (polynomialEnergy_negative μ ν hr)

def correctedPotential (μ : Measure (UN 1)) (n : ℕ) (u : UN 1) : ℝ :=
  ∫ v, correctedLogKernel n u v ∂μ

theorem correctedPotential_eq (μ : Measure (UN 1)) [IsProbabilityMeasure μ]
    (n : ℕ) (u : UN 1) :
    correctedPotential μ n u=regularPotential μ (radialParameter n) u-Real.log (radialParameter n)/2 := by
  unfold correctedPotential regularPotential correctedLogKernel
  have hi : Integrable (regularLogKernel (radialParameter n) u) μ :=
    ((continuous_regularLogKernel (radialParameter_pos n).le (radialParameter_lt_one n)).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi (integrable_const _)]
  simp

theorem continuous_correctedPotential (μ : Measure (UN 1)) [IsProbabilityMeasure μ] (n : ℕ) :
    Continuous (correctedPotential μ n) := by
  rw [show correctedPotential μ n = fun u => regularPotential μ (radialParameter n) u-
      Real.log (radialParameter n)/2 by funext u; exact correctedPotential_eq μ n u]
  exact (continuous_regularPotential μ (radialParameter_pos n).le (radialParameter_lt_one n)).sub
    continuous_const

theorem correctedPotential_antitone (μ : Measure (UN 1)) [IsFiniteMeasure μ] :
    Antitone (correctedPotential μ) := by
  intro i j hij u
  unfold correctedPotential
  exact integral_mono (integrable_correctedLogKernel μ j u) (integrable_correctedLogKernel μ i u)
    (fun v => correctedLogKernel_antitone u v hij)

theorem correctedPotential_tendstoUniformly (μ : Measure (UN 1)) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hi : ∀ u, Integrable (circleLogKernel u) μ)
    (hc : Continuous (logPotential μ)) :
    TendstoUniformly (correctedPotential μ) (logPotential μ) atTop := by
  apply Antitone.tendstoUniformly_of_forall_tendsto
    (continuous_correctedPotential μ) (correctedPotential_antitone μ) hc
  intro u
  have ht := integral_correctedLogKernel_tendsto μ u (hi u) (f:=fun _ => 1) continuous_const (by simp)
  simpa [correctedPotential,logPotential] using ht

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

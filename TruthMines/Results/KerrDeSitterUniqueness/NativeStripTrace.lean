/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic

/-! # Trace convergence on bounded strip windows

These estimates apply directly to differences of the actual normalized
fields. The mean-subtracted trace goes to zero with the bulk gradients.
The independent Cauchy criterion uses the bulk value and normal derivative
in (L^1); it does not assert any of the separate normalization estimates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

/-- Bulk convergence to the reference mean, if both coordinate gradients
vanish in the actual (L^1) norm. -/
theorem mean_sub_tendsto_zero (u : ℕ → OrbitPlane → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) {a b ell : ℝ} (hab : a < b) (hell : 0 < ell)
    (hX : Tendsto (fun n => ∫ p in rect a b ell, |orbD 0 (u n) p|) atTop (𝓝 0))
    (hY : Tendsto (fun n => ∫ p in rect a b ell, |orbD 1 (u n) p|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p in rect a b ell, |u n p-mean a b ell (u n)|) atTop (𝓝 0) := by
  have H : Tendsto
      (fun n => (b-a)*(∫ p in rect a b ell, |orbD 0 (u n) p|)+
        ell*(∫ p in rect a b ell, |orbD 1 (u n) p|)) atTop (𝓝 0) := by
    simpa using (hX.const_mul (b-a)).add (hY.const_mul ell)
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => poincare (hu n) hab hell) H

/-- At either edge, the same true reference mean removes the entire
(L^1) trace in the vanishing-gradient limit. -/
theorem trace_mean_tendsto_zero (u : ℕ → OrbitPlane → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) {a b ell edge : ℝ}
    (hab : a < b) (hell : 0 < ell) (he : edge ∈ Icc 0 ell)
    (hX : Tendsto (fun n => ∫ p in rect a b ell, |orbD 0 (u n) p|) atTop (𝓝 0))
    (hY : Tendsto (fun n => ∫ p in rect a b ell, |orbD 1 (u n) p|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Icc a b, |u n (x,edge)-mean a b ell (u n)|)
      atTop (𝓝 0) := by
  have H := mean_sub_tendsto_zero u hu hab hell hX hY
  have J : Tendsto (fun n =>
      (∫ p in rect a b ell, |u n p-mean a b ell (u n)|)/ell +
      (∫ p in rect a b ell, |orbD 1 (u n) p|)) atTop (𝓝 0) := by
    simpa using (H.div_const ell).add hY
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => trace_mean_le (hu n) hab hell he) J

/-- Cauchy--Schwarz on the actual finite product measure. -/
theorem abs_integral_le_sqrt_moment {f : OrbitPlane → ℝ} (hf : Continuous f)
    (a b ell : ℝ) :
    (∫ p in rect a b ell, |f p|) ≤
      Real.sqrt (∫ p in rect a b ell, f p^2) *
      Real.sqrt (volume.real (rect a b ell)) := by
  let μ : Measure OrbitPlane := volume.restrict (rect a b ell)
  have hc : IsCompact (rect a b ell) := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hc.measure_ne_top
  have hi : Integrable f μ := hf.continuousOn.integrableOn_compact hc
  have hi2 : Integrable (fun p => f p^2) μ :=
    (hf.pow 2).continuousOn.integrableOn_compact hc
  have h2 : MemLp f (2 : ℝ≥0∞) μ :=
    (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 hi2
  have h1 : MemLp (fun _ : OrbitPlane => (1:ℝ)) (2 : ℝ≥0∞) μ := memLp_const _
  have H := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using h2)
    (by simpa only [ENNReal.ofReal_ofNat] using h1)
  simp only [Real.norm_eq_abs, abs_one, mul_one, Real.rpow_two, ← Real.sqrt_eq_rpow,
    one_pow, sq_abs, integral_const, smul_eq_mul, μ, measureReal_def,
    Measure.restrict_apply_univ] at H
  simpa only [mul_one, measureReal_def] using H

/-- A vanishing quadratic moment gives a vanishing actual (L^1) moment
on a fixed rectangle. -/
theorem abs_integral_tendsto_zero_of_sq (u : ℕ → OrbitPlane → ℝ)
    (hu : ∀ n, Continuous (u n)) (a b ell : ℝ)
    (h : Tendsto (fun n => ∫ p in rect a b ell, (u n p)^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p in rect a b ell, |u n p|) atTop (𝓝 0) := by
  have H : Tendsto (fun n => Real.sqrt (∫ p in rect a b ell, (u n p)^2) *
      Real.sqrt (volume.real (rect a b ell))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.continuous_sqrt.continuousAt.tendsto.comp h).mul_const
        (Real.sqrt (volume.real (rect a b ell))))
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => abs_integral_le_sqrt_moment (hu n) a b ell) H

/-- Quadratic gradient control suffices for the actual mean-subtracted
trace convergence, with no Sobolev trace assumption. -/
theorem trace_mean_tendsto_zero_of_sq (u : ℕ → OrbitPlane → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) {a b ell edge : ℝ}
    (hab : a < b) (hell : 0 < ell) (he : edge ∈ Icc 0 ell)
    (hX : Tendsto (fun n => ∫ p in rect a b ell, (orbD 0 (u n) p)^2) atTop (𝓝 0))
    (hY : Tendsto (fun n => ∫ p in rect a b ell, (orbD 1 (u n) p)^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Icc a b, |u n (x,edge)-mean a b ell (u n)|)
      atTop (𝓝 0) :=
  trace_mean_tendsto_zero u hu hab hell he
    (abs_integral_tendsto_zero_of_sq (fun n => orbD 0 (u n))
      (fun n => (orbD_smooth (hu n) 0).continuous) a b ell hX)
    (abs_integral_tendsto_zero_of_sq (fun n => orbD 1 (u n))
      (fun n => (orbD_smooth (hu n) 1).continuous) a b ell hY)

/-- An actual pairwise (L^1) trace Cauchy criterion from the bulk
(L^1) Cauchy conditions on values and normal derivatives. -/
theorem trace_cauchy (u : ℕ → OrbitPlane → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) {a b ell edge : ℝ}
    (hab : a < b) (hell : 0 < ell) (he : edge ∈ Icc 0 ell)
    (hval : ∀ eps > (0:ℝ), ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      (∫ p in rect a b ell, |u n p-u m p|) < eps)
    (hder : ∀ eps > (0:ℝ), ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      (∫ p in rect a b ell, |orbD 1 (u n) p-orbD 1 (u m) p|) < eps) :
    ∀ eps > (0:ℝ), ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      (∫ x in Icc a b, |u n (x,edge)-u m (x,edge)|) < eps := by
  intro eps heps
  obtain ⟨N₁,h₁⟩ := hval (eps*ell/2) (by positivity)
  obtain ⟨N₂,h₂⟩ := hder (eps/2) (by positivity)
  refine ⟨max N₁ N₂, ?_⟩
  intro n m hn hm
  have H₁ := h₁ n m ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hm)
  have H₂ := h₂ n m ((le_max_right _ _).trans hn) ((le_max_right _ _).trans hm)
  have J := trace_le ((hu n).sub (hu m)) hab hell he
  simp only [orbD_sub (hu n) (hu m)] at J
  refine J.trans_lt ?_
  have K := div_lt_div_of_pos_right H₁ hell
  rw [show eps*ell/2/ell=eps/2 by field_simp [hell.ne']] at K
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

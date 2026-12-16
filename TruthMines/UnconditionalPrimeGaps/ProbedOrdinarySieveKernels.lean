import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import TruthMines.UnconditionalPrimeGaps.CesaroPerronFormula
import TruthMines.UnconditionalPrimeGaps.TwoArrayPrimeSieve

/-!
# Bromwich–Laplace Smooth Truncated-Power Probes and Two-Probe Continuum Kernels

Establishes the vertical Bromwich–Laplace truncated-power integral identity for `(max 0 x)^m / m!`,
defines `SmoothTruncProbe` profiles and the real-space 1-probe and 2-probe continuum correlation
kernels `probe1Density` and `probe2Density` via quadrant convolution combinators, and proves their
exact 2D Laplace transforms (`laplace2D_probe1Density` and `laplace2D_probe2Density`) for use in
the probed three-array ordinary sieve majorant (`ProbedOrdinarySieve.lean`) and certified dyadic
interval enclosure (`DyadicIntervalEnclosure.lean`).
-/

set_option autoImplicit false

open scoped BigOperators Interval
open Complex MeasureTheory Set Filter Topology TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Vertical Bromwich–Laplace Identity for Smooth Truncated Powers -/

/-- Vertical Bromwich kernel `exp(x * s) / s^{m + 1}` for order-`m` truncated powers. -/
noncomputable def truncPowKernel (m : ℕ) (x : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((x : ℂ) * s) / s ^ (m + 1)

lemma norm_exp_ofReal_mul (x : ℝ) (s : ℂ) :
    ‖Complex.exp ((x : ℂ) * s)‖ = Real.exp (x * s.re) := by
  rw [Complex.norm_exp]
  simp [mul_re]

lemma sq_add_sq_eq_norm_sq (σ t : ℝ) :
    σ ^ 2 + t ^ 2 = ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
    sub_self, add_zero, add_im, zero_add, mul_im]
  ring

lemma norm_vertical_ge_sigma {σ : ℝ} (_hσ : 0 ≤ σ) (t : ℝ) :
    σ ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
  have hsq : σ ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    rw [← sq_add_sq_eq_norm_sq]
    have : 0 ≤ t ^ 2 := sq_nonneg t
    linarith only [this]
  nlinarith only [hsq, _hσ, norm_nonneg ((σ : ℂ) + (t : ℂ) * I)]

lemma norm_vertical_ne_zero {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
  intro h0
  have hle := norm_vertical_ge_sigma hσ.le t
  rw [h0, norm_zero] at hle
  linarith only [hσ, hle]

lemma norm_truncPowKernel_le {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (x t : ℝ) :
    ‖truncPowKernel m x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (Real.exp (x * σ) / σ ^ (m - 1)) * (1 / (σ ^ 2 + t ^ 2)) := by
  dsimp [truncPowKernel]
  rw [norm_div, norm_exp_ofReal_mul, norm_pow]
  have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
  rw [hre]
  set N := ‖(σ : ℂ) + (t : ℂ) * I‖
  have hN_ge : σ ≤ N := norm_vertical_ge_sigma hσ.le t
  have hN_pos : 0 < N := lt_of_lt_of_le hσ hN_ge
  have hN_sq : σ ^ 2 + t ^ 2 = N ^ 2 := sq_add_sq_eq_norm_sq σ t
  rw [hN_sq]
  have hm_eq : m + 1 = (m - 1) + 2 := by omega
  rw [hm_eq, pow_add]
  have hpow : σ ^ (m - 1) ≤ N ^ (m - 1) := pow_le_pow_left₀ hσ.le hN_ge (m - 1)
  have hden : σ ^ (m - 1) * N ^ 2 ≤ N ^ (m - 1) * N ^ 2 :=
    mul_le_mul_of_nonneg_right hpow (sq_nonneg N)
  have hrw : (Real.exp (x * σ) / σ ^ (m - 1)) * (1 / N ^ 2) =
      Real.exp (x * σ) / (σ ^ (m - 1) * N ^ 2) := by
    field_simp [(pow_pos hσ (m - 1)).ne', (sq_pos_of_pos hN_pos).ne']
  rw [hrw]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _)
    (mul_pos (pow_pos hσ (m - 1)) (sq_pos_of_pos hN_pos)) hden

lemma integrable_truncPowKernel {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Integrable (fun t : ℝ => truncPowKernel m x ((σ : ℂ) + (t : ℂ) * I)) := by
  have hcont : Continuous (fun t : ℝ => truncPowKernel m x ((σ : ℂ) + (t : ℂ) * I)) := by
    dsimp [truncPowKernel]
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro t
    exact pow_ne_zero (m + 1) (norm_vertical_ne_zero hσ t)
  have hdom : Integrable (fun t : ℝ =>
      (Real.exp (x * σ) / σ ^ (m - 1)) * (1 / (σ ^ 2 + t ^ 2))) :=
    (integrable_inv_sq_add_sq hσ).1.const_mul _
  exact hdom.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (fun t => norm_truncPowKernel_le hm hσ x t))

lemma norm_integral_truncPowKernel_le {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ‖∫ t : ℝ, truncPowKernel m x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (x * σ) * Real.pi / σ ^ m := by
  calc ‖∫ t : ℝ, truncPowKernel m x ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ ∫ t : ℝ, ‖truncPowKernel m x ((σ : ℂ) + (t : ℂ) * I)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (Real.exp (x * σ) / σ ^ (m - 1)) * (1 / (σ ^ 2 + t ^ 2)) :=
        integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
          ((integrable_inv_sq_add_sq hσ).1.const_mul _)
          (Eventually.of_forall (fun t => norm_truncPowKernel_le hm hσ x t))
    _ = (Real.exp (x * σ) / σ ^ (m - 1)) * (Real.pi / σ) := by
        rw [integral_const_mul, (integrable_inv_sq_add_sq hσ).2]
    _ = Real.exp (x * σ) * Real.pi / σ ^ m := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_rhs => rw [hm_eq, pow_succ]
        field_simp [(pow_pos hσ (m - 1)).ne', hσ.ne']

/-- Scaled Cesàro identity at step `lam₀ > 0`:
`(2π)⁻¹ ∫_{-∞}^{∞} exp(x * (σ + i t)) / ((σ + i t)(σ + lam₀ + i t)) dt = max(0, (1 - exp(-lam₀ x)) / lam₀)`. -/
private lemma bromwich_scaled_cesaro {σ lam₀ : ℝ} (hσ : 0 < σ) (hlam : 0 < lam₀) (x : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, Complex.exp ((x : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) /
        (((σ : ℂ) + (t : ℂ) * I) * (((σ + lam₀ : ℝ) : ℂ) + (t : ℂ) * I))) =
      ((max 0 ((1 - Real.exp (-lam₀ * x)) / lam₀) : ℝ) : ℂ) := by
  let y : ℝ := Real.exp (lam₀ * x)
  have hy : 0 < y := Real.exp_pos (lam₀ * x)
  have hσ' : 0 < σ / lam₀ := div_pos hσ hlam
  have hces := cesaro_perron_single_term hy hσ'
  have hcomp :
      (∫ t : ℝ, cesaroKernel y (((σ / lam₀ : ℝ) : ℂ) + ((t / lam₀ : ℝ) : ℂ) * I)) =
        lam₀ • ∫ u : ℝ, cesaroKernel y (((σ / lam₀ : ℝ) : ℂ) + (u : ℂ) * I) := by
    have h1 := Measure.integral_comp_div
      (fun u : ℝ => cesaroKernel y (((σ / lam₀ : ℝ) : ℂ) + (u : ℂ) * I)) lam₀
    rwa [abs_of_pos hlam] at h1
  have hker_pt : ∀ t : ℝ,
      cesaroKernel y (((σ / lam₀ : ℝ) : ℂ) + ((t / lam₀ : ℝ) : ℂ) * I) =
        ((lam₀ ^ 2 * Real.exp (lam₀ * x) : ℝ) : ℂ) *
          (Complex.exp ((x : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) /
            (((σ : ℂ) + (t : ℂ) * I) * (((σ + lam₀ : ℝ) : ℂ) + (t : ℂ) * I))) := by
    intro t
    dsimp [cesaroKernel, y]
    rw [Real.log_exp]
    set w : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hlamC : (lam₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hw_ne : w ≠ 0 := norm_vertical_ne_zero hσ t
    have hwlam_ne : (((σ + lam₀ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 :=
      norm_vertical_ne_zero (add_pos hσ hlam) t
    have hdiv_w : (((σ / lam₀ : ℝ) : ℂ) + ((t / lam₀ : ℝ) : ℂ) * I) = w / (lam₀ : ℂ) := by
      dsimp [w]; push_cast; field_simp [hlamC]
    have hdiv_w1 : (((σ / lam₀ : ℝ) : ℂ) + ((t / lam₀ : ℝ) : ℂ) * I) + 1 =
        (((σ + lam₀ : ℝ) : ℂ) + (t : ℂ) * I) / (lam₀ : ℂ) := by
      push_cast; field_simp [hlamC]; ring
    rw [hdiv_w1, hdiv_w]
    have hexp_split :
        Complex.exp (((lam₀ * x : ℝ) : ℂ) * ((((σ + lam₀ : ℝ) : ℂ) + (t : ℂ) * I) / (lam₀ : ℂ))) =
          ((Real.exp (lam₀ * x) : ℝ) : ℂ) * Complex.exp ((x : ℂ) * w) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp [w]; push_cast; field_simp [hlamC]; ring
    rw [hexp_split]
    push_cast
    field_simp [hlamC, hw_ne, hwlam_ne]
  simp_rw [hker_pt] at hcomp
  rw [integral_const_mul] at hcomp
  have hsmul_eq : (lam₀ : ℝ) • ∫ u : ℝ, cesaroKernel y (((σ / lam₀ : ℝ) : ℂ) + (u : ℂ) * I) =
      (lam₀ : ℂ) * ∫ u : ℝ, cesaroKernel y (((σ / lam₀ : ℝ) : ℂ) + (u : ℂ) * I) := by
    rw [Complex.real_smul]
  rw [hsmul_eq] at hcomp
  have hlamC : (lam₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hlhs_eq :
      ((lam₀ ^ 2 * Real.exp (lam₀ * x) : ℝ) : ℂ) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, Complex.exp ((x : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) /
            (((σ : ℂ) + (t : ℂ) * I) * (((σ + lam₀ : ℝ) : ℂ) + (t : ℂ) * I))) =
      (lam₀ : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ u : ℝ, cesaroKernel y (((σ / lam₀ : ℝ) : ℂ) + (u : ℂ) * I)) := by
    linear_combination ((1 / (2 * Real.pi) : ℝ) : ℂ) * hcomp
  rw [hces] at hlhs_eq
  have hmax_eq :
      max 0 (y - 1) = (lam₀ * Real.exp (lam₀ * x)) * max 0 ((1 - Real.exp (-lam₀ * x)) / lam₀) := by
    have hpos_f : 0 ≤ lam₀ * Real.exp (lam₀ * x) := mul_nonneg hlam.le (Real.exp_nonneg _)
    rw [mul_max_of_nonneg _ _ hpos_f, mul_zero]
    congr 1
    dsimp [y]
    have hexp_inv : Real.exp (lam₀ * x) * Real.exp (-lam₀ * x) = 1 := by
      rw [← Real.exp_add]; simp
    have hmul_sub : Real.exp (lam₀ * x) * (1 - Real.exp (-lam₀ * x)) = Real.exp (lam₀ * x) - 1 := by
      calc Real.exp (lam₀ * x) * (1 - Real.exp (-lam₀ * x))
          = Real.exp (lam₀ * x) - Real.exp (lam₀ * x) * Real.exp (-lam₀ * x) := by ring
        _ = Real.exp (lam₀ * x) - 1 := by rw [hexp_inv]
    field_simp [hlam.ne']
    have hneg_eq : -(lam₀ * x) = -lam₀ * x := by ring
    rw [hneg_eq, hmul_sub]
  rw [hmax_eq] at hlhs_eq
  have hfactor_ne : ((lam₀ ^ 2 * Real.exp (lam₀ * x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (sq_pos_of_pos hlam) (Real.exp_pos _)).ne'
  apply mul_left_cancel₀ hfactor_ne
  calc ((lam₀ ^ 2 * Real.exp (lam₀ * x) : ℝ) : ℂ) *
          (((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t : ℝ, Complex.exp ((x : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) /
              (((σ : ℂ) + (t : ℂ) * I) * (((σ + lam₀ : ℝ) : ℂ) + (t : ℂ) * I)))
      = (lam₀ : ℂ) * (((lam₀ * Real.exp (lam₀ * x)) *
          max 0 ((1 - Real.exp (-lam₀ * x)) / lam₀) : ℝ) : ℂ) := hlhs_eq
    _ = ((lam₀ ^ 2 * Real.exp (lam₀ * x) : ℝ) : ℂ) *
          ((max 0 ((1 - Real.exp (-lam₀ * x)) / lam₀) : ℝ) : ℂ) := by
        push_cast; ring

/-- Base case `m = 1` of the vertical Bromwich–Laplace identity:
`(2π)⁻¹ ∫_{-∞}^{∞} exp(x (σ + i t)) / (σ + i t)^2 dt = max(0, x)` for all `x ∈ ℝ` and `σ > 0`. -/
theorem bromwich_trunc_pow_one {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, truncPowKernel 1 x ((σ : ℂ) + (t : ℂ) * I)) =
      ((max 0 x : ℝ) : ℂ) := by
  let lam : ℕ → ℝ := fun n => σ / ((n : ℝ) + 1)
  have hlam_pos : ∀ n : ℕ, 0 < lam n := fun n => div_pos hσ (by positivity)
  have hlam_tend : Tendsto lam atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℕ → ℝ → ℂ := fun n t =>
    Complex.exp ((x : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) /
      (((σ : ℂ) + (t : ℂ) * I) * (((σ + lam n : ℝ) : ℂ) + (t : ℂ) * I))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    refine (Continuous.div (by fun_prop) (by fun_prop) ?_).aestronglyMeasurable
    intro t
    exact mul_ne_zero (norm_vertical_ne_zero hσ t)
      (norm_vertical_ne_zero (add_pos hσ (hlam_pos n)) t)
  have hF_bound : ∀ n : ℕ, ∀ᵐ t : ℝ, ‖F n t‖ ≤ Real.exp (x * σ) * (1 / (σ ^ 2 + t ^ 2)) := by
    intro n
    refine Eventually.of_forall (fun t => ?_)
    dsimp [F]
    rw [norm_div, norm_exp_ofReal_mul, norm_mul]
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    rw [hre]
    have h1 : σ ^ 2 + t ^ 2 = ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := sq_add_sq_eq_norm_sq σ t
    have h2 : ‖(σ : ℂ) + (t : ℂ) * I‖ ≤ ‖((σ + lam n : ℝ) : ℂ) + (t : ℂ) * I‖ := by
      have hsq : ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 ≤ ‖((σ + lam n : ℝ) : ℂ) + (t : ℂ) * I‖ ^ 2 := by
        rw [← sq_add_sq_eq_norm_sq, ← sq_add_sq_eq_norm_sq]
        have hln : 0 < lam n := hlam_pos n
        nlinarith only [hσ, hln]
      nlinarith only [hsq, norm_nonneg ((σ : ℂ) + (t : ℂ) * I),
        norm_nonneg (((σ + lam n : ℝ) : ℂ) + (t : ℂ) * I)]
    have hden : σ ^ 2 + t ^ 2 ≤
        ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ + lam n : ℝ) : ℂ) + (t : ℂ) * I‖ := by
      rw [h1, sq]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hden
  have hF_lim : ∀ᵐ t : ℝ, Tendsto (fun n => F n t) atTop
      (𝓝 (truncPowKernel 1 x ((σ : ℂ) + (t : ℂ) * I))) := by
    refine Eventually.of_forall (fun t => ?_)
    dsimp [F, truncPowKernel]
    have h1 : Tendsto (fun n => (((σ + lam n : ℝ) : ℂ) + (t : ℂ) * I)) atTop
        (𝓝 (((σ + 0 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      refine Tendsto.add (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_) tendsto_const_nhds
      exact tendsto_const_nhds.add hlam_tend
    simp only [add_zero] at h1
    have hden_lim : Tendsto (fun n =>
        (((σ : ℂ) + (t : ℂ) * I) * (((σ + lam n : ℝ) : ℂ) + (t : ℂ) * I))) atTop
        (𝓝 (((σ : ℂ) + (t : ℂ) * I) ^ 2)) := by
      simpa only [sq] using tendsto_const_nhds.mul h1
    exact tendsto_const_nhds.div hden_lim (pow_ne_zero 2 (norm_vertical_ne_zero hσ t))
  have hint_tend := tendsto_integral_of_dominated_convergence
    (fun t : ℝ => Real.exp (x * σ) * (1 / (σ ^ 2 + t ^ 2)))
    hF_meas ((integrable_inv_sq_add_sq hσ).1.const_mul _) hF_bound hF_lim
  have hlhs_tend : Tendsto
      (fun n => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t) atTop
      (𝓝 (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, truncPowKernel 1 x ((σ : ℂ) + (t : ℂ) * I))) :=
    tendsto_const_nhds.mul hint_tend
  have hquot_tend : Tendsto (fun n => (1 - Real.exp (-lam n * x)) / lam n) atTop (𝓝 x) := by
    have hd : HasDerivAt (fun u : ℝ => -Real.exp (-u * x)) x 0 := by
      have h1 : HasDerivAt (fun u : ℝ => -u * x) (-x) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const x
      have h2 := (Real.hasDerivAt_exp (-0 * x)).comp (0 : ℝ) h1
      have h3 := h2.neg
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, neg_neg] at h3
      exact h3
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hne : ∀ n : ℕ, lam n ∈ ({0} : Set ℝ)ᶜ := fun n => (hlam_pos n).ne'
    have hnhds : Tendsto lam atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within lam hlam_tend
        (Eventually.of_forall hne)
    have hcomp_slope := hd.comp hnhds
    refine hcomp_slope.congr (fun n => ?_)
    dsimp [slope]
    simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero]
    field_simp [(hlam_pos n).ne']
    ring
  have hrhs_tend : Tendsto
      (fun n => ((max 0 ((1 - Real.exp (-lam n * x)) / lam n) : ℝ) : ℂ)) atTop
      (𝓝 ((max 0 x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_const.max continuous_id).continuousAt.tendsto.comp hquot_tend)
  have hrhs_eq : (fun n => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t) =
      (fun n => ((max 0 ((1 - Real.exp (-lam n * x)) / lam n) : ℝ) : ℂ)) := by
    ext n
    exact bromwich_scaled_cesaro hσ (hlam_pos n) x
  rw [hrhs_eq] at hlhs_tend
  exact tendsto_nhds_unique hlhs_tend hrhs_tend

/-- Derivative of `(max 0 x)^{m + 1} / (m + 1)!` is `(max 0 x)^m / m!` for all `m ≥ 1` and `x ∈ ℝ`. -/
private lemma hasDerivAt_max_zero_pow {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (fun u : ℝ => (max 0 u) ^ (m + 1) / ((m + 1).factorial : ℝ))
      ((max 0 x) ^ m / (m.factorial : ℝ)) x := by
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hzero : (fun u : ℝ => (max 0 u) ^ (m + 1) / ((m + 1).factorial : ℝ)) =ᶠ[𝓝 x]
        fun _ => 0 := by
      filter_upwards [gt_mem_nhds hx_neg] with u hu
      rw [max_eq_left hu.le, zero_pow (Nat.succ_ne_zero m), zero_div]
    rw [max_eq_left hx_neg.le, zero_pow (by omega), zero_div]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero
  · rw [max_self, zero_pow (by omega), zero_div, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' (a := fun u : ℝ => |u| ^ m / ((m + 1).factorial : ℝ)) ?_ ?_
    · refine Eventually.of_forall (fun u => ?_)
      rw [Real.norm_eq_abs]
      dsimp [slope]
      simp only [sub_zero, max_self, zero_pow (Nat.succ_ne_zero m), zero_div]
      by_cases hu0 : u ≤ 0
      · rw [max_eq_left hu0, zero_pow (Nat.succ_ne_zero m), zero_div, mul_zero, abs_zero]
        positivity
      · push Not at hu0
        rw [max_eq_right hu0.le, abs_of_pos (mul_pos (inv_pos.mpr hu0) (by positivity)),
          abs_of_pos hu0, pow_succ]
        field_simp [hu0.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))]
        exact le_rfl
    · have h0 : Tendsto (fun u : ℝ => |u| ^ m / ((m + 1).factorial : ℝ)) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun u : ℝ => |u| ^ m / ((m + 1).factorial : ℝ)) := by fun_prop
        simpa [zero_pow (by omega : m ≠ 0)] using hcont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
  · have heq : (fun u : ℝ => (max 0 u) ^ (m + 1) / ((m + 1).factorial : ℝ)) =ᶠ[𝓝 x]
        fun u => u ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      filter_upwards [lt_mem_nhds hx_pos] with u hu
      rw [max_eq_right hu.le]
    have hd := ((hasDerivAt_pow (m + 1) x).div_const ((m + 1).factorial : ℝ)).congr_of_eventuallyEq
      heq
    rw [Nat.add_sub_cancel m 1] at hd
    rw [max_eq_right hx_pos.le]
    convert hd using 1
    rw [hfac]
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1_ne, hmf_ne]

/-- **Vertical Bromwich–Laplace Truncated-Power Identity (`m ≥ 1`)**:
For every integer `m ≥ 1`, damping `σ > 0`, and `x ∈ ℝ`,
`(2π)⁻¹ ∫_{-∞}^{∞} exp(x (σ + i t)) / (σ + i t)^{m + 1} dt = (max 0 x)^m / m!`. -/
theorem bromwich_trunc_pow_integral {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, truncPowKernel m x ((σ : ℂ) + (t : ℂ) * I)) =
      (((max 0 x) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
  induction m, hm using Nat.le_induction generalizing x with
  | base =>
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using bromwich_trunc_pow_one hσ x
  | succ m hm ih =>
    let I_fn : ℝ → ℂ := fun u =>
      ∫ t : ℝ, truncPowKernel (m + 1) u ((σ : ℂ) + (t : ℂ) * I)
    have hderiv_I : ∀ x₀ : ℝ,
        HasDerivAt I_fn (∫ t : ℝ, truncPowKernel m x₀ ((σ : ℂ) + (t : ℂ) * I)) x₀ := by
      intro x₀
      let bound : ℝ → ℝ := fun t =>
        (Real.exp ((|x₀| + 1) * σ) / σ ^ (m - 1)) * (1 / (σ ^ 2 + t ^ 2))
      have h_nhds : Metric.ball x₀ (1 : ℝ) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ zero_lt_one
      have h_meas : ∀ᶠ u in 𝓝 x₀,
          AEStronglyMeasurable (fun t : ℝ =>
            truncPowKernel (m + 1) u ((σ : ℂ) + (t : ℂ) * I)) volume :=
        Eventually.of_forall (fun u => (integrable_truncPowKernel (by omega) hσ u).1)
      have h_int : Integrable (fun t : ℝ =>
          truncPowKernel (m + 1) x₀ ((σ : ℂ) + (t : ℂ) * I)) volume :=
        integrable_truncPowKernel (by omega) hσ x₀
      have h_dmeas : AEStronglyMeasurable
          (fun t : ℝ => truncPowKernel m x₀ ((σ : ℂ) + (t : ℂ) * I)) volume :=
        (integrable_truncPowKernel hm hσ x₀).1
      have h_bound : ∀ᵐ t : ℝ, ∀ u ∈ Metric.ball x₀ (1 : ℝ),
          ‖truncPowKernel m u ((σ : ℂ) + (t : ℂ) * I)‖ ≤ bound t := by
        refine Eventually.of_forall (fun t u hu => ?_)
        refine (norm_truncPowKernel_le hm hσ u t).trans ?_
        have hu_le : u ≤ |x₀| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hu
          have h1 := le_abs_self x₀
          have h2 := (abs_lt.mp hu).2
          linarith only [h1, h2]
        have hexp : Real.exp (u * σ) ≤ Real.exp ((|x₀| + 1) * σ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu_le hσ.le)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hexp (pow_nonneg hσ.le _)) (by positivity)
      have h_b_int : Integrable bound volume :=
        (integrable_inv_sq_add_sq hσ).1.const_mul _
      have h_diff : ∀ᵐ t : ℝ, ∀ u ∈ Metric.ball x₀ (1 : ℝ),
          HasDerivAt (fun v : ℝ => truncPowKernel (m + 1) v ((σ : ℂ) + (t : ℂ) * I))
            (truncPowKernel m u ((σ : ℂ) + (t : ℂ) * I)) u := by
        refine Eventually.of_forall (fun t u _ => ?_)
        dsimp [truncPowKernel]
        set s : ℂ := (σ : ℂ) + (t : ℂ) * I
        have hs_ne : s ≠ 0 := norm_vertical_ne_zero hσ t
        have h1 : HasDerivAt (fun v : ℝ => (v : ℂ) * s) s u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const s
        have h2 := h1.cexp
        have h3 := h2.div_const (s ^ (m + 1 + 1))
        have hderiv_eq : Complex.exp ((u : ℂ) * s) * s / s ^ (m + 1 + 1) =
            Complex.exp ((u : ℂ) * s) / s ^ (m + 1) := by
          rw [pow_succ s (m + 1)]
          field_simp [hs_ne, pow_ne_zero (m + 1) hs_ne]
        rw [hderiv_eq] at h3
        exact h3
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le h_nhds h_meas h_int h_dmeas
        h_bound h_b_int h_diff).2
    let G : ℝ → ℂ := fun u =>
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * I_fn u -
        (((max 0 u) ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) : ℂ)
    have hG_deriv : ∀ u : ℝ, HasDerivAt G 0 u := by
      intro u
      have hd1 := (hderiv_I u).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
      have hd2 : HasDerivAt
          (fun v : ℝ => (((max 0 v) ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) : ℂ))
          (((max 0 u) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) u := by
        have hreal := hasDerivAt_max_zero_pow hm u
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hreal).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
      have hd := hd1.sub hd2
      dsimp [I_fn] at hd ⊢
      rw [ih u, sub_self] at hd
      exact hd
    have hG_const : ∀ u v : ℝ, G u = G v :=
      is_const_of_deriv_eq_zero (fun u => (hG_deriv u).differentiableAt)
        (fun u => (hG_deriv u).deriv)
    have hG_zero : G x = 0 := by
      by_contra hne
      have hpos : 0 < ‖G x‖ := norm_pos_iff.mpr hne
      let C₀ : ℝ := 1 / (2 * σ ^ (m + 1))
      have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
      let R : ℝ := max 1 ((Real.log (C₀ / ‖G x‖) + 1) / σ)
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hG_eq : G x = G (-R) := hG_const x (-R)
      have hmR_le : -R ≤ 0 := by linarith only [hR_pos]
      have hG_mR : ‖G (-R)‖ ≤ C₀ * Real.exp (-R * σ) := by
        dsimp [G, I_fn]
        rw [max_eq_left hmR_le, zero_pow (Nat.succ_ne_zero m), zero_div,
          Complex.ofReal_zero, sub_zero, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hb := norm_integral_truncPowKernel_le (by omega : 1 ≤ m + 1) hσ (-R)
        calc (1 / (2 * Real.pi)) *
                ‖∫ t : ℝ, truncPowKernel (m + 1) (-R) ((σ : ℂ) + (t : ℂ) * I)‖
            ≤ (1 / (2 * Real.pi)) * (Real.exp (-R * σ) * Real.pi / σ ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = C₀ * Real.exp (-R * σ) := by
              dsimp [C₀]
              field_simp [Real.pi_pos.ne', (pow_pos hσ (m + 1)).ne']
      have hR_gt : Real.log (C₀ / ‖G x‖) < R * σ := by
        have h1 : (Real.log (C₀ / ‖G x‖) + 1) / σ ≤ R := le_max_right _ _
        have h2 := (div_le_iff₀ hσ).mp h1
        linarith only [h2]
      have hexp_lt : C₀ * Real.exp (-R * σ) < ‖G x‖ := by
        have h1 : C₀ / ‖G x‖ < Real.exp (R * σ) := by
          calc C₀ / ‖G x‖ = Real.exp (Real.log (C₀ / ‖G x‖)) :=
                (Real.exp_log (div_pos hC₀_pos hpos)).symm
            _ < Real.exp (R * σ) := Real.exp_lt_exp.mpr hR_gt
        have h2 : C₀ < Real.exp (R * σ) * ‖G x‖ := (div_lt_iff₀ hpos).mp h1
        have h3 : Real.exp (R * σ) * Real.exp (-R * σ) = 1 := by
          rw [← Real.exp_add]; simp
        have h4 := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-R * σ))
        have hrw : Real.exp (R * σ) * ‖G x‖ * Real.exp (-R * σ) =
            (Real.exp (R * σ) * Real.exp (-R * σ)) * ‖G x‖ := by ring
        rw [hrw, h3, one_mul] at h4
        exact h4
      rw [← hG_eq] at hG_mR
      linarith only [hG_mR, hexp_lt]
    exact sub_eq_zero.mp hG_zero

/-! ### Smooth Truncated-Power Probe Profiles (`SmoothTruncProbe`) -/

/-- A smooth compactly supported probe profile
`B̃(z) = ∑_{j ∈ exponents} coeff j * (max 0 (cutoff - z))^j / j!`
with `cutoff > 0` and all active exponents `j ≥ 9`, so `B̃` vanishes identically for `z ≥ cutoff`,
has `C^7` negative derivative `b(l) = -B̃'(l)`, and has `O((1 + t^2)^{-5})` vertical Laplace decay. -/
structure SmoothTruncProbe where
  cutoff : ℝ
  cutoff_pos : 0 < cutoff
  exponents : Finset ℕ
  exponents_ge_nine : ∀ j ∈ exponents, 9 ≤ j
  coeff : ℕ → ℝ

namespace SmoothTruncProbe

/-- Physical probe weight `B̃(z) = ∑_{j ∈ P.exponents} P.coeff j * (max 0 (P.cutoff - z))^j / j!`. -/
noncomputable def eval (P : SmoothTruncProbe) (z : ℝ) : ℝ :=
  ∑ j ∈ P.exponents, P.coeff j * ((max 0 (P.cutoff - z)) ^ j / (j.factorial : ℝ))

/-- Negative derivative `b(l) = -B̃'(l) = ∑_{j ∈ P.exponents} P.coeff j * (max 0 (P.cutoff - l))^{j - 1} / (j - 1)!`. -/
noncomputable def band (P : SmoothTruncProbe) (l : ℝ) : ℝ :=
  ∑ j ∈ P.exponents, P.coeff j * ((max 0 (P.cutoff - l)) ^ (j - 1) / ((j - 1).factorial : ℝ))

/-- Derivative `b'(l) = -∑_{j ∈ P.exponents} P.coeff j * (max 0 (P.cutoff - l))^{j - 2} / (j - 2)!`. -/
noncomputable def bandDeriv (P : SmoothTruncProbe) (l : ℝ) : ℝ :=
  -∑ j ∈ P.exponents, P.coeff j * ((max 0 (P.cutoff - l)) ^ (j - 2) / ((j - 2).factorial : ℝ))

/-- Vertical Bromwich transform `B̂(s) = exp(cutoff * s) * ∑_{j ∈ P.exponents} coeff j / s^{j + 1}`. -/
noncomputable def laplaceWeight (P : SmoothTruncProbe) (s : ℂ) : ℂ :=
  Complex.exp ((P.cutoff : ℂ) * s) * ∑ j ∈ P.exponents, ((P.coeff j : ℝ) : ℂ) / s ^ (j + 1)

lemma eval_eq_zero_of_ge (P : SmoothTruncProbe) {z : ℝ} (hz : P.cutoff ≤ z) :
    P.eval z = 0 := by
  unfold eval
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have hj9 : 9 ≤ j := P.exponents_ge_nine j hj
  rw [max_eq_left (by linarith only [hz]), zero_pow (by omega), zero_div, mul_zero]

lemma band_eq_zero_of_ge (P : SmoothTruncProbe) {l : ℝ} (hl : P.cutoff ≤ l) :
    P.band l = 0 := by
  unfold band
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have hj9 : 9 ≤ j := P.exponents_ge_nine j hj
  rw [max_eq_left (by linarith only [hl]), zero_pow (by omega), zero_div, mul_zero]

lemma bandDeriv_eq_zero_of_ge (P : SmoothTruncProbe) {l : ℝ} (hl : P.cutoff ≤ l) :
    P.bandDeriv l = 0 := by
  unfold bandDeriv
  rw [Finset.sum_eq_zero (fun j hj => ?_), neg_zero]
  have hj9 : 9 ≤ j := P.exponents_ge_nine j hj
  rw [max_eq_left (by linarith only [hl]), zero_pow (by omega), zero_div, mul_zero]

/-- Explicit uniform upper bound `sup_{z ≥ 0} |P.eval z| ≤ P.supBound`. -/
noncomputable def supBound (P : SmoothTruncProbe) : ℝ :=
  1 + ∑ j ∈ P.exponents, |P.coeff j| * (P.cutoff ^ j / (j.factorial : ℝ))

lemma supBound_pos (P : SmoothTruncProbe) : 0 < P.supBound := by
  unfold supBound
  have hcp : 0 < P.cutoff := P.cutoff_pos
  have hnn : 0 ≤ ∑ j ∈ P.exponents, |P.coeff j| * (P.cutoff ^ j / (j.factorial : ℝ)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith only [hnn]

lemma abs_eval_le_supBound (P : SmoothTruncProbe) {z : ℝ} (hz : 0 ≤ z) :
    |P.eval z| ≤ P.supBound := by
  unfold eval supBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : (∑ j ∈ P.exponents,
      |P.coeff j * ((max 0 (P.cutoff - z)) ^ j / (j.factorial : ℝ))|) ≤
      ∑ j ∈ P.exponents, |P.coeff j| * (P.cutoff ^ j / (j.factorial : ℝ)) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hnn_term : 0 ≤ (max 0 (P.cutoff - z)) ^ j / (j.factorial : ℝ) :=
      div_nonneg (pow_nonneg (le_max_left 0 _) j) (Nat.cast_nonneg _)
    rw [abs_mul, abs_of_nonneg hnn_term]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (P.coeff j))
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (le_max_left 0 _)
      (max_le P.cutoff_pos.le (by linarith only [hz])) j
  linarith only [hsum]

/-- Rapid `O((σ^2 + t^2)^{-5})` vertical decay of `P.laplaceWeight (σ + t I)` on `σ ≥ 1`. -/
lemma norm_laplaceWeight_le (P : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ) (t : ℝ) :
    ‖P.laplaceWeight ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (Real.exp (P.cutoff * σ) * ∑ j ∈ P.exponents, |P.coeff j|) / (σ ^ 2 + t ^ 2) ^ 5 := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  unfold laplaceWeight
  rw [norm_mul, norm_exp_ofReal_mul]
  have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
  rw [hre, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_ge1 : 1 ≤ ‖s‖ := le_trans hσ1 (norm_vertical_ge_sigma hσ_pos.le t)
  have hs_sq : σ ^ 2 + t ^ 2 = ‖s‖ ^ 2 := sq_add_sq_eq_norm_sq σ t
  have hden_pos : 0 < (σ ^ 2 + t ^ 2) ^ 5 := by positivity
  rw [le_div_iff₀ hden_pos]
  calc ‖∑ j ∈ P.exponents, ((P.coeff j : ℝ) : ℂ) / s ^ (j + 1)‖ * (σ ^ 2 + t ^ 2) ^ 5
      ≤ (∑ j ∈ P.exponents, ‖((P.coeff j : ℝ) : ℂ) / s ^ (j + 1)‖) * (σ ^ 2 + t ^ 2) ^ 5 :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) hden_pos.le
    _ = ∑ j ∈ P.exponents, (|P.coeff j| / ‖s‖ ^ (j + 1)) * ‖s‖ ^ 10 := by
        rw [Finset.sum_mul, hs_sq, ← pow_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    _ ≤ ∑ j ∈ P.exponents, |P.coeff j| := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hj9 : 10 ≤ j + 1 := by
          have := P.exponents_ge_nine j hj; omega
        have hpow : ‖s‖ ^ 10 ≤ ‖s‖ ^ (j + 1) := pow_le_pow_right₀ hs_ge1 hj9
        have hs_pos : 0 < ‖s‖ ^ (j + 1) := pow_pos (lt_of_lt_of_le zero_lt_one hs_ge1) _
        rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

/-- Exact vertical Bromwich–Laplace representation of `P.eval z` for every `z ∈ ℝ` and `σ > 0`:
`P.eval z = (2π)⁻¹ ∫_{-∞}^{∞} P.laplaceWeight (σ + i t) * exp(-z (σ + i t)) dt`. -/
theorem bromwich_eval (P : SmoothTruncProbe) {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, P.laplaceWeight ((σ : ℂ) + (t : ℂ) * I) *
        Complex.exp ((-(z : ℂ)) * ((σ : ℂ) + (t : ℂ) * I))) =
      ((P.eval z : ℝ) : ℂ) := by
  have hpt : ∀ t : ℝ,
      P.laplaceWeight ((σ : ℂ) + (t : ℂ) * I) *
        Complex.exp ((-(z : ℂ)) * ((σ : ℂ) + (t : ℂ) * I)) =
      ∑ j ∈ P.exponents,
        ((P.coeff j : ℝ) : ℂ) * truncPowKernel j (P.cutoff - z) ((σ : ℂ) + (t : ℂ) * I) := by
    intro t
    unfold laplaceWeight truncPowKernel
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    rw [mul_comm _ (Complex.exp ((-(z : ℂ)) * s)), ← mul_assoc,
      mul_comm (Complex.exp ((-(z : ℂ)) * s)) (Complex.exp ((P.cutoff : ℂ) * s)),
      ← Complex.exp_add, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have harg : (P.cutoff : ℂ) * s + -(z : ℂ) * s = ((P.cutoff - z : ℝ) : ℂ) * s := by
      push_cast; ring
    rw [harg]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum P.exponents (fun j hj => by
    have hj1 : 1 ≤ j := le_trans (by norm_num : 1 ≤ 9) (P.exponents_ge_nine j hj)
    exact (integrable_truncPowKernel hj1 hσ (P.cutoff - z)).const_mul _)]
  rw [Finset.mul_sum]
  unfold eval
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj1 : 1 ≤ j := le_trans (by norm_num : 1 ≤ 9) (P.exponents_ge_nine j hj)
  rw [integral_const_mul, Complex.ofReal_mul]
  have hbr := bromwich_trunc_pow_integral hj1 hσ (P.cutoff - z)
  linear_combination ((P.coeff j : ℝ) : ℂ) * hbr

end SmoothTruncProbe


/-! ### Bromwich Representations for `band` and `bandDeriv` -/

namespace SmoothTruncProbe

/-- Vertical Bromwich transform of `P.band`: `b̂(s) = s * P.laplaceWeight s`. -/
noncomputable def bandLaplace (P : SmoothTruncProbe) (s : ℂ) : ℂ :=
  s * P.laplaceWeight s

/-- Vertical Bromwich transform of `P.bandDeriv`: `(b')^(s) = -s^2 * P.laplaceWeight s`. -/
noncomputable def bandDerivLaplace (P : SmoothTruncProbe) (s : ℂ) : ℂ :=
  -(s ^ 2 * P.laplaceWeight s)

lemma norm_bandLaplace_le (P : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ) (t : ℝ) :
    ‖P.bandLaplace ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (Real.exp (P.cutoff * σ) * ∑ j ∈ P.exponents, |P.coeff j|) / (σ ^ 2 + t ^ 2) ^ 4 := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_ge1 : 1 ≤ ‖s‖ := le_trans hσ1 (norm_vertical_ge_sigma hσ_pos.le t)
  have hs_sq : σ ^ 2 + t ^ 2 = ‖s‖ ^ 2 := sq_add_sq_eq_norm_sq σ t
  unfold bandLaplace
  rw [norm_mul]
  have hb := P.norm_laplaceWeight_le hσ1 t
  have h1 : ‖s‖ * ((Real.exp (P.cutoff * σ) * ∑ j ∈ P.exponents, |P.coeff j|) /
      (σ ^ 2 + t ^ 2) ^ 5) ≤
      (Real.exp (P.cutoff * σ) * ∑ j ∈ P.exponents, |P.coeff j|) / (σ ^ 2 + t ^ 2) ^ 4 := by
    rw [hs_sq, ← pow_mul, ← pow_mul]
    set C := Real.exp (P.cutoff * σ) * ∑ j ∈ P.exponents, |P.coeff j|
    have hC_nn : 0 ≤ C := mul_nonneg (Real.exp_nonneg _)
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le zero_lt_one hs_ge1
    rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hs_pos 10) (pow_pos hs_pos 8)]
    have hpow : ‖s‖ * ‖s‖ ^ 8 ≤ ‖s‖ ^ 10 := by
      have : ‖s‖ * ‖s‖ ^ 8 = ‖s‖ ^ 9 := by ring
      rw [this]
      exact pow_le_pow_right₀ hs_ge1 (by omega)
    have hrw : ‖s‖ * C * ‖s‖ ^ 8 = C * (‖s‖ * ‖s‖ ^ 8) := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hpow hC_nn
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg s)).trans h1

lemma norm_bandDerivLaplace_le (P : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ) (t : ℝ) :
    ‖P.bandDerivLaplace ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (Real.exp (P.cutoff * σ) * ∑ j ∈ P.exponents, |P.coeff j|) / (σ ^ 2 + t ^ 2) ^ 4 := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_sq : σ ^ 2 + t ^ 2 = ‖s‖ ^ 2 := sq_add_sq_eq_norm_sq σ t
  have hs_pos : 0 < σ ^ 2 + t ^ 2 := by
    have : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
    positivity
  unfold bandDerivLaplace
  rw [norm_neg, norm_mul, norm_pow, ← hs_sq]
  have hb := P.norm_laplaceWeight_le hσ1 t
  calc (σ ^ 2 + t ^ 2) * ‖P.laplaceWeight s‖
      ≤ (σ ^ 2 + t ^ 2) *
          ((Real.exp (P.cutoff * σ) * ∑ j ∈ P.exponents, |P.coeff j|) /
            (σ ^ 2 + t ^ 2) ^ 5) :=
        mul_le_mul_of_nonneg_left hb hs_pos.le
    _ = (Real.exp (P.cutoff * σ) * ∑ j ∈ P.exponents, |P.coeff j|) /
          (σ ^ 2 + t ^ 2) ^ 4 := by
        have hp5 : (σ ^ 2 + t ^ 2) ^ 5 = (σ ^ 2 + t ^ 2) * (σ ^ 2 + t ^ 2) ^ 4 := by ring
        rw [hp5]
        field_simp [hs_pos.ne', (pow_pos hs_pos 4).ne']

lemma integrable_norm_bandLaplace (P : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ) :
    Integrable (fun t : ℝ => ‖P.bandLaplace ((σ : ℂ) + (t : ℂ) * I)‖) := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  have hcont : Continuous (fun t : ℝ => ‖P.bandLaplace ((σ : ℂ) + (t : ℂ) * I)‖) := by
    unfold bandLaplace laplaceWeight
    refine Continuous.norm (Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) ?_))
    refine continuous_finsetSum _ (fun j _ => Continuous.div continuous_const (by fun_prop) ?_)
    intro t
    exact pow_ne_zero (j + 1) (norm_vertical_ne_zero hσ_pos t)
  set C := Real.exp (P.cutoff * σ) * ∑ j ∈ P.exponents, |P.coeff j|
  have hdom : Integrable (fun t : ℝ => C * (1 / (σ ^ 2 + t ^ 2))) :=
    (integrable_inv_sq_add_sq hσ_pos).1.const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (P.norm_bandLaplace_le hσ1 t).trans ?_
  have hge1 : 1 ≤ σ ^ 2 + t ^ 2 := by nlinarith only [hσ1, sq_nonneg t]
  have hp : σ ^ 2 + t ^ 2 ≤ (σ ^ 2 + t ^ 2) ^ 4 := by
    simpa using pow_le_pow_right₀ hge1 (by omega : 1 ≤ 4)
  have hC_nn : 0 ≤ C := mul_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left hC_nn (by positivity) hp

lemma integrable_norm_bandDerivLaplace (P : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ) :
    Integrable (fun t : ℝ => ‖P.bandDerivLaplace ((σ : ℂ) + (t : ℂ) * I)‖) := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  have hcont : Continuous (fun t : ℝ => ‖P.bandDerivLaplace ((σ : ℂ) + (t : ℂ) * I)‖) := by
    unfold bandDerivLaplace laplaceWeight
    refine Continuous.norm (Continuous.neg (Continuous.mul (by fun_prop)
      (Continuous.mul (by fun_prop) ?_)))
    refine continuous_finsetSum _ (fun j _ => Continuous.div continuous_const (by fun_prop) ?_)
    intro t
    exact pow_ne_zero (j + 1) (norm_vertical_ne_zero hσ_pos t)
  set C := Real.exp (P.cutoff * σ) * ∑ j ∈ P.exponents, |P.coeff j|
  have hdom : Integrable (fun t : ℝ => C * (1 / (σ ^ 2 + t ^ 2))) :=
    (integrable_inv_sq_add_sq hσ_pos).1.const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (P.norm_bandDerivLaplace_le hσ1 t).trans ?_
  have hge1 : 1 ≤ σ ^ 2 + t ^ 2 := by nlinarith only [hσ1, sq_nonneg t]
  have hp : σ ^ 2 + t ^ 2 ≤ (σ ^ 2 + t ^ 2) ^ 4 := by
    simpa using pow_le_pow_right₀ hge1 (by omega : 1 ≤ 4)
  have hC_nn : 0 ≤ C := mul_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left hC_nn (by positivity) hp

/-- Exact vertical Bromwich–Laplace representation of `P.band l` for every `l ∈ ℝ` and `σ > 0`. -/
theorem bromwich_band (P : SmoothTruncProbe) {σ : ℝ} (hσ : 0 < σ) (l : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, P.bandLaplace ((σ : ℂ) + (t : ℂ) * I) *
        Complex.exp ((-(l : ℂ)) * ((σ : ℂ) + (t : ℂ) * I))) =
      ((P.band l : ℝ) : ℂ) := by
  have hpt : ∀ t : ℝ,
      P.bandLaplace ((σ : ℂ) + (t : ℂ) * I) *
        Complex.exp ((-(l : ℂ)) * ((σ : ℂ) + (t : ℂ) * I)) =
      ∑ j ∈ P.exponents,
        ((P.coeff j : ℝ) : ℂ) *
          truncPowKernel (j - 1) (P.cutoff - l) ((σ : ℂ) + (t : ℂ) * I) := by
    intro t
    unfold bandLaplace laplaceWeight truncPowKernel
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_ne : s ≠ 0 := norm_vertical_ne_zero hσ t
    rw [mul_assoc s, mul_comm (Complex.exp ((P.cutoff : ℂ) * s) * _) (Complex.exp _),
      ← mul_assoc (Complex.exp ((-(l : ℂ)) * s)),
      ← Complex.exp_add, mul_left_comm s, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj9 : 9 ≤ j := P.exponents_ge_nine j hj
    have hj_eq : j + 1 = (j - 1 + 1) + 1 := by omega
    have harg : -(l : ℂ) * s + (P.cutoff : ℂ) * s = ((P.cutoff - l : ℝ) : ℂ) * s := by
      push_cast; ring
    rw [harg, hj_eq, pow_succ s (j - 1 + 1)]
    field_simp [hs_ne, pow_ne_zero (j - 1 + 1) hs_ne]
  simp_rw [hpt]
  rw [integral_finsetSum P.exponents (fun j hj => by
    have hj1 : 1 ≤ j - 1 := by have := P.exponents_ge_nine j hj; omega
    exact (integrable_truncPowKernel hj1 hσ (P.cutoff - l)).const_mul _)]
  rw [Finset.mul_sum]
  unfold band
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj1 : 1 ≤ j - 1 := by have := P.exponents_ge_nine j hj; omega
  rw [integral_const_mul, Complex.ofReal_mul]
  have hbr := bromwich_trunc_pow_integral hj1 hσ (P.cutoff - l)
  linear_combination ((P.coeff j : ℝ) : ℂ) * hbr

/-- Exact vertical Bromwich–Laplace representation of `P.bandDeriv l` for every `l ∈ ℝ` and `σ > 0`. -/
theorem bromwich_bandDeriv (P : SmoothTruncProbe) {σ : ℝ} (hσ : 0 < σ) (l : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, P.bandDerivLaplace ((σ : ℂ) + (t : ℂ) * I) *
        Complex.exp ((-(l : ℂ)) * ((σ : ℂ) + (t : ℂ) * I))) =
      ((P.bandDeriv l : ℝ) : ℂ) := by
  have hpt : ∀ t : ℝ,
      P.bandDerivLaplace ((σ : ℂ) + (t : ℂ) * I) *
        Complex.exp ((-(l : ℂ)) * ((σ : ℂ) + (t : ℂ) * I)) =
      ∑ j ∈ P.exponents,
        ((-P.coeff j : ℝ) : ℂ) *
          truncPowKernel (j - 2) (P.cutoff - l) ((σ : ℂ) + (t : ℂ) * I) := by
    intro t
    unfold bandDerivLaplace laplaceWeight truncPowKernel
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_ne : s ≠ 0 := norm_vertical_ne_zero hσ t
    rw [neg_mul, mul_assoc (s ^ 2),
      mul_comm (Complex.exp ((P.cutoff : ℂ) * s) * _) (Complex.exp _),
      ← mul_assoc (Complex.exp ((-(l : ℂ)) * s)),
      ← Complex.exp_add, mul_left_comm (s ^ 2), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj9 : 9 ≤ j := P.exponents_ge_nine j hj
    have hj_eq : j + 1 = (j - 2 + 1) + 2 := by omega
    have harg : -(l : ℂ) * s + (P.cutoff : ℂ) * s = ((P.cutoff - l : ℝ) : ℂ) * s := by
      push_cast; ring
    rw [harg, hj_eq, pow_add s (j - 2 + 1) 2]
    push_cast
    field_simp [pow_ne_zero 2 hs_ne, pow_ne_zero (j - 2 + 1) hs_ne]
  simp_rw [hpt]
  rw [integral_finsetSum P.exponents (fun j hj => by
    have hj1 : 1 ≤ j - 2 := by have := P.exponents_ge_nine j hj; omega
    exact (integrable_truncPowKernel hj1 hσ (P.cutoff - l)).const_mul _)]
  rw [Finset.mul_sum]
  unfold bandDeriv
  rw [Complex.ofReal_neg, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj1 : 1 ≤ j - 2 := by have := P.exponents_ge_nine j hj; omega
  rw [integral_const_mul, Complex.ofReal_mul]
  have hbr := bromwich_trunc_pow_integral hj1 hσ (P.cutoff - l)
  rw [Complex.ofReal_neg]
  linear_combination -((P.coeff j : ℝ) : ℂ) * hbr

end SmoothTruncProbe

/-! ## Section 2: 1-Probe and 2-Probe Smooth 2D Densities and Exact 2D Laplace Transforms -/

/-- Fundamental 1D exponential Laplace integral on `(0, ∞)`:
`∫_{x > 0} exp(-x * s) dx = 1 / s` whenever `0 < s.re`. -/
lemma integral_Ioi_exp_neg_mul {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * s)) = 1 / s := by
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_re] at hs; exact lt_irrefl 0 hs
  let F : ℝ → ℂ := fun x => -Complex.exp (-(x : ℂ) * s) / s
  have hcont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 := by
    dsimp [F]; fun_prop
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (Complex.exp (-(x : ℂ) * s)) x := by
    intro x _
    dsimp [F]
    have h1 : HasDerivAt (fun u : ℝ => -(u : ℂ) * s) (-s) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).neg.mul_const s
    have h2 := h1.cexp.neg.div_const s
    convert h2 using 1
    field_simp [hs_ne]
  have hint : IntegrableOn (fun x : ℝ => Complex.exp (-(x : ℂ) * s)) (Ioi (0 : ℝ)) volume := by
    have hreal : IntegrableOn (fun x : ℝ => Real.exp (-s.re * x)) (Ioi (0 : ℝ)) volume := by
      have hderiv_r : ∀ x ∈ Ioi (0 : ℝ),
          HasDerivAt (fun u : ℝ => -Real.exp (-s.re * u) / s.re) (Real.exp (-s.re * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun u : ℝ => -s.re * u) (-s.re) x := by
          simpa using (hasDerivAt_id x).const_mul (-s.re)
        have h2 := h1.exp.neg.div_const s.re
        convert h2 using 1
        field_simp [hs.ne']
      have htend_r : Tendsto (fun u : ℝ => -Real.exp (-s.re * u) / s.re) atTop (𝓝 0) := by
        have hm : Tendsto (fun u : ℝ => s.re * u) atTop atTop :=
          Filter.Tendsto.const_mul_atTop hs tendsto_id
        have heq : (fun u : ℝ => -Real.exp (-s.re * u) / s.re) =
            fun u : ℝ => -(Real.exp (-(s.re * u))) / s.re := by
          ext u; ring_nf
        rw [heq]
        simpa [neg_zero, zero_div] using
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).neg.div_const s.re
      exact integrableOn_Ioi_deriv_of_nonneg (by fun_prop) hderiv_r
        (fun _ _ => Real.exp_nonneg _) htend_r
    refine hreal.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (-(x : ℂ) * s)).aestronglyMeasurable
    · rw [Complex.norm_exp]
      have hre : (-(x : ℂ) * s).re = -s.re * x := by simp [mul_re]; ring
      rw [hre]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hnorm_tend : Tendsto (fun x : ℝ => ‖F x‖) atTop (𝓝 0) := by
      have heq : (fun x : ℝ => ‖F x‖) = fun x : ℝ => Real.exp (-(s.re * x)) / ‖s‖ := by
        ext x
        dsimp [F]
        rw [norm_div, norm_neg, Complex.norm_exp]
        have hre : (-(x : ℂ) * s).re = -(s.re * x) := by simp [mul_re]; ring
        rw [hre]
      rw [heq]
      have hmul : Tendsto (fun x : ℝ => s.re * x) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hs tendsto_id
      simpa [zero_div] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).div_const ‖s‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  rw [hval]
  dsimp [F]
  simp only [neg_zero, zero_mul, Complex.exp_zero, zero_sub, neg_div, neg_neg]

lemma integrableOn_exp_neg_mul_real {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun x : ℝ => Real.exp (-σ * x)) (Ioi (0 : ℝ)) volume := by
  have hderiv_r : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ => -Real.exp (-σ * u) / σ) (Real.exp (-σ * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => -σ * u) (-σ) x := by
      simpa using (hasDerivAt_id x).const_mul (-σ)
    have h2 := h1.exp.neg.div_const σ
    convert h2 using 1
    field_simp [hσ.ne']
  have htend_r : Tendsto (fun u : ℝ => -Real.exp (-σ * u) / σ) atTop (𝓝 0) := by
    have hm : Tendsto (fun u : ℝ => σ * u) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hσ tendsto_id
    have heq : (fun u : ℝ => -Real.exp (-σ * u) / σ) =
        fun u : ℝ => -(Real.exp (-(σ * u))) / σ := by
      ext u; ring_nf
    rw [heq]
    simpa [neg_zero, zero_div] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).neg.div_const σ
  exact integrableOn_Ioi_deriv_of_nonneg (by fun_prop) hderiv_r
    (fun _ _ => Real.exp_nonneg _) htend_r

lemma one_add_pow_mul_exp_neg_le (k : ℕ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ k * Real.exp (-σ * x) ≤
      ((2 : ℝ) ^ k * (k.factorial : ℝ) / (min 1 (σ / 2)) ^ k) * Real.exp (-(σ / 2) * x) := by
  set c : ℝ := min 1 (σ / 2)
  have hc_pos : 0 < c := lt_min zero_lt_one (half_pos hσ)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_le_half : c ≤ σ / 2 := min_le_right _ _
  have hcx_nn : 0 ≤ c * x := mul_nonneg hc_pos.le hx
  rcases Nat.eq_zero_or_pos k with rfl | _hk_pos
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith only [hσ, hx])
  · have h1x_pow : (1 + x) ^ k ≤ (2 : ℝ) ^ k * (1 + x ^ k) := by
      by_cases hx1 : x ≤ 1
      · calc (1 + x) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
          _ ≤ (2 : ℝ) ^ k * (1 + x ^ k) :=
              le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx k])
      · push Not at hx1
        calc (1 + x) ^ k ≤ (2 * x) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
          _ = (2 : ℝ) ^ k * x ^ k := mul_pow 2 x k
          _ ≤ (2 : ℝ) ^ k * (1 + x ^ k) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hxk_le : 1 + x ^ k ≤ ((k.factorial : ℝ) / c ^ k) * Real.exp (c * x) := by
      have h0k : (0 : ℕ) ≠ k := by omega
      have hpair_sub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Finset.mem_range.mpr (by omega)
        · rw [Finset.mem_singleton.mp hi']; exact Finset.mem_range.mpr (Nat.lt_succ_self k)
      have htwo_terms : 1 + (c * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * x) := by
        calc 1 + (c * x) ^ k / (k.factorial : ℝ)
            = ∑ i ∈ ({0, k} : Finset ℕ), (c * x) ^ i / (i.factorial : ℝ) := by
              rw [Finset.sum_pair h0k]; simp
          _ ≤ ∑ i ∈ Finset.range (k + 1), (c * x) ^ i / (i.factorial : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ => by positivity)
          _ ≤ Real.exp (c * x) := Real.sum_le_exp_of_nonneg hcx_nn (k + 1)
      have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hck_le1 : c ^ k ≤ 1 := pow_le_one₀ hc_pos.le hc_le1
      have hck_pos : 0 < c ^ k := pow_pos hc_pos k
      rw [div_mul_eq_mul_div, le_div_iff₀ hck_pos]
      calc (1 + x ^ k) * c ^ k = c ^ k + (c * x) ^ k := by rw [mul_pow]; ring
        _ ≤ 1 + (c * x) ^ k := by linarith only [hck_le1]
        _ ≤ (k.factorial : ℝ) + (c * x) ^ k := by linarith only [hfac1]
        _ = (k.factorial : ℝ) * (1 + (c * x) ^ k / (k.factorial : ℝ)) := by
            field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
        _ ≤ (k.factorial : ℝ) * Real.exp (c * x) :=
            mul_le_mul_of_nonneg_left htwo_terms (by positivity)
    have hexp_comb : Real.exp (c * x) * Real.exp (-σ * x) ≤ Real.exp (-(σ / 2) * x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [hc_le_half, hx])
    calc (1 + x) ^ k * Real.exp (-σ * x)
        ≤ ((2 : ℝ) ^ k * (((k.factorial : ℝ) / c ^ k) * Real.exp (c * x))) *
            Real.exp (-σ * x) :=
          mul_le_mul_of_nonneg_right
            (h1x_pow.trans (mul_le_mul_of_nonneg_left hxk_le (by positivity)))
            (Real.exp_nonneg _)
      _ = ((2 : ℝ) ^ k * (k.factorial : ℝ) / c ^ k) *
            (Real.exp (c * x) * Real.exp (-σ * x)) := by ring
      _ ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ) / c ^ k) * Real.exp (-(σ / 2) * x) :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)

/-- Master full-line 1D convolution Fubini lemma: for measurable `f, g : ℝ → ℂ` in `L¹(ℝ)`,
`(x, a) ↦ f a * g (x - a)` is jointly integrable on `ℝ × ℝ` and
`∫ x, ∫ a, f a * g (x - a) = (∫ a, f a) * (∫ b, g b)`. -/
lemma integral_conv_eq_mul {f g : ℝ → ℂ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2)) (volume.prod volume) ∧
    (∫ x : ℝ, ∫ a : ℝ, f a * g (x - a)) = (∫ a : ℝ, f a) * (∫ b : ℝ, g b) := by
  have hswap_int :
      Integrable (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1)) (volume.prod volume) := by
    have hmeas2 : Measurable (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1)) :=
      (hf_meas.comp measurable_fst).mul (hg_meas.comp (measurable_snd.sub measurable_fst))
    rw [integrable_prod_iff hmeas2.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun a => (hg.comp_sub_right a).const_mul (f a), ?_⟩
    have hnorm_eq : (fun a : ℝ => ∫ x : ℝ, ‖f a * g (x - a)‖) =
        fun a : ℝ => ‖f a‖ * ∫ b : ℝ, ‖g b‖ := by
      ext a
      simp_rw [norm_mul, integral_const_mul, integral_sub_right_eq_self (fun x => ‖g x‖) a]
    dsimp only
    rw [hnorm_eq]
    exact hf.norm.mul_const _
  have hprod_int :
      Integrable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2)) (volume.prod volume) := by
    have h1 := hswap_int.swap
    have heq : ((fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1)) ∘ Prod.swap) =
        fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2) := rfl
    rwa [heq] at h1
  refine ⟨hprod_int, ?_⟩
  have hprod_unc :
      Integrable (Function.uncurry fun x a : ℝ => f a * g (x - a)) (volume.prod volume) :=
    hprod_int
  rw [integral_integral_swap hprod_unc]
  have hinner : (fun a : ℝ => ∫ x : ℝ, f a * g (x - a)) =
      fun a : ℝ => f a * ∫ b : ℝ, g b := by
    ext a
    rw [integral_const_mul, integral_sub_right_eq_self g a]
  rw [hinner, integral_mul_const]

/-- Polynomially bounded measurable 1D functions on `[0, ∞)`. -/
def IsPolyBounded1D (u : ℝ → ℂ) : Prop :=
  Measurable u ∧ ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ C * (1 + x) ^ k

/-- Polynomially bounded jointly measurable 2D functions on `[0, ∞)²`. -/
def IsPolyBounded2D (F : ℝ → ℝ → ℂ) : Prop :=
  Measurable (Function.uncurry F) ∧
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ‖F x y‖ ≤ C * (1 + x + y) ^ k

/-- 1D Laplace transform on `[0, ∞)` written as a full-line integral with indicator `0 ≤ x`. -/
noncomputable def laplace1D (u : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, if 0 ≤ x then Complex.exp (-(x : ℂ) * s) * u x else 0

/-- 2D Laplace transform on `[0, ∞)²` written as an iterated full-line integral. -/
noncomputable def laplace2D (F : ℝ → ℝ → ℂ) (s t : ℂ) : ℂ :=
  ∫ x : ℝ, ∫ y : ℝ,
    if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * F x y else 0

lemma integrable_laplace1D_integrand {u : ℝ → ℂ} (hu : IsPolyBounded1D u)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : ℝ => if 0 ≤ x then Complex.exp (-(x : ℂ) * s) * u x else 0) volume := by
  rcases hu with ⟨hmeas, C, k, hC_nn, hbound⟩
  let K : ℝ := C * ((2 : ℝ) ^ k * (k.factorial : ℝ) / (min 1 (s.re / 2)) ^ k)
  have hdom_on :
      IntegrableOn (fun x : ℝ => K * Real.exp (-(s.re / 2) * x)) (Ici (0 : ℝ)) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact (integrableOn_exp_neg_mul_real (half_pos hs)).const_mul K
  have hdom : Integrable
      ((Ici (0 : ℝ)).indicator (fun x : ℝ => K * Real.exp (-(s.re / 2) * x))) volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr hdom_on
  have hexp_meas : Measurable (fun x : ℝ => Complex.exp (-(x : ℂ) * s)) := by fun_prop
  have htarget_meas : Measurable
      (fun x : ℝ => if 0 ≤ x then Complex.exp (-(x : ℂ) * s) * u x else 0) :=
    Measurable.ite measurableSet_Ici (hexp_meas.mul hmeas) measurable_const
  refine hdom.mono' htarget_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : 0 ≤ x
  · have hmem : x ∈ Ici (0 : ℝ) := mem_Ici.mpr hx
    rw [ite_eq_left hx, Set.indicator_of_mem hmem, norm_mul, Complex.norm_exp]
    have hre : (-(x : ℂ) * s).re = -s.re * x := by simp [mul_re]; ring
    rw [hre]
    calc Real.exp (-s.re * x) * ‖u x‖
        ≤ Real.exp (-s.re * x) * (C * (1 + x) ^ k) :=
          mul_le_mul_of_nonneg_left (hbound x hx) (Real.exp_nonneg _)
      _ = C * ((1 + x) ^ k * Real.exp (-s.re * x)) := by ring
      _ ≤ C * (((2 : ℝ) ^ k * (k.factorial : ℝ) / (min 1 (s.re / 2)) ^ k) *
            Real.exp (-(s.re / 2) * x)) :=
          mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_le k hs hx) hC_nn
      _ = K * Real.exp (-(s.re / 2) * x) := by dsimp [K]; ring
  · have hnmem : x ∉ Ici (0 : ℝ) := fun hm => hx (mem_Ici.mp hm)
    rw [ite_eq_right hx, Set.indicator_of_notMem hnmem, norm_zero]

lemma integrable_prod_laplace2D_integrand {F : ℝ → ℝ → ℂ} (hF : IsPolyBounded2D F)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    Integrable (fun p : ℝ × ℝ =>
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then
        Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) * F p.1 p.2
      else 0) (volume.prod volume) := by
  rcases hF with ⟨hmeas, C, k, hC_nn, hbound⟩
  let u₁ : ℝ → ℂ := fun x => (((1 + max 0 x) ^ k : ℝ) : ℂ)
  have hu₁ : IsPolyBounded1D u₁ := by
    refine ⟨by fun_prop, 1, k, zero_le_one, fun x hx => ?_⟩
    dsimp [u₁]
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) k),
      max_eq_right hx, one_mul]
  have hint_x := (integrable_laplace1D_integrand hu₁ hs).norm.const_mul C
  have hint_y := (integrable_laplace1D_integrand hu₁ ht).norm
  have hdom_prod := hint_x.mul_prod hint_y
  have hexp2_meas : Measurable (fun p : ℝ × ℝ =>
      Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t)) := by fun_prop
  have htarget_meas : Measurable (fun p : ℝ × ℝ =>
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then
        Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) * F p.1 p.2
      else 0) :=
    Measurable.ite (measurableSet_Ici.prod measurableSet_Ici)
      (hexp2_meas.mul hmeas) measurable_const
  refine hdom_prod.mono' htarget_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
  · rcases hp with ⟨hx, hy⟩
    rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left hx, ite_eq_left hy]
    have hexp_split : Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) =
        Complex.exp (-(p.1 : ℂ) * s) * Complex.exp (-(p.2 : ℂ) * t) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_split, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_exp, Complex.norm_exp]
    dsimp [u₁]
    rw [Complex.norm_real, Complex.norm_real, max_eq_right hx, max_eq_right hy,
      Real.norm_of_nonneg (pow_nonneg (by linarith) k),
      Real.norm_of_nonneg (pow_nonneg (by linarith) k)]
    have hre_x : (-(p.1 : ℂ) * s).re = -s.re * p.1 := by simp [mul_re]; ring
    have hre_y : (-(p.2 : ℂ) * t).re = -t.re * p.2 := by simp [mul_re]; ring
    rw [hre_x, hre_y]
    have hxy_le : (1 + p.1 + p.2) ^ k ≤ (1 + p.1) ^ k * (1 + p.2) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ k
      nlinarith only [hx, hy]
    calc (Real.exp (-s.re * p.1) * Real.exp (-t.re * p.2)) * ‖F p.1 p.2‖
        ≤ (Real.exp (-s.re * p.1) * Real.exp (-t.re * p.2)) *
            (C * ((1 + p.1) ^ k * (1 + p.2) ^ k)) :=
          mul_le_mul_of_nonneg_left
            ((hbound p.1 p.2 hx hy).trans (mul_le_mul_of_nonneg_left hxy_le hC_nn))
            (by positivity)
      _ = (C * (Real.exp (-s.re * p.1) * (1 + p.1) ^ k)) *
            (Real.exp (-t.re * p.2) * (1 + p.2) ^ k) := by ring
  · rw [ite_eq_right hp, norm_zero]
    positivity

lemma laplace2D_add {F G : ℝ → ℝ → ℂ} (hF : IsPolyBounded2D F) (hG : IsPolyBounded2D G)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    laplace2D (fun x y => F x y + G x y) s t = laplace2D F s t + laplace2D G s t := by
  unfold laplace2D
  let PF : ℝ × ℝ → ℂ := fun p =>
    if 0 ≤ p.1 ∧ 0 ≤ p.2 then Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) * F p.1 p.2 else 0
  let PG : ℝ × ℝ → ℂ := fun p =>
    if 0 ≤ p.1 ∧ 0 ≤ p.2 then Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) * G p.1 p.2 else 0
  have hF_p : Integrable PF (volume.prod volume) := integrable_prod_laplace2D_integrand hF hs ht
  have hG_p : Integrable PG (volume.prod volume) := integrable_prod_laplace2D_integrand hG hs ht
  have hFG_p : Integrable (fun p => PF p + PG p) (volume.prod volume) := hF_p.add hG_p
  have hsplit : ∀ x y : ℝ,
      (if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * (F x y + G x y) else 0) =
      PF (x, y) + PG (x, y) := by
    intro x y
    dsimp [PF, PG]
    by_cases h : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, mul_add]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]
  simp_rw [hsplit]
  have h1 := (integral_prod (fun p => PF p + PG p) hFG_p).symm
  have h2 := integral_prod PF hF_p
  have h3 := integral_prod PG hG_p
  exact h1.trans ((integral_add hF_p hG_p).trans (congrArg₂ (· + ·) h2 h3))

lemma laplace2D_const_mul (c : ℂ) (F : ℝ → ℝ → ℂ) (s t : ℂ) :
    laplace2D (fun x y => c * F x y) s t = c * laplace2D F s t := by
  unfold laplace2D
  have hpt : ∀ x y : ℝ,
      (if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * (c * F x y) else 0) =
      c * (if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * F x y else 0) := by
    intro x y
    by_cases h : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left h, ite_eq_left h]; ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  simp_rw [hpt, integral_const_mul]

lemma laplace2D_sub {F G : ℝ → ℝ → ℂ} (hF : IsPolyBounded2D F) (hG : IsPolyBounded2D G)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    laplace2D (fun x y => F x y - G x y) s t = laplace2D F s t - laplace2D G s t := by
  have hnegG : IsPolyBounded2D (fun x y => (-1 : ℂ) * G x y) := by
    rcases hG with ⟨hm, C, k, hC, hb⟩
    refine ⟨measurable_const.mul hm, C, k, hC, fun x y hx hy => ?_⟩
    simpa using hb x y hx hy
  have heq : (fun x y => F x y - G x y) = fun x y => F x y + (-1 : ℂ) * G x y := by
    ext x y; ring
  rw [heq, laplace2D_add hF hnegG hs ht, laplace2D_const_mul]
  ring

lemma isPolyBounded2D_add {F G : ℝ → ℝ → ℂ}
    (hF : IsPolyBounded2D F) (hG : IsPolyBounded2D G) :
    IsPolyBounded2D (fun x y => F x y + G x y) := by
  rcases hF with ⟨hm1, C1, k1, hC1, h1⟩
  rcases hG with ⟨hm2, C2, k2, hC2, h2⟩
  refine ⟨hm1.add hm2, C1 + C2, max k1 k2, add_nonneg hC1 hC2, fun x y hx hy => ?_⟩
  have hp1 : (1 + x + y) ^ k1 ≤ (1 + x + y) ^ max k1 k2 :=
    pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  have hp2 : (1 + x + y) ^ k2 ≤ (1 + x + y) ^ max k1 k2 :=
    pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  refine (norm_add_le _ _).trans ?_
  calc ‖F x y‖ + ‖G x y‖
      ≤ C1 * (1 + x + y) ^ k1 + C2 * (1 + x + y) ^ k2 := add_le_add (h1 x y hx hy) (h2 x y hx hy)
    _ ≤ C1 * (1 + x + y) ^ max k1 k2 + C2 * (1 + x + y) ^ max k1 k2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 hC1) (mul_le_mul_of_nonneg_left hp2 hC2)
    _ = (C1 + C2) * (1 + x + y) ^ max k1 k2 := by ring

lemma isPolyBounded2D_const_mul (c : ℂ) {F : ℝ → ℝ → ℂ} (hF : IsPolyBounded2D F) :
    IsPolyBounded2D (fun x y => c * F x y) := by
  rcases hF with ⟨hm, C, k, hC, hb⟩
  refine ⟨measurable_const.mul hm, ‖c‖ * C, k, mul_nonneg (norm_nonneg c) hC, fun x y hx hy => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x y hx hy) (norm_nonneg c)

lemma laplace1D_eq_Ioi (u : ℝ → ℂ) (s : ℂ) :
    laplace1D u s = ∫ x : ℝ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * s) * u x := by
  unfold laplace1D
  have hind : (fun x : ℝ => if 0 ≤ x then Complex.exp (-(x : ℂ) * s) * u x else 0) =
      (Ici (0 : ℝ)).indicator (fun x => Complex.exp (-(x : ℂ) * s) * u x) := by
    ext x; simp [Set.indicator]
  rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

lemma laplace1D_exp {u s : ℂ} (hs : 0 < (s + u).re) :
    laplace1D (fun x : ℝ => Complex.exp (-(x : ℂ) * u)) s = 1 / (s + u) := by
  rw [laplace1D_eq_Ioi]
  have hpt : (fun x : ℝ => Complex.exp (-(x : ℂ) * s) * Complex.exp (-(x : ℂ) * u)) =
      fun x : ℝ => Complex.exp (-(x : ℂ) * (s + u)) := by
    ext x; rw [← Complex.exp_add]; congr 1; ring
  rw [hpt]
  exact integral_Ioi_exp_neg_mul hs

lemma laplace1D_const_one {s : ℂ} (hs : 0 < s.re) :
    laplace1D (fun _ : ℝ => (1 : ℂ)) s = 1 / s := by
  simpa using laplace1D_exp (u := 0) (by simpa using hs)

/-! ### Quadrant Convolution Combinators and Exact Laplace Factorization -/

/-- 1D quadrant convolution `(u ⋆₁ v)(x) = ∫_{0 ≤ a ≤ x} u(a) v(x - a) da`. -/
noncomputable def conv1D (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ a : ℝ, (if 0 ≤ a then u a else 0) * (if 0 ≤ x - a then v (x - a) else 0)

/-- 2D tensor product `(u ⊗₂ v)(x, y) = u(x) v(y)`. -/
def tensor2D (u v : ℝ → ℂ) (x y : ℝ) : ℂ :=
  u x * v y

/-- Pushforward `(d, u) ↦ 1_{0 ≤ y ≤ x} d(y) u(x - y)`. -/
noncomputable def diagPush1 (d u : ℝ → ℂ) (x y : ℝ) : ℂ :=
  if 0 ≤ y ∧ 0 ≤ x - y then d y * u (x - y) else 0

/-- Strict-diagonal pushforward `(d, v) ↦ 1_{0 ≤ x ∧ 0 < y - x} d(x) v(y - x)`. -/
noncomputable def diagPush2Strict (d v : ℝ → ℂ) (x y : ℝ) : ℂ :=
  if 0 ≤ x ∧ 0 < y - x then d x * v (y - x) else 0

/-- Pushforward `(d, v) ↦ 1_{0 ≤ x ≤ y} d(x) v(y - x)`. -/
noncomputable def diagPush2 (d v : ℝ → ℂ) (x y : ℝ) : ℂ :=
  if 0 ≤ x ∧ 0 ≤ y - x then d x * v (y - x) else 0

/-- 1D axis-1 convolution `(u ⋆_{1,x} F)(x, y) = ∫_{0 ≤ a ≤ x} u(a) F(x - a, y) da`. -/
noncomputable def conv1Dx (u : ℝ → ℂ) (F : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∫ a : ℝ, (if 0 ≤ a then u a else 0) * (if 0 ≤ x - a ∧ 0 ≤ y then F (x - a) y else 0)

/-- 1D axis-2 convolution `(v ⋆_{1,y} F)(x, y) = ∫_{0 ≤ b ≤ y} v(b) F(x, y - b) db`. -/
noncomputable def conv1Dy (v : ℝ → ℂ) (F : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∫ b : ℝ, (if 0 ≤ b then v b else 0) * (if 0 ≤ x ∧ 0 ≤ y - b then F x (y - b) else 0)

/-- Diagonal convolution `(d ⋆_diag F)(x, y) = ∫_{0 ≤ z ≤ min(x, y)} d(z) F(x - z, y - z) dz`. -/
noncomputable def convDiag (d : ℝ → ℂ) (F : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∫ z : ℝ, (if 0 ≤ z then d z else 0) *
    (if 0 ≤ x - z ∧ 0 ≤ y - z then F (x - z) (y - z) else 0)

/-- 2D quadrant convolution `(F ⋆₂ G)(x, y) = ∫_{0 ≤ a ≤ x} ∫_{0 ≤ b ≤ y} F(a, b) G(x - a, y - b) db da`. -/
noncomputable def conv2D (F G : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∫ a : ℝ, ∫ b : ℝ,
    (if 0 ≤ a ∧ 0 ≤ b then F a b else 0) *
      (if 0 ≤ x - a ∧ 0 ≤ y - b then G (x - a) (y - b) else 0)

lemma isPolyBounded1D_const (c : ℂ) : IsPolyBounded1D (fun _ => c) :=
  ⟨measurable_const, ‖c‖, 0, norm_nonneg c, fun _ _ => by simp⟩

lemma isPolyBounded1D_exp_neg {w : ℂ} (hw : 0 ≤ w.re) :
    IsPolyBounded1D (fun x : ℝ => Complex.exp (-(x : ℂ) * w)) := by
  refine ⟨by fun_prop, 1, 0, zero_le_one, fun x hx => ?_⟩
  rw [pow_zero, mul_one, Complex.norm_exp]
  have hre : (-(x : ℂ) * w).re = -w.re * x := by simp [mul_re]; ring
  rw [hre]
  exact Real.exp_le_one_iff.mpr (by nlinarith only [hw, hx])

lemma isPolyBounded1D_const_mul (c : ℂ) {u : ℝ → ℂ} (hu : IsPolyBounded1D u) :
    IsPolyBounded1D (fun x => c * u x) := by
  rcases hu with ⟨hm, C, k, hC, hb⟩
  refine ⟨measurable_const.mul hm, ‖c‖ * C, k, mul_nonneg (norm_nonneg c) hC, fun x hx => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg c)

lemma isPolyBounded1D_sub {u v : ℝ → ℂ} (hu : IsPolyBounded1D u) (hv : IsPolyBounded1D v) :
    IsPolyBounded1D (fun x => u x - v x) := by
  rcases hu with ⟨hm1, C1, k1, hC1, h1⟩
  rcases hv with ⟨hm2, C2, k2, hC2, h2⟩
  refine ⟨hm1.sub hm2, C1 + C2, max k1 k2, add_nonneg hC1 hC2, fun x hx => ?_⟩
  have hp1 : (1 + x) ^ k1 ≤ (1 + x) ^ max k1 k2 :=
    pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  have hp2 : (1 + x) ^ k2 ≤ (1 + x) ^ max k1 k2 :=
    pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  refine (norm_sub_le _ _).trans ?_
  calc ‖u x‖ + ‖v x‖
      ≤ C1 * (1 + x) ^ k1 + C2 * (1 + x) ^ k2 := add_le_add (h1 x hx) (h2 x hx)
    _ ≤ C1 * (1 + x) ^ max k1 k2 + C2 * (1 + x) ^ max k1 k2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 hC1) (mul_le_mul_of_nonneg_left hp2 hC2)
    _ = (C1 + C2) * (1 + x) ^ max k1 k2 := by ring

lemma isPolyBounded2D_tensor2D {u v : ℝ → ℂ}
    (hu : IsPolyBounded1D u) (hv : IsPolyBounded1D v) :
    IsPolyBounded2D (tensor2D u v) := by
  rcases hu with ⟨hmu, Cu, ku, hCu, hbu⟩
  rcases hv with ⟨hmv, Cv, kv, hCv, hbv⟩
  refine ⟨(hmu.comp measurable_fst).mul (hmv.comp measurable_snd),
    Cu * Cv, ku + kv, mul_nonneg hCu hCv, fun x y hx hy => ?_⟩
  dsimp [tensor2D]
  rw [norm_mul, pow_add]
  have hx_le : (1 + x) ^ ku ≤ (1 + x + y) ^ ku :=
    pow_le_pow_left₀ (by linarith) (by linarith) ku
  have hy_le : (1 + y) ^ kv ≤ (1 + x + y) ^ kv :=
    pow_le_pow_left₀ (by linarith) (by linarith) kv
  calc ‖u x‖ * ‖v y‖
      ≤ (Cu * (1 + x) ^ ku) * (Cv * (1 + y) ^ kv) :=
        mul_le_mul (hbu x hx) (hbv y hy) (norm_nonneg _) (mul_nonneg hCu (pow_nonneg (by linarith) ku))
    _ ≤ (Cu * (1 + x + y) ^ ku) * (Cv * (1 + x + y) ^ kv) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx_le hCu)
          (mul_le_mul_of_nonneg_left hy_le hCv)
          (mul_nonneg hCv (pow_nonneg (by linarith) kv))
          (mul_nonneg hCu (pow_nonneg (by linarith) ku))
    _ = Cu * Cv * ((1 + x + y) ^ ku * (1 + x + y) ^ kv) := by ring

lemma isPolyBounded2D_diagPush1 {d u : ℝ → ℂ}
    (hd : IsPolyBounded1D d) (hu : IsPolyBounded1D u) :
    IsPolyBounded2D (diagPush1 d u) := by
  rcases hd with ⟨hmd, Cd, kd, hCd, hbd⟩
  rcases hu with ⟨hmu, Cu, ku, hCu, hbu⟩
  have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 - p.2} :=
    (measurableSet_Ici.preimage measurable_snd).inter
      (measurableSet_Ici.preimage (measurable_fst.sub measurable_snd))
  have hmeas : Measurable (Function.uncurry (diagPush1 d u)) := by
    refine Measurable.ite hset ?_ measurable_const
    exact (hmd.comp measurable_snd).mul (hmu.comp (measurable_fst.sub measurable_snd))
  refine ⟨hmeas, Cd * Cu, kd + ku, mul_nonneg hCd hCu, fun x y hx _hy => ?_⟩
  dsimp [diagPush1]
  by_cases hxy : 0 ≤ y ∧ 0 ≤ x - y
  · rw [ite_eq_left hxy, norm_mul, pow_add]
    have hy0 : 0 ≤ y := hxy.1
    have hxy0 : 0 ≤ x - y := hxy.2
    have h1 : (1 + y) ^ kd ≤ (1 + x + y) ^ kd :=
      pow_le_pow_left₀ (by linarith) (by linarith) kd
    have h2 : (1 + (x - y)) ^ ku ≤ (1 + x + y) ^ ku :=
      pow_le_pow_left₀ (by linarith) (by linarith) ku
    calc ‖d y‖ * ‖u (x - y)‖
        ≤ (Cd * (1 + y) ^ kd) * (Cu * (1 + (x - y)) ^ ku) :=
          mul_le_mul (hbd y hy0) (hbu (x - y) hxy0) (norm_nonneg _)
            (mul_nonneg hCd (pow_nonneg (by linarith) kd))
      _ ≤ (Cd * (1 + x + y) ^ kd) * (Cu * (1 + x + y) ^ ku) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hCd)
            (mul_le_mul_of_nonneg_left h2 hCu)
            (mul_nonneg hCu (pow_nonneg (by linarith) ku))
            (mul_nonneg hCd (pow_nonneg (by linarith) kd))
      _ = Cd * Cu * ((1 + x + y) ^ kd * (1 + x + y) ^ ku) := by ring
  · rw [ite_eq_right hxy, norm_zero]
    exact mul_nonneg (mul_nonneg hCd hCu) (pow_nonneg (by linarith [hx, _hy]) _)

lemma isPolyBounded2D_diagPush2Strict {d v : ℝ → ℂ}
    (hd : IsPolyBounded1D d) (hv : IsPolyBounded1D v) :
    IsPolyBounded2D (diagPush2Strict d v) := by
  rcases hd with ⟨hmd, Cd, kd, hCd, hbd⟩
  rcases hv with ⟨hmv, Cv, kv, hCv, hbv⟩
  have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 - p.1} :=
    (measurableSet_Ici.preimage measurable_fst).inter
      (measurableSet_Ioi.preimage (measurable_snd.sub measurable_fst))
  have hmeas : Measurable (Function.uncurry (diagPush2Strict d v)) := by
    refine Measurable.ite hset ?_ measurable_const
    exact (hmd.comp measurable_fst).mul (hmv.comp (measurable_snd.sub measurable_fst))
  refine ⟨hmeas, Cd * Cv, kd + kv, mul_nonneg hCd hCv, fun x y _hx hy => ?_⟩
  dsimp [diagPush2Strict]
  by_cases hxy : 0 ≤ x ∧ 0 < y - x
  · rw [ite_eq_left hxy, norm_mul, pow_add]
    have hx0 : 0 ≤ x := hxy.1
    have hyx0 : 0 ≤ y - x := hxy.2.le
    have h1 : (1 + x) ^ kd ≤ (1 + x + y) ^ kd :=
      pow_le_pow_left₀ (by linarith) (by linarith) kd
    have h2 : (1 + (y - x)) ^ kv ≤ (1 + x + y) ^ kv :=
      pow_le_pow_left₀ (by linarith) (by linarith) kv
    calc ‖d x‖ * ‖v (y - x)‖
        ≤ (Cd * (1 + x) ^ kd) * (Cv * (1 + (y - x)) ^ kv) :=
          mul_le_mul (hbd x hx0) (hbv (y - x) hyx0) (norm_nonneg _)
            (mul_nonneg hCd (pow_nonneg (by linarith) kd))
      _ ≤ (Cd * (1 + x + y) ^ kd) * (Cv * (1 + x + y) ^ kv) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hCd)
            (mul_le_mul_of_nonneg_left h2 hCv)
            (mul_nonneg hCv (pow_nonneg (by linarith) kv))
            (mul_nonneg hCd (pow_nonneg (by linarith) kd))
      _ = Cd * Cv * ((1 + x + y) ^ kd * (1 + x + y) ^ kv) := by ring
  · rw [ite_eq_right hxy, norm_zero]
    exact mul_nonneg (mul_nonneg hCd hCv) (pow_nonneg (by linarith [_hx, hy]) _)

lemma isPolyBounded2D_diagPush2 {d v : ℝ → ℂ}
    (hd : IsPolyBounded1D d) (hv : IsPolyBounded1D v) :
    IsPolyBounded2D (diagPush2 d v) := by
  rcases hd with ⟨hmd, Cd, kd, hCd, hbd⟩
  rcases hv with ⟨hmv, Cv, kv, hCv, hbv⟩
  have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 - p.1} :=
    (measurableSet_Ici.preimage measurable_fst).inter
      (measurableSet_Ici.preimage (measurable_snd.sub measurable_fst))
  have hmeas : Measurable (Function.uncurry (diagPush2 d v)) := by
    refine Measurable.ite hset ?_ measurable_const
    exact (hmd.comp measurable_fst).mul (hmv.comp (measurable_snd.sub measurable_fst))
  refine ⟨hmeas, Cd * Cv, kd + kv, mul_nonneg hCd hCv, fun x y _hx hy => ?_⟩
  dsimp [diagPush2]
  by_cases hxy : 0 ≤ x ∧ 0 ≤ y - x
  · rw [ite_eq_left hxy, norm_mul, pow_add]
    have hx0 : 0 ≤ x := hxy.1
    have hyx0 : 0 ≤ y - x := hxy.2
    have h1 : (1 + x) ^ kd ≤ (1 + x + y) ^ kd :=
      pow_le_pow_left₀ (by linarith) (by linarith) kd
    have h2 : (1 + (y - x)) ^ kv ≤ (1 + x + y) ^ kv :=
      pow_le_pow_left₀ (by linarith) (by linarith) kv
    calc ‖d x‖ * ‖v (y - x)‖
        ≤ (Cd * (1 + x) ^ kd) * (Cv * (1 + (y - x)) ^ kv) :=
          mul_le_mul (hbd x hx0) (hbv (y - x) hyx0) (norm_nonneg _)
            (mul_nonneg hCd (pow_nonneg (by linarith) kd))
      _ ≤ (Cd * (1 + x + y) ^ kd) * (Cv * (1 + x + y) ^ kv) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hCd)
            (mul_le_mul_of_nonneg_left h2 hCv)
            (mul_nonneg hCv (pow_nonneg (by linarith) kv))
            (mul_nonneg hCd (pow_nonneg (by linarith) kd))
      _ = Cd * Cv * ((1 + x + y) ^ kd * (1 + x + y) ^ kv) := by ring
  · rw [ite_eq_right hxy, norm_zero]
    exact mul_nonneg (mul_nonneg hCd hCv) (pow_nonneg (by linarith [_hx, hy]) _)

lemma laplace1D_conv1D {u v : ℝ → ℂ} (hu : IsPolyBounded1D u) (hv : IsPolyBounded1D v)
    {s : ℂ} (hs : 0 < s.re) :
    laplace1D (conv1D u v) s = laplace1D u s * laplace1D v s := by
  let gu : ℝ → ℂ := fun a => if 0 ≤ a then Complex.exp (-(a : ℂ) * s) * u a else 0
  let gv : ℝ → ℂ := fun b => if 0 ≤ b then Complex.exp (-(b : ℂ) * s) * v b else 0
  have hexp_m : Measurable (fun x : ℝ => Complex.exp (-(x : ℂ) * s)) := by fun_prop
  have hgu_m : Measurable gu := Measurable.ite measurableSet_Ici (hexp_m.mul hu.1) measurable_const
  have hgv_m : Measurable gv := Measurable.ite measurableSet_Ici (hexp_m.mul hv.1) measurable_const
  have hgu := integrable_laplace1D_integrand hu hs
  have hgv := integrable_laplace1D_integrand hv hs
  unfold laplace1D conv1D
  have hpt : ∀ x : ℝ,
      (if 0 ≤ x then
        Complex.exp (-(x : ℂ) * s) *
          ∫ a : ℝ, (if 0 ≤ a then u a else 0) * (if 0 ≤ x - a then v (x - a) else 0)
      else 0) =
      ∫ a : ℝ, gu a * gv (x - a) := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp [gu, gv]
      by_cases ha : 0 ≤ a <;> by_cases hxa : 0 ≤ x - a
      · rw [ite_eq_left ha, ite_eq_left hxa, ite_eq_left ha, ite_eq_left hxa]
        have hexp : Complex.exp (-(x : ℂ) * s) =
            Complex.exp (-(a : ℂ) * s) * Complex.exp (-((x - a : ℝ) : ℂ) * s) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      · rw [ite_eq_right hxa, ite_eq_right hxa, mul_zero, mul_zero, mul_zero]
      · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, mul_zero, zero_mul]
      · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, mul_zero, zero_mul]
    · rw [ite_eq_right hx]
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun a => ?_)
      dsimp [gu, gv]
      by_cases ha : 0 ≤ a
      · have hxa : ¬ (0 ≤ x - a) := by linarith only [hx, ha]
        rw [ite_eq_right hxa, mul_zero]
      · rw [ite_eq_right ha, zero_mul]
  simp_rw [hpt]
  exact (integral_conv_eq_mul hgu_m hgv_m hgu hgv).2

lemma laplace2D_tensor2D (u v : ℝ → ℂ) (s t : ℂ) :
    laplace2D (tensor2D u v) s t = laplace1D u s * laplace1D v t := by
  unfold laplace2D tensor2D laplace1D
  have hpt : ∀ x y : ℝ,
      (if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * (u x * v y) else 0) =
      (if 0 ≤ x then Complex.exp (-(x : ℂ) * s) * u x else 0) *
        (if 0 ≤ y then Complex.exp (-(y : ℂ) * t) * v y else 0) := by
    intro x y
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left hx, ite_eq_left hy]
      have hexp : Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) =
          Complex.exp (-(x : ℂ) * s) * Complex.exp (-(y : ℂ) * t) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    · rw [ite_eq_right (fun h => hy h.2), ite_eq_right hy, mul_zero]
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx, zero_mul]
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx, zero_mul]
  simp_rw [hpt, integral_const_mul, integral_mul_const]

lemma laplace2D_diagPush1 {d u : ℝ → ℂ} (hd : IsPolyBounded1D d) (hu : IsPolyBounded1D u)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    laplace2D (diagPush1 d u) s t = laplace1D d (s + t) * laplace1D u s := by
  have hst : 0 < (s + t).re := by simp [add_re]; linarith only [hs, ht]
  let fd : ℝ → ℂ := fun y => if 0 ≤ y then Complex.exp (-(y : ℂ) * (s + t)) * d y else 0
  let gu : ℝ → ℂ := fun q => if 0 ≤ q then Complex.exp (-(q : ℂ) * s) * u q else 0
  have hexp_st : Measurable (fun y : ℝ => Complex.exp (-(y : ℂ) * (s + t))) := by fun_prop
  have hexp_s : Measurable (fun q : ℝ => Complex.exp (-(q : ℂ) * s)) := by fun_prop
  have hfd_meas : Measurable fd :=
    Measurable.ite measurableSet_Ici (hexp_st.mul hd.1) measurable_const
  have hgu_meas : Measurable gu :=
    Measurable.ite measurableSet_Ici (hexp_s.mul hu.1) measurable_const
  have hfd_int := integrable_laplace1D_integrand hd hst
  have hgu_int := integrable_laplace1D_integrand hu hs
  unfold laplace2D diagPush1
  have hpt : ∀ x y : ℝ,
      (if 0 ≤ x ∧ 0 ≤ y then
        Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) *
          (if 0 ≤ y ∧ 0 ≤ x - y then d y * u (x - y) else 0)
      else 0) = fd y * gu (x - y) := by
    intro x y
    dsimp [fd, gu]
    by_cases hy : 0 ≤ y <;> by_cases hxy : 0 ≤ x - y
    · have hx : 0 ≤ x := by linarith only [hy, hxy]
      rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ⟨hy, hxy⟩, ite_eq_left hy, ite_eq_left hxy]
      have hexp : Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) =
          Complex.exp (-(y : ℂ) * (s + t)) * Complex.exp (-((x - y : ℝ) : ℂ) * s) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    · rw [ite_eq_right hxy, mul_zero]
      by_cases hx : 0 ≤ x
      · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_right (fun h => hxy h.2), mul_zero]
      · rw [ite_eq_right (fun h => hx h.1)]
    · rw [ite_eq_right (fun h => hy h.2), ite_eq_right hy, zero_mul]
    · rw [ite_eq_right (fun h => hy h.2), ite_eq_right hy, zero_mul]
  simp_rw [hpt]
  exact (integral_conv_eq_mul hfd_meas hgu_meas hfd_int hgu_int).2

lemma laplace2D_diagPush2Strict {d v : ℝ → ℂ} {s t : ℂ} :
    laplace2D (diagPush2Strict d v) s t = laplace1D d (s + t) * laplace1D v t := by
  let fd : ℝ → ℂ := fun x => if 0 ≤ x then Complex.exp (-(x : ℂ) * (s + t)) * d x else 0
  let gv : ℝ → ℂ := fun q => if 0 < q then Complex.exp (-(q : ℂ) * t) * v q else 0
  unfold laplace2D diagPush2Strict
  have hpt : ∀ x y : ℝ,
      (if 0 ≤ x ∧ 0 ≤ y then
        Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) *
          (if 0 ≤ x ∧ 0 < y - x then d x * v (y - x) else 0)
      else 0) = fd x * gv (y - x) := by
    intro x y
    dsimp [fd, gv]
    by_cases hx : 0 ≤ x <;> by_cases hyx : 0 < y - x
    · have hy : 0 ≤ y := by linarith only [hx, hyx]
      rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ⟨hx, hyx⟩, ite_eq_left hx, ite_eq_left hyx]
      have hexp : Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) =
          Complex.exp (-(x : ℂ) * (s + t)) * Complex.exp (-((y - x : ℝ) : ℂ) * t) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    · rw [ite_eq_right hyx, mul_zero]
      by_cases hy : 0 ≤ y
      · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_right (fun h => hyx h.2), mul_zero]
      · rw [ite_eq_right (fun h => hy h.2)]
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx, zero_mul]
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx, zero_mul]
  simp_rw [hpt, integral_const_mul, integral_sub_right_eq_self gv, integral_mul_const]
  congr 1
  dsimp [gv]
  rw [laplace1D_eq_Ioi]
  have hind : (fun q : ℝ => if 0 < q then Complex.exp (-(q : ℂ) * t) * v q else 0) =
      (Ioi (0 : ℝ)).indicator (fun q => Complex.exp (-(q : ℂ) * t) * v q) := by
    ext q; simp [Set.indicator]
  rw [hind, integral_indicator measurableSet_Ioi]

lemma laplace2D_diagPush2 {d v : ℝ → ℂ} {s t : ℂ} :
    laplace2D (diagPush2 d v) s t = laplace1D d (s + t) * laplace1D v t := by
  let fd : ℝ → ℂ := fun x => if 0 ≤ x then Complex.exp (-(x : ℂ) * (s + t)) * d x else 0
  let gv : ℝ → ℂ := fun q => if 0 ≤ q then Complex.exp (-(q : ℂ) * t) * v q else 0
  unfold laplace2D diagPush2
  have hpt : ∀ x y : ℝ,
      (if 0 ≤ x ∧ 0 ≤ y then
        Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) *
          (if 0 ≤ x ∧ 0 ≤ y - x then d x * v (y - x) else 0)
      else 0) = fd x * gv (y - x) := by
    intro x y
    dsimp [fd, gv]
    by_cases hx : 0 ≤ x <;> by_cases hyx : 0 ≤ y - x
    · have hy : 0 ≤ y := by linarith only [hx, hyx]
      rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ⟨hx, hyx⟩, ite_eq_left hx, ite_eq_left hyx]
      have hexp : Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) =
          Complex.exp (-(x : ℂ) * (s + t)) * Complex.exp (-((y - x : ℝ) : ℂ) * t) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    · rw [ite_eq_right hyx, mul_zero]
      by_cases hy : 0 ≤ y
      · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_right (fun h => hyx h.2), mul_zero]
      · rw [ite_eq_right (fun h => hy h.2)]
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx, zero_mul]
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx, zero_mul]
  simp_rw [hpt, integral_const_mul, integral_sub_right_eq_self gv, integral_mul_const]
  rfl

/-- Smooth 1-probe 2D density `D₁[b](ξ, η) = (1 / 2) b(|ξ - η|) + (1 / 2) b(ξ + η)`. -/
noncomputable def probe1KernelC (b : ℝ → ℂ) (ξ η : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * b |ξ - η| + ((1 / 2 : ℝ) : ℂ) * b (ξ + η)

/-- Real 1-probe 2D density for a `SmoothTruncProbe`. -/
noncomputable def probe1Density (P : SmoothTruncProbe) (ξ η : ℝ) : ℝ :=
  (1 / 2 : ℝ) * P.band |ξ - η| + (1 / 2 : ℝ) * P.band (ξ + η)

lemma probe1Density_ofReal (P : SmoothTruncProbe) (ξ η : ℝ) :
    ((probe1Density P ξ η : ℝ) : ℂ) = probe1KernelC (fun l => ((P.band l : ℝ) : ℂ)) ξ η := by
  unfold probe1Density probe1KernelC
  push_cast; ring

/-- Exact Bromwich superposition of `probe1Density P ξ η` in terms of exponential kernels. -/
lemma probe1Density_bromwich (P : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ) (ξ η : ℝ) :
    ((probe1Density P ξ η : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, P.bandLaplace ((σ : ℂ) + (t : ℂ) * I) *
          probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t : ℂ) * I))) ξ η := by
  have hσ : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  have hb1 := P.bromwich_band hσ |ξ - η|
  have hb2 := P.bromwich_band hσ (ξ + η)
  have hint_all : ∀ l : ℝ,
      Integrable (fun t : ℝ =>
        P.bandLaplace ((σ : ℂ) + (t : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t : ℂ) * I))) := by
    intro l
    have hexp_l : Continuous (fun t : ℝ =>
        Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t : ℂ) * I))) := by fun_prop
    have hcont : Continuous (fun t : ℝ =>
        P.bandLaplace ((σ : ℂ) + (t : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t : ℂ) * I))) := by
      unfold SmoothTruncProbe.bandLaplace SmoothTruncProbe.laplaceWeight
      refine Continuous.mul (Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) ?_)) hexp_l
      refine continuous_finsetSum _ (fun j _ => Continuous.div continuous_const (by fun_prop) ?_)
      intro t; exact pow_ne_zero (j + 1) (norm_vertical_ne_zero hσ t)
    refine ((P.integrable_norm_bandLaplace hσ1).mul_const (Real.exp (-l * σ))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(l : ℂ) * ((σ : ℂ) + (t : ℂ) * I)).re = -l * σ := by simp [mul_re]
    rw [hre]
  have hpt : ∀ t : ℝ,
      P.bandLaplace ((σ : ℂ) + (t : ℂ) * I) *
        probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t : ℂ) * I))) ξ η =
      ((1 / 2 : ℝ) : ℂ) *
        (P.bandLaplace ((σ : ℂ) + (t : ℂ) * I) *
          Complex.exp ((-((|ξ - η| : ℝ) : ℂ)) * ((σ : ℂ) + (t : ℂ) * I))) +
      ((1 / 2 : ℝ) : ℂ) *
        (P.bandLaplace ((σ : ℂ) + (t : ℂ) * I) *
          Complex.exp ((-((ξ + η : ℝ) : ℂ)) * ((σ : ℂ) + (t : ℂ) * I))) := by
    intro t; unfold probe1KernelC; ring
  simp_rw [hpt]
  rw [integral_add ((hint_all |ξ - η|).const_mul _) ((hint_all (ξ + η)).const_mul _),
    integral_const_mul, integral_const_mul, probe1Density_ofReal]
  unfold probe1KernelC
  linear_combination ((1 / 2 : ℝ) : ℂ) * hb1.symm + ((1 / 2 : ℝ) : ℂ) * hb2.symm

/-- **Exact 2D Laplace Transform of the 1-Probe Exponential Kernel**:
For `0 < s.re`, `0 < t.re`, and `0 ≤ w.re`,
`laplace2D (probe1KernelC (exp(- · * w))) s t = (s + t + w) / ((s + t)(s + w)(t + w))`. -/
theorem laplace2D_probe1_exp {s t w : ℂ}
    (hs : 0 < s.re) (ht : 0 < t.re) (hw : 0 ≤ w.re) :
    laplace2D (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * w))) s t =
      (s + t + w) / ((s + t) * (s + w) * (t + w)) := by
  let ew : ℝ → ℂ := fun l => Complex.exp (-(l : ℂ) * w)
  let c1 : ℝ → ℂ := fun _ => (1 : ℂ)
  have hew : IsPolyBounded1D ew := isPolyBounded1D_exp_neg hw
  have hc1 : IsPolyBounded1D c1 := isPolyBounded1D_const 1
  have hdecomp :
      laplace2D (probe1KernelC ew) s t =
        laplace2D (fun x y =>
          ((1 / 2 : ℝ) : ℂ) *
            (diagPush1 c1 ew x y + diagPush2Strict c1 ew x y + tensor2D ew ew x y)) s t := by
    unfold laplace2D
    refine integral_congr_ae (Eventually.of_forall fun x =>
      integral_congr_ae (Eventually.of_forall fun y => ?_))
    dsimp only
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rcases hxy with ⟨hx, hy⟩
      rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ⟨hx, hy⟩]
      congr 1
      unfold probe1KernelC diagPush1 diagPush2Strict tensor2D
      dsimp [ew, c1]
      have hexp_sum : Complex.exp (-((x + y : ℝ) : ℂ) * w) =
          Complex.exp (-(x : ℂ) * w) * Complex.exp (-(y : ℂ) * w) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_sum]
      by_cases hle : 0 ≤ x - y
      · have hnlt : ¬ (0 < y - x) := by linarith only [hle]
        have habs : |x - y| = x - y := abs_of_nonneg hle
        rw [ite_eq_left ⟨hy, hle⟩, ite_eq_right (fun h => hnlt h.2), habs]
        ring
      · have hgt : 0 < y - x := by linarith only [hle]
        have habs : |x - y| = y - x := by
          rw [abs_of_neg (by linarith only [hle])]; ring
        rw [ite_eq_right (fun h => hle h.2), ite_eq_left ⟨hx, hgt⟩, habs]
        ring
    · rw [ite_eq_right hxy, ite_eq_right hxy]
  rw [hdecomp, laplace2D_const_mul]
  have hb1 := isPolyBounded2D_diagPush1 hc1 hew
  have hb2 := isPolyBounded2D_diagPush2Strict hc1 hew
  have hb3 := isPolyBounded2D_tensor2D hew hew
  rw [laplace2D_add (isPolyBounded2D_add hb1 hb2) hb3 hs ht, laplace2D_add hb1 hb2 hs ht,
    laplace2D_diagPush1 hc1 hew hs ht, laplace2D_diagPush2Strict, laplace2D_tensor2D]
  have hst_re : 0 < (s + t).re := by simp [add_re]; linarith only [hs, ht]
  have hsw_re : 0 < (s + w).re := by simp [add_re]; linarith only [hs, hw]
  have htw_re : 0 < (t + w).re := by simp [add_re]; linarith only [ht, hw]
  have hst_ne : s + t ≠ 0 := fun h => by rw [h, zero_re] at hst_re; exact lt_irrefl 0 hst_re
  have hsw_ne : s + w ≠ 0 := fun h => by rw [h, zero_re] at hsw_re; exact lt_irrefl 0 hsw_re
  have htw_ne : t + w ≠ 0 := fun h => by rw [h, zero_re] at htw_re; exact lt_irrefl 0 htw_re
  rw [show laplace1D c1 (s + t) = 1 / (s + t) from laplace1D_const_one hst_re,
    show laplace1D ew s = 1 / (s + w) from laplace1D_exp hsw_re,
    show laplace1D ew t = 1 / (t + w) from laplace1D_exp htw_re]
  push_cast
  field_simp [hst_ne, hsw_ne, htw_ne]
  ring


/-! ### Remaining 2D Convolution Closure and Laplace Factorization Lemmas -/

/-- Coordinate swap `(swap2D F)(x, y) = F(y, x)`. -/
def swap2D (F : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  F y x

/-- Sum-argument lift `(sumArg2D u)(x, y) = u(x + y)`. -/
def sumArg2D (u : ℝ → ℂ) (x y : ℝ) : ℂ :=
  u (x + y)

lemma isPolyBounded1D_add {u v : ℝ → ℂ} (hu : IsPolyBounded1D u) (hv : IsPolyBounded1D v) :
    IsPolyBounded1D (fun x => u x + v x) := by
  rcases hu with ⟨hm1, C1, k1, hC1, h1⟩
  rcases hv with ⟨hm2, C2, k2, hC2, h2⟩
  refine ⟨hm1.add hm2, C1 + C2, max k1 k2, add_nonneg hC1 hC2, fun x hx => ?_⟩
  have hp1 : (1 + x) ^ k1 ≤ (1 + x) ^ max k1 k2 :=
    pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  have hp2 : (1 + x) ^ k2 ≤ (1 + x) ^ max k1 k2 :=
    pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  refine (norm_add_le _ _).trans ?_
  calc ‖u x‖ + ‖v x‖
      ≤ C1 * (1 + x) ^ k1 + C2 * (1 + x) ^ k2 := add_le_add (h1 x hx) (h2 x hx)
    _ ≤ C1 * (1 + x) ^ max k1 k2 + C2 * (1 + x) ^ max k1 k2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 hC1) (mul_le_mul_of_nonneg_left hp2 hC2)
    _ = (C1 + C2) * (1 + x) ^ max k1 k2 := by ring

lemma isPolyBounded2D_sub {F G : ℝ → ℝ → ℂ}
    (hF : IsPolyBounded2D F) (hG : IsPolyBounded2D G) :
    IsPolyBounded2D (fun x y => F x y - G x y) := by
  have heq : (fun x y => F x y - G x y) = fun x y => F x y + (-1 : ℂ) * G x y := by
    ext x y; ring
  rw [heq]
  exact isPolyBounded2D_add hF (isPolyBounded2D_const_mul (-1) hG)

lemma isPolyBounded2D_swap2D {F : ℝ → ℝ → ℂ} (hF : IsPolyBounded2D F) :
    IsPolyBounded2D (swap2D F) := by
  rcases hF with ⟨hm, C, k, hC, hb⟩
  have hmeas : Measurable (Function.uncurry (swap2D F)) := hm.comp measurable_swap
  refine ⟨hmeas, C, k, hC, fun x y hx hy => ?_⟩
  dsimp [swap2D]
  have hrw : 1 + x + y = 1 + y + x := by ring
  rw [hrw]
  exact hb y x hy hx

lemma isPolyBounded2D_sumArg2D {u : ℝ → ℂ} (hu : IsPolyBounded1D u) :
    IsPolyBounded2D (sumArg2D u) := by
  rcases hu with ⟨hm, C, k, hC, hb⟩
  have hmeas : Measurable (Function.uncurry (sumArg2D u)) :=
    hm.comp (measurable_fst.add measurable_snd)
  refine ⟨hmeas, C, k, hC, fun x y hx hy => ?_⟩
  dsimp [sumArg2D]
  have hrw : 1 + x + y = 1 + (x + y) := by ring
  rw [hrw]
  exact hb (x + y) (add_nonneg hx hy)

lemma laplace2D_swap2D {F : ℝ → ℝ → ℂ} (hF : IsPolyBounded2D F)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    laplace2D (swap2D F) s t = laplace2D F t s := by
  unfold laplace2D swap2D
  have hprod := integrable_prod_laplace2D_integrand hF ht hs
  have hswap := hprod.swap
  have h1 :
      (∫ x : ℝ, ∫ y : ℝ,
        if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * F y x else 0) =
      ∫ x : ℝ, ∫ y : ℝ,
        if 0 ≤ y ∧ 0 ≤ x then Complex.exp (-(y : ℂ) * t - (x : ℂ) * s) * F y x else 0 := by
    refine integral_congr_ae (Eventually.of_forall fun x =>
      integral_congr_ae (Eventually.of_forall fun y => ?_))
    dsimp only
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rcases hxy with ⟨hx, hy⟩
      rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ⟨hy, hx⟩]
      congr 1; congr 1; ring
    · have hyx : ¬ (0 ≤ y ∧ 0 ≤ x) := fun h => hxy ⟨h.2, h.1⟩
      rw [ite_eq_right hxy, ite_eq_right hyx]
  rw [h1]
  exact integral_integral_swap hswap

/-- Support-on-`[0, x]` integral norm bound: if `f : ℝ → ℂ` is measurable, vanishes outside `[0, x]`,
and satisfies `‖f a‖ ≤ M` on `[0, x]` (`0 ≤ x`, `0 ≤ M`), then `‖∫ a, f a‖ ≤ x * M`. -/
lemma norm_integral_le_of_support_Icc {f : ℝ → ℂ} (hf_meas : Measurable f)
    (x M : ℝ) (hx : 0 ≤ x) (hM : 0 ≤ M)
    (hsupp : ∀ a : ℝ, ¬ (0 ≤ a ∧ a ≤ x) → f a = 0)
    (hbound : ∀ a : ℝ, 0 ≤ a → a ≤ x → ‖f a‖ ≤ M) :
    ‖∫ a : ℝ, f a‖ ≤ x * M := by
  let dom : ℝ → ℝ := (Icc (0 : ℝ) x).indicator (fun _ => M)
  have hdom_on : IntegrableOn (fun _ : ℝ => M) (Icc (0 : ℝ) x) volume :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ => M) (Icc (0 : ℝ) x)).integrableOn_Icc
  have hdom_int : Integrable dom volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hdom_on
  have hpt : ∀ a : ℝ, ‖f a‖ ≤ dom a := by
    intro a
    dsimp [dom]
    by_cases ha : 0 ≤ a ∧ a ≤ x
    · rw [Set.indicator_of_mem (mem_Icc.mpr ha)]
      exact hbound a ha.1 ha.2
    · rw [Set.indicator_of_notMem (fun hm => ha (mem_Icc.mp hm)), hsupp a ha, norm_zero]
  have hf_int : Integrable f volume :=
    hdom_int.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall hpt)
  have hdom_val : (∫ a : ℝ, dom a) = x * M := by
    dsimp [dom]
    rw [integral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  calc ‖∫ a : ℝ, f a‖
      ≤ ∫ a : ℝ, ‖f a‖ := norm_integral_le_integral_norm f
    _ ≤ ∫ a : ℝ, dom a := integral_mono hf_int.norm hdom_int hpt
    _ = x * M := hdom_val
  where
    _unused := hM

lemma isPolyBounded1D_conv1D {u v : ℝ → ℂ}
    (hu : IsPolyBounded1D u) (hv : IsPolyBounded1D v) :
    IsPolyBounded1D (conv1D u v) := by
  rcases hu with ⟨hmu, Cu, ku, hCu, hbu⟩
  rcases hv with ⟨hmv, Cv, kv, hCv, hbv⟩
  let g : ℝ × ℝ → ℂ := fun p =>
    (if 0 ≤ p.2 then u p.2 else 0) * (if 0 ≤ p.1 - p.2 then v (p.1 - p.2) else 0)
  have hg_meas : Measurable g := by
    refine (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
      (hmu.comp measurable_snd) measurable_const).mul ?_
    exact Measurable.ite
      (measurableSet_Ici.preimage (measurable_fst.sub measurable_snd))
      (hmv.comp (measurable_fst.sub measurable_snd)) measurable_const
  have hmeas : Measurable (conv1D u v) :=
    hg_meas.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hmeas, Cu * Cv, ku + kv + 1, mul_nonneg hCu hCv, fun x hx => ?_⟩
  unfold conv1D
  have hfa_meas : Measurable (fun a : ℝ => g (x, a)) :=
    hg_meas.comp (measurable_const.prodMk measurable_id)
  have hle := norm_integral_le_of_support_Icc hfa_meas x (Cu * Cv * (1 + x) ^ (ku + kv)) hx
    (mul_nonneg (mul_nonneg hCu hCv) (pow_nonneg (by linarith [hx]) (ku + kv)))
    (fun a ha => by
      dsimp [g]
      by_cases ha0 : 0 ≤ a
      · have hxa : ¬ (0 ≤ x - a) := fun h => ha ⟨ha0, by linarith⟩
        rw [ite_eq_right hxa, mul_zero]
      · rw [ite_eq_right ha0, zero_mul])
    (fun a ha0 hax => by
      dsimp [g]
      have hxa : 0 ≤ x - a := by linarith
      rw [ite_eq_left ha0, ite_eq_left hxa, norm_mul, pow_add]
      have h1 : (1 + a) ^ ku ≤ (1 + x) ^ ku := pow_le_pow_left₀ (by linarith) (by linarith) ku
      have h2 : (1 + (x - a)) ^ kv ≤ (1 + x) ^ kv :=
        pow_le_pow_left₀ (by linarith) (by linarith) kv
      calc ‖u a‖ * ‖v (x - a)‖
          ≤ (Cu * (1 + a) ^ ku) * (Cv * (1 + (x - a)) ^ kv) :=
            mul_le_mul (hbu a ha0) (hbv (x - a) hxa) (norm_nonneg _)
              (mul_nonneg hCu (pow_nonneg (by linarith) ku))
        _ ≤ (Cu * (1 + x) ^ ku) * (Cv * (1 + x) ^ kv) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hCu)
              (mul_le_mul_of_nonneg_left h2 hCv)
              (mul_nonneg hCv (pow_nonneg (by linarith) kv))
              (mul_nonneg hCu (pow_nonneg (by linarith) ku))
        _ = Cu * Cv * ((1 + x) ^ ku * (1 + x) ^ kv) := by ring)
  calc ‖∫ a : ℝ, g (x, a)‖
      ≤ x * (Cu * Cv * (1 + x) ^ (ku + kv)) := hle
    _ ≤ (1 + x) * (Cu * Cv * (1 + x) ^ (ku + kv)) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (mul_nonneg hCu hCv) (pow_nonneg (by linarith) _))
    _ = Cu * Cv * (1 + x) ^ (ku + kv + 1) := by rw [pow_succ]; ring

lemma isPolyBounded2D_conv1Dx {u : ℝ → ℂ} {F : ℝ → ℝ → ℂ}
    (hu : IsPolyBounded1D u) (hF : IsPolyBounded2D F) :
    IsPolyBounded2D (conv1Dx u F) := by
  rcases hu with ⟨hmu, Cu, ku, hCu, hbu⟩
  rcases hF with ⟨hmF, CF, kF, hCF, hbF⟩
  let g : (ℝ × ℝ) × ℝ → ℂ := fun q =>
    (if 0 ≤ q.2 then u q.2 else 0) *
      (if 0 ≤ q.1.1 - q.2 ∧ 0 ≤ q.1.2 then F (q.1.1 - q.2) q.1.2 else 0)
  have hg_meas : Measurable g := by
    refine (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
      (hmu.comp measurable_snd) measurable_const).mul ?_
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.1 - q.2 ∧ 0 ≤ q.1.2} :=
      (measurableSet_Ici.preimage ((measurable_fst.comp measurable_fst).sub measurable_snd)).inter
        (measurableSet_Ici.preimage (measurable_snd.comp measurable_fst))
    exact Measurable.ite hset
      (hmF.comp (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)))
      measurable_const
  have hmeas : Measurable (Function.uncurry (conv1Dx u F)) :=
    hg_meas.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hmeas, Cu * CF, ku + kF + 1, mul_nonneg hCu hCF, fun x y hx hy => ?_⟩
  unfold conv1Dx
  have hfa_meas : Measurable (fun a : ℝ => g ((x, y), a)) :=
    hg_meas.comp (measurable_const.prodMk measurable_id)
  have hle := norm_integral_le_of_support_Icc hfa_meas x (Cu * CF * (1 + x + y) ^ (ku + kF)) hx
    (mul_nonneg (mul_nonneg hCu hCF) (pow_nonneg (by linarith [hx, hy]) (ku + kF)))
    (fun a ha => by
      dsimp [g]
      by_cases ha0 : 0 ≤ a
      · have hxa : ¬ (0 ≤ x - a ∧ 0 ≤ y) := fun h => ha ⟨ha0, by linarith [h.1]⟩
        rw [ite_eq_right hxa, mul_zero]
      · rw [ite_eq_right ha0, zero_mul])
    (fun a ha0 hax => by
      dsimp [g]
      have hxa : 0 ≤ x - a := by linarith
      rw [ite_eq_left ha0, ite_eq_left ⟨hxa, hy⟩, norm_mul, pow_add]
      have h1 : (1 + a) ^ ku ≤ (1 + x + y) ^ ku := pow_le_pow_left₀ (by linarith) (by linarith) ku
      have h2 : (1 + (x - a) + y) ^ kF ≤ (1 + x + y) ^ kF :=
        pow_le_pow_left₀ (by linarith) (by linarith) kF
      calc ‖u a‖ * ‖F (x - a) y‖
          ≤ (Cu * (1 + a) ^ ku) * (CF * (1 + (x - a) + y) ^ kF) :=
            mul_le_mul (hbu a ha0) (hbF (x - a) y hxa hy) (norm_nonneg _)
              (mul_nonneg hCu (pow_nonneg (by linarith) ku))
        _ ≤ (Cu * (1 + x + y) ^ ku) * (CF * (1 + x + y) ^ kF) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hCu)
              (mul_le_mul_of_nonneg_left h2 hCF)
              (mul_nonneg hCF (pow_nonneg (by linarith) kF))
              (mul_nonneg hCu (pow_nonneg (by linarith) ku))
        _ = Cu * CF * ((1 + x + y) ^ ku * (1 + x + y) ^ kF) := by ring)
  calc ‖∫ a : ℝ, g ((x, y), a)‖
      ≤ x * (Cu * CF * (1 + x + y) ^ (ku + kF)) := hle
    _ ≤ (1 + x + y) * (Cu * CF * (1 + x + y) ^ (ku + kF)) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (mul_nonneg hCu hCF) (pow_nonneg (by linarith) _))
    _ = Cu * CF * (1 + x + y) ^ (ku + kF + 1) := by rw [pow_succ]; ring

lemma conv1Dy_eq_swap2D_conv1Dx (v : ℝ → ℂ) (F : ℝ → ℝ → ℂ) :
    conv1Dy v F = swap2D (conv1Dx v (swap2D F)) := by
  ext x y
  unfold conv1Dy swap2D conv1Dx
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  dsimp only
  by_cases h : 0 ≤ x ∧ 0 ≤ y - b
  · have h' : 0 ≤ y - b ∧ 0 ≤ x := ⟨h.2, h.1⟩
    rw [ite_eq_left (c := 0 ≤ x ∧ 0 ≤ y - b) h,
      ite_eq_left (c := 0 ≤ y - b ∧ 0 ≤ x) h']
  · have h' : ¬ (0 ≤ y - b ∧ 0 ≤ x) := fun hh => h ⟨hh.2, hh.1⟩
    rw [ite_eq_right (c := 0 ≤ x ∧ 0 ≤ y - b) h,
      ite_eq_right (c := 0 ≤ y - b ∧ 0 ≤ x) h']

lemma isPolyBounded2D_conv1Dy {v : ℝ → ℂ} {F : ℝ → ℝ → ℂ}
    (hv : IsPolyBounded1D v) (hF : IsPolyBounded2D F) :
    IsPolyBounded2D (conv1Dy v F) := by
  rw [conv1Dy_eq_swap2D_conv1Dx]
  exact isPolyBounded2D_swap2D (isPolyBounded2D_conv1Dx hv (isPolyBounded2D_swap2D hF))

lemma isPolyBounded2D_convDiag {d : ℝ → ℂ} {F : ℝ → ℝ → ℂ}
    (hd : IsPolyBounded1D d) (hF : IsPolyBounded2D F) :
    IsPolyBounded2D (convDiag d F) := by
  rcases hd with ⟨hmd, Cd, kd, hCd, hbd⟩
  rcases hF with ⟨hmF, CF, kF, hCF, hbF⟩
  let g : (ℝ × ℝ) × ℝ → ℂ := fun q =>
    (if 0 ≤ q.2 then d q.2 else 0) *
      (if 0 ≤ q.1.1 - q.2 ∧ 0 ≤ q.1.2 - q.2 then F (q.1.1 - q.2) (q.1.2 - q.2) else 0)
  have hg_meas : Measurable g := by
    refine (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
      (hmd.comp measurable_snd) measurable_const).mul ?_
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.1 - q.2 ∧ 0 ≤ q.1.2 - q.2} :=
      (measurableSet_Ici.preimage ((measurable_fst.comp measurable_fst).sub measurable_snd)).inter
        (measurableSet_Ici.preimage ((measurable_snd.comp measurable_fst).sub measurable_snd))
    exact Measurable.ite hset
      (hmF.comp (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)))
      measurable_const
  have hmeas : Measurable (Function.uncurry (convDiag d F)) :=
    hg_meas.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hmeas, Cd * CF, kd + kF + 1, mul_nonneg hCd hCF, fun x y hx hy => ?_⟩
  unfold convDiag
  have hfz_meas : Measurable (fun z : ℝ => g ((x, y), z)) :=
    hg_meas.comp (measurable_const.prodMk measurable_id)
  have hle := norm_integral_le_of_support_Icc hfz_meas x (Cd * CF * (1 + x + y) ^ (kd + kF)) hx
    (mul_nonneg (mul_nonneg hCd hCF) (pow_nonneg (by linarith [hx, hy]) (kd + kF)))
    (fun z hz => by
      dsimp [g]
      by_cases hz0 : 0 ≤ z
      · have hxz : ¬ (0 ≤ x - z ∧ 0 ≤ y - z) := fun h => hz ⟨hz0, by linarith [h.1]⟩
        rw [ite_eq_right hxz, mul_zero]
      · rw [ite_eq_right hz0, zero_mul])
    (fun z hz0 hzx => by
      dsimp [g]
      by_cases hyz : 0 ≤ y - z
      · have hxz : 0 ≤ x - z := by linarith
        rw [ite_eq_left hz0, ite_eq_left ⟨hxz, hyz⟩, norm_mul, pow_add]
        have h1 : (1 + z) ^ kd ≤ (1 + x + y) ^ kd :=
          pow_le_pow_left₀ (by linarith) (by linarith) kd
        have h2 : (1 + (x - z) + (y - z)) ^ kF ≤ (1 + x + y) ^ kF :=
          pow_le_pow_left₀ (by linarith) (by linarith) kF
        calc ‖d z‖ * ‖F (x - z) (y - z)‖
            ≤ (Cd * (1 + z) ^ kd) * (CF * (1 + (x - z) + (y - z)) ^ kF) :=
              mul_le_mul (hbd z hz0) (hbF (x - z) (y - z) hxz hyz) (norm_nonneg _)
                (mul_nonneg hCd (pow_nonneg (by linarith) kd))
          _ ≤ (Cd * (1 + x + y) ^ kd) * (CF * (1 + x + y) ^ kF) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hCd)
                (mul_le_mul_of_nonneg_left h2 hCF)
                (mul_nonneg hCF (pow_nonneg (by linarith) kF))
                (mul_nonneg hCd (pow_nonneg (by linarith) kd))
          _ = Cd * CF * ((1 + x + y) ^ kd * (1 + x + y) ^ kF) := by ring
      · have hxyz : ¬ (0 ≤ x - z ∧ 0 ≤ y - z) := fun h => hyz h.2
        rw [ite_eq_right hxyz, mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hCd hCF) (pow_nonneg (by linarith) _))
  calc ‖∫ z : ℝ, g ((x, y), z)‖
      ≤ x * (Cd * CF * (1 + x + y) ^ (kd + kF)) := hle
    _ ≤ (1 + x + y) * (Cd * CF * (1 + x + y) ^ (kd + kF)) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (mul_nonneg hCd hCF) (pow_nonneg (by linarith) _))
    _ = Cd * CF * (1 + x + y) ^ (kd + kF + 1) := by rw [pow_succ]; ring

lemma isPolyBounded2D_conv2D {F G : ℝ → ℝ → ℂ}
    (hF : IsPolyBounded2D F) (hG : IsPolyBounded2D G) :
    IsPolyBounded2D (conv2D F G) := by
  rcases hF with ⟨hmF, CF, kF, hCF, hbF⟩
  rcases hG with ⟨hmG, CG, kG, hCG, hbG⟩
  let h : ((ℝ × ℝ) × ℝ) × ℝ → ℂ := fun q =>
    (if 0 ≤ q.1.2 ∧ 0 ≤ q.2 then F q.1.2 q.2 else 0) *
      (if 0 ≤ q.1.1.1 - q.1.2 ∧ 0 ≤ q.1.1.2 - q.2 then
        G (q.1.1.1 - q.1.2) (q.1.1.2 - q.2) else 0)
  have hh_meas : Measurable h := by
    have hset1 : MeasurableSet {q : ((ℝ × ℝ) × ℝ) × ℝ | 0 ≤ q.1.2 ∧ 0 ≤ q.2} :=
      (measurableSet_Ici.preimage (measurable_snd.comp measurable_fst)).inter
        (measurableSet_Ici.preimage measurable_snd)
    have hset2 : MeasurableSet
        {q : ((ℝ × ℝ) × ℝ) × ℝ | 0 ≤ q.1.1.1 - q.1.2 ∧ 0 ≤ q.1.1.2 - q.2} :=
      (measurableSet_Ici.preimage
        (((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
          (measurable_snd.comp measurable_fst)))).inter
        (measurableSet_Ici.preimage
          (((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub measurable_snd)))
    refine (Measurable.ite hset1
      (hmF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      measurable_const).mul ?_
    exact Measurable.ite hset2
      (hmG.comp ((((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
        (measurable_snd.comp measurable_fst))).prodMk
        (((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub measurable_snd))))
      measurable_const
  have hh1_meas : Measurable (fun p : (ℝ × ℝ) × ℝ => ∫ b : ℝ, h (p, b)) :=
    hh_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hmeas : Measurable (Function.uncurry (conv2D F G)) :=
    hh1_meas.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hmeas, CF * CG, kF + kG + 2, mul_nonneg hCF hCG, fun x y hx hy => ?_⟩
  unfold conv2D
  let M₀ : ℝ := CF * CG * (1 + x + y) ^ (kF + kG)
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg hCF hCG) (pow_nonneg (by linarith) _)
  have hfa_meas : Measurable (fun a : ℝ => ∫ b : ℝ, h (((x, y), a), b)) :=
    hh1_meas.comp (measurable_const.prodMk measurable_id)
  have hle_a := norm_integral_le_of_support_Icc hfa_meas x (y * M₀) hx (mul_nonneg hy hM₀_nn)
    (fun a ha => by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
      dsimp [h]
      by_cases ha0 : 0 ≤ a
      · have hxa : ¬ (0 ≤ x - a ∧ 0 ≤ y - b) := fun hh => ha ⟨ha0, by linarith [hh.1]⟩
        rw [ite_eq_right hxa, mul_zero]
      · have hab : ¬ (0 ≤ a ∧ 0 ≤ b) := fun hh => ha0 hh.1
        rw [ite_eq_right hab, zero_mul])
    (fun a ha0 hax => by
      have hfb_meas : Measurable (fun b : ℝ => h (((x, y), a), b)) :=
        hh_meas.comp (measurable_const.prodMk measurable_id)
      exact norm_integral_le_of_support_Icc hfb_meas y M₀ hy hM₀_nn
        (fun b hb => by
          dsimp [h]
          by_cases hb0 : 0 ≤ b
          · have hyb : ¬ (0 ≤ x - a ∧ 0 ≤ y - b) := fun hh => hb ⟨hb0, by linarith [hh.2]⟩
            rw [ite_eq_right hyb, mul_zero]
          · have hab : ¬ (0 ≤ a ∧ 0 ≤ b) := fun hh => hb0 hh.2
            rw [ite_eq_right hab, zero_mul])
        (fun b hb0 hby => by
          dsimp [h, M₀]
          have hxa : 0 ≤ x - a := by linarith
          have hyb : 0 ≤ y - b := by linarith
          rw [ite_eq_left ⟨ha0, hb0⟩, ite_eq_left ⟨hxa, hyb⟩, norm_mul, pow_add]
          have h1 : (1 + a + b) ^ kF ≤ (1 + x + y) ^ kF :=
            pow_le_pow_left₀ (by linarith) (by linarith) kF
          have h2 : (1 + (x - a) + (y - b)) ^ kG ≤ (1 + x + y) ^ kG :=
            pow_le_pow_left₀ (by linarith) (by linarith) kG
          calc ‖F a b‖ * ‖G (x - a) (y - b)‖
              ≤ (CF * (1 + a + b) ^ kF) * (CG * (1 + (x - a) + (y - b)) ^ kG) :=
                mul_le_mul (hbF a b ha0 hb0) (hbG (x - a) (y - b) hxa hyb) (norm_nonneg _)
                  (mul_nonneg hCF (pow_nonneg (by linarith) kF))
            _ ≤ (CF * (1 + x + y) ^ kF) * (CG * (1 + x + y) ^ kG) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 hCF)
                  (mul_le_mul_of_nonneg_left h2 hCG)
                  (mul_nonneg hCG (pow_nonneg (by linarith) kG))
                  (mul_nonneg hCF (pow_nonneg (by linarith) kF))
            _ = CF * CG * ((1 + x + y) ^ kF * (1 + x + y) ^ kG) := by ring))
  have hxy_le : x * (y * M₀) ≤ (1 + x + y) * ((1 + x + y) * M₀) := by
    have h1 : y * M₀ ≤ (1 + x + y) * M₀ := mul_le_mul_of_nonneg_right (by linarith) hM₀_nn
    exact mul_le_mul (by linarith) h1 (mul_nonneg hy hM₀_nn) (by linarith)
  calc ‖∫ a : ℝ, ∫ b : ℝ, h (((x, y), a), b)‖
      ≤ x * (y * M₀) := hle_a
    _ ≤ (1 + x + y) * ((1 + x + y) * M₀) := hxy_le
    _ = CF * CG * (1 + x + y) ^ (kF + kG + 2) := by
        dsimp [M₀]; rw [pow_add]; ring

/-- Slice integrability for `laplace2D` integrands: for `hF : IsPolyBounded2D F`, `0 < s.re`,
`0 < t.re`, and **every** `y : ℝ`, the `x`-slice of the 2D Laplace integrand is measurable and
integrable on `ℝ`. -/
lemma integrable_laplace2D_slice_x {F : ℝ → ℝ → ℂ} (hF : IsPolyBounded2D F)
    {s t : ℂ} (hs : 0 < s.re) (y : ℝ) :
    Measurable (fun x : ℝ =>
      if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * F x y else 0) ∧
    Integrable (fun x : ℝ =>
      if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * F x y else 0) volume := by
  rcases hF with ⟨hmF, CF, kF, hCF, hbF⟩
  have hexp_m : Measurable (fun x : ℝ => Complex.exp (-(x : ℂ) * s - (y : ℂ) * t)) := by fun_prop
  have hslice_m : Measurable (fun x : ℝ => F x y) :=
    hmF.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun x : ℝ =>
      if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * F x y else 0) :=
    Measurable.ite (measurableSet_Ici.inter (MeasurableSet.const (0 ≤ y)))
      (hexp_m.mul hslice_m) measurable_const
  refine ⟨hm, ?_⟩
  by_cases hy : 0 ≤ y
  · let u_y : ℝ → ℂ := fun x => Complex.exp (-(y : ℂ) * t) * F x y
    have hu_y : IsPolyBounded1D u_y := by
      refine ⟨measurable_const.mul hslice_m,
        ‖Complex.exp (-(y : ℂ) * t)‖ * (CF * (1 + y) ^ kF), kF, by positivity, fun x hx => ?_⟩
      dsimp [u_y]
      rw [norm_mul]
      have hxy : (1 + x + y) ^ kF ≤ (1 + y) ^ kF * (1 + x) ^ kF := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by linarith) ?_ kF
        nlinarith only [hx, hy]
      calc ‖Complex.exp (-(y : ℂ) * t)‖ * ‖F x y‖
          ≤ ‖Complex.exp (-(y : ℂ) * t)‖ * (CF * ((1 + y) ^ kF * (1 + x) ^ kF)) :=
            mul_le_mul_of_nonneg_left
              ((hbF x y hx hy).trans (mul_le_mul_of_nonneg_left hxy hCF)) (norm_nonneg _)
        _ = ‖Complex.exp (-(y : ℂ) * t)‖ * (CF * (1 + y) ^ kF) * (1 + x) ^ kF := by ring
    have heq : (fun x : ℝ =>
        if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * F x y else 0) =
        fun x : ℝ => if 0 ≤ x then Complex.exp (-(x : ℂ) * s) * u_y x else 0 := by
      ext x
      dsimp [u_y]
      by_cases hx : 0 ≤ x
      · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left hx]
        have hexp : Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) =
            Complex.exp (-(x : ℂ) * s) * Complex.exp (-(y : ℂ) * t) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp]; ring
      · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx]
    rw [heq]
    exact integrable_laplace1D_integrand hu_y hs
  · have heq : (fun x : ℝ =>
        if 0 ≤ x ∧ 0 ≤ y then Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * F x y else 0) =
        fun _ => 0 := by
      ext x; exact ite_eq_right (fun h => hy h.2)
    rw [heq]
    exact integrable_zero _ _ _

lemma laplace2D_conv1Dx {u : ℝ → ℂ} {F : ℝ → ℝ → ℂ}
    (hu : IsPolyBounded1D u) (hF : IsPolyBounded2D F)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    laplace2D (conv1Dx u F) s t = laplace1D u s * laplace2D F s t := by
  have hCF := isPolyBounded2D_conv1Dx hu hF
  have hCF_prod := integrable_prod_laplace2D_integrand hCF hs ht
  have hF_prod := integrable_prod_laplace2D_integrand hF hs ht
  let gu : ℝ → ℂ := fun a => if 0 ≤ a then Complex.exp (-(a : ℂ) * s) * u a else 0
  let GF : ℝ → ℝ → ℂ := fun y q =>
    if 0 ≤ q ∧ 0 ≤ y then Complex.exp (-(q : ℂ) * s - (y : ℂ) * t) * F q y else 0
  have hexp_s : Measurable (fun a : ℝ => Complex.exp (-(a : ℂ) * s)) := by fun_prop
  have hgu_m : Measurable gu := Measurable.ite measurableSet_Ici (hexp_s.mul hu.1) measurable_const
  have hgu_int := integrable_laplace1D_integrand hu hs
  unfold laplace2D
  have hCF_unc : Integrable (Function.uncurry fun x y : ℝ =>
      if 0 ≤ x ∧ 0 ≤ y then
        Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * conv1Dx u F x y else 0)
      (volume.prod volume) := hCF_prod
  have hF_unc : Integrable (Function.uncurry fun x y : ℝ =>
      if 0 ≤ x ∧ 0 ≤ y then
        Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * F x y else 0)
      (volume.prod volume) := hF_prod
  rw [integral_integral_swap hCF_unc, integral_integral_swap hF_unc]
  have hpt : ∀ y x : ℝ,
      (if 0 ≤ x ∧ 0 ≤ y then
        Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * conv1Dx u F x y else 0) =
      ∫ a : ℝ, gu a * GF y (x - a) := by
    intro y x
    unfold conv1Dx
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rcases hxy with ⟨hx, hy⟩
      rw [ite_eq_left ⟨hx, hy⟩, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp [gu, GF]
      by_cases ha : 0 ≤ a <;> by_cases hxa : 0 ≤ x - a
      · rw [ite_eq_left ha, ite_eq_left ⟨hxa, hy⟩, ite_eq_left ha, ite_eq_left ⟨hxa, hy⟩]
        have hexp : Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) =
            Complex.exp (-(a : ℂ) * s) * Complex.exp (-((x - a : ℝ) : ℂ) * s - (y : ℂ) * t) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      · have hna : ¬ (0 ≤ x - a ∧ 0 ≤ y) := fun h => hxa h.1
        simp only [hna, ↓reduceIte, mul_zero]
      · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, mul_zero, zero_mul]
      · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, mul_zero, zero_mul]
    · rw [ite_eq_right hxy]
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun a => ?_)
      dsimp [gu, GF]
      by_cases ha : 0 ≤ a
      · have hn : ¬ (0 ≤ x - a ∧ 0 ≤ y) := fun h => hxy ⟨by linarith [ha, h.1], h.2⟩
        rw [ite_eq_right hn, mul_zero]
      · rw [ite_eq_right ha, zero_mul]
  simp_rw [hpt]
  have hinner : ∀ y : ℝ,
      (∫ x : ℝ, ∫ a : ℝ, gu a * GF y (x - a)) = laplace1D u s * ∫ q : ℝ, GF y q := by
    intro y
    rcases integrable_laplace2D_slice_x hF hs y with ⟨hGF_m, hGF_int⟩
    exact (integral_conv_eq_mul hgu_m hGF_m hgu_int hGF_int).2
  simp_rw [hinner, integral_const_mul]
  rfl

lemma laplace2D_conv1Dy {v : ℝ → ℂ} {F : ℝ → ℝ → ℂ}
    (hv : IsPolyBounded1D v) (hF : IsPolyBounded2D F)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    laplace2D (conv1Dy v F) s t = laplace1D v t * laplace2D F s t := by
  rw [conv1Dy_eq_swap2D_conv1Dx,
    laplace2D_swap2D (isPolyBounded2D_conv1Dx hv (isPolyBounded2D_swap2D hF)) hs ht,
    laplace2D_conv1Dx hv (isPolyBounded2D_swap2D hF) ht hs,
    laplace2D_swap2D hF ht hs]

/-- Shifted product integrability and invariance for `laplace2D` integrands on `ℝ × ℝ`. -/
lemma integrable_prod_laplace2D_sub_right {F : ℝ → ℝ → ℂ} (hF : IsPolyBounded2D F)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) (a b : ℝ) :
    let PF : ℝ × ℝ → ℂ := fun p =>
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) * F p.1 p.2 else 0
    Integrable (fun p : ℝ × ℝ => PF (p.1 - a, p.2 - b)) (volume.prod volume) ∧
    (∫ p : ℝ × ℝ, PF (p.1 - a, p.2 - b) ∂(volume.prod volume)) =
      ∫ p : ℝ × ℝ, PF p ∂(volume.prod volume) ∧
    (∫ p : ℝ × ℝ, ‖PF (p.1 - a, p.2 - b)‖ ∂(volume.prod volume)) =
      ∫ p : ℝ × ℝ, ‖PF p‖ ∂(volume.prod volume) := by
  intro PF
  have hPF_int := integrable_prod_laplace2D_integrand hF hs ht
  have hexp_m : Measurable (fun p : ℝ × ℝ =>
      Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t)) := by fun_prop
  have hPF_m : Measurable PF :=
    Measurable.ite (measurableSet_Ici.prod measurableSet_Ici)
      (hexp_m.mul hF.1) measurable_const
  have hshift_m : Measurable (fun p : ℝ × ℝ => PF (p.1 - a, p.2 - b)) :=
    hPF_m.comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))
  have hPF_swap_int : Integrable (fun q : ℝ × ℝ => PF (q.2, q.1)) (volume.prod volume) :=
    hPF_int.swap
  rcases (integrable_prod_iff (hPF_m.comp measurable_swap).aestronglyMeasurable).mp hPF_swap_int with
    ⟨_, hnorm_y⟩
  have hswap_shift : Integrable (fun q : ℝ × ℝ => PF (q.2 - a, q.1 - b)) (volume.prod volume) := by
    have hqm : Measurable (fun q : ℝ × ℝ => PF (q.2 - a, q.1 - b)) :=
      hshift_m.comp measurable_swap
    rw [integrable_prod_iff hqm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y =>
      ((integrable_laplace2D_slice_x hF hs (y - b)).2).comp_sub_right a, ?_⟩
    have hnorm_eq : (fun y : ℝ => ∫ x : ℝ, ‖PF (x - a, y - b)‖) =
        fun y : ℝ => ∫ x : ℝ, ‖PF (x, y - b)‖ := by
      ext y; exact integral_sub_right_eq_self (fun x => ‖PF (x, y - b)‖) a
    dsimp only
    rw [hnorm_eq]
    exact hnorm_y.comp_sub_right b
  have hint : Integrable (fun p : ℝ × ℝ => PF (p.1 - a, p.2 - b)) (volume.prod volume) :=
    hswap_shift.swap
  refine ⟨hint, ?_, ?_⟩
  · rw [integral_prod _ hint, integral_prod _ hPF_int]
    have hy : ∀ x : ℝ, (∫ y : ℝ, PF (x - a, y - b)) = ∫ y : ℝ, PF (x - a, y) :=
      fun x => integral_sub_right_eq_self (fun y => PF (x - a, y)) b
    simp_rw [hy]
    exact integral_sub_right_eq_self (fun x => ∫ y : ℝ, PF (x, y)) a
  · rw [integral_prod _ hint.norm, integral_prod _ hPF_int.norm]
    have hy : ∀ x : ℝ, (∫ y : ℝ, ‖PF (x - a, y - b)‖) = ∫ y : ℝ, ‖PF (x - a, y)‖ :=
      fun x => integral_sub_right_eq_self (fun y => ‖PF (x - a, y)‖) b
    simp_rw [hy]
    exact integral_sub_right_eq_self (fun x => ∫ y : ℝ, ‖PF (x, y)‖) a

lemma laplace2D_convDiag {d : ℝ → ℂ} {F : ℝ → ℝ → ℂ}
    (hd : IsPolyBounded1D d) (hF : IsPolyBounded2D F)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    laplace2D (convDiag d F) s t = laplace1D d (s + t) * laplace2D F s t := by
  have hst : 0 < (s + t).re := by simp [add_re]; linarith only [hs, ht]
  have hCF := isPolyBounded2D_convDiag hd hF
  have hCF_prod := integrable_prod_laplace2D_integrand hCF hs ht
  have hF_prod := integrable_prod_laplace2D_integrand hF hs ht
  let gd : ℝ → ℂ := fun z => if 0 ≤ z then Complex.exp (-(z : ℂ) * (s + t)) * d z else 0
  let PF : ℝ × ℝ → ℂ := fun p =>
    if 0 ≤ p.1 ∧ 0 ≤ p.2 then Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) * F p.1 p.2 else 0
  have hexp_st : Measurable (fun z : ℝ => Complex.exp (-(z : ℂ) * (s + t))) := by fun_prop
  have hexp_2 : Measurable (fun p : ℝ × ℝ =>
      Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t)) := by fun_prop
  have hgd_m : Measurable gd := Measurable.ite measurableSet_Ici (hexp_st.mul hd.1) measurable_const
  have hPF_m : Measurable PF :=
    Measurable.ite (measurableSet_Ici.prod measurableSet_Ici)
      (hexp_2.mul hF.1) measurable_const
  have hgd_int := integrable_laplace1D_integrand hd hst
  have hpt : ∀ x y : ℝ,
      (if 0 ≤ x ∧ 0 ≤ y then
        Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * convDiag d F x y else 0) =
      ∫ z : ℝ, gd z * PF (x - z, y - z) := by
    intro x y
    unfold convDiag
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rcases hxy with ⟨hx, hy⟩
      rw [ite_eq_left ⟨hx, hy⟩, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp [gd, PF]
      by_cases hz : 0 ≤ z <;> by_cases hxyz : 0 ≤ x - z ∧ 0 ≤ y - z
      · rw [ite_eq_left hz, ite_eq_left hxyz, ite_eq_left hz, ite_eq_left hxyz]
        have hexp : Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) =
            Complex.exp (-(z : ℂ) * (s + t)) *
              Complex.exp (-((x - z : ℝ) : ℂ) * s - ((y - z : ℝ) : ℂ) * t) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      · rw [ite_eq_right hxyz, ite_eq_right hxyz, mul_zero, mul_zero, mul_zero]
      · rw [ite_eq_right hz, ite_eq_right hz, zero_mul, mul_zero, zero_mul]
      · rw [ite_eq_right hz, ite_eq_right hz, zero_mul, mul_zero, zero_mul]
    · rw [ite_eq_right hxy]
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      dsimp [gd, PF]
      by_cases hz : 0 ≤ z
      · have hn : ¬ (0 ≤ x - z ∧ 0 ≤ y - z) :=
          fun h => hxy ⟨by linarith [hz, h.1], by linarith [hz, h.2]⟩
        rw [ite_eq_right hn, mul_zero]
      · rw [ite_eq_right hz, zero_mul]
  have hjoint_swap :
      Integrable (fun q : ℝ × (ℝ × ℝ) => gd q.1 * PF (q.2.1 - q.1, q.2.2 - q.1))
        (volume.prod (volume.prod volume)) := by
    have hjm : Measurable (fun q : ℝ × (ℝ × ℝ) => gd q.1 * PF (q.2.1 - q.1, q.2.2 - q.1)) :=
      (hgd_m.comp measurable_fst).mul
        (hPF_m.comp (((measurable_fst.comp measurable_snd).sub measurable_fst).prodMk
          ((measurable_snd.comp measurable_snd).sub measurable_fst)))
    rw [integrable_prod_iff hjm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z =>
      (integrable_prod_laplace2D_sub_right hF hs ht z z).1.const_mul (gd z), ?_⟩
    have hnorm_eq : (fun z : ℝ => ∫ p : ℝ × ℝ, ‖gd z * PF (p.1 - z, p.2 - z)‖ ∂(volume.prod volume)) =
        fun z : ℝ => ‖gd z‖ * ∫ p : ℝ × ℝ, ‖PF p‖ ∂(volume.prod volume) := by
      ext z
      simp_rw [norm_mul, integral_const_mul]
      have heq_z := (integrable_prod_laplace2D_sub_right hF hs ht z z).2.2
      exact congrArg (‖gd z‖ * ·) heq_z
    dsimp only
    rw [hnorm_eq]
    exact hgd_int.norm.mul_const _
  unfold laplace2D
  have h1 := (integral_prod _ hCF_prod).symm
  refine h1.trans ?_
  have hpt_p : (fun p : ℝ × ℝ =>
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then
        Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) * convDiag d F p.1 p.2 else 0) =
      fun p : ℝ × ℝ => ∫ z : ℝ, gd z * PF (p.1 - z, p.2 - z) := by
    ext ⟨x, y⟩; exact hpt x y
  rw [hpt_p]
  have hunc_diag : Integrable
      (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) => gd z * PF (p.1 - z, p.2 - z))
      ((volume.prod volume).prod volume) := hjoint_swap.swap
  refine (integral_integral_swap (μ := volume.prod volume) (ν := volume) hunc_diag).trans ?_
  have hinner : (fun z : ℝ => ∫ p : ℝ × ℝ, gd z * PF (p.1 - z, p.2 - z) ∂(volume.prod volume)) =
      fun z : ℝ => gd z * ∫ p : ℝ × ℝ, PF p ∂(volume.prod volume) := by
    ext z
    rw [integral_const_mul]
    exact congrArg (gd z * ·) (integrable_prod_laplace2D_sub_right hF hs ht z z).2.1
  rw [hinner, integral_mul_const]
  exact congrArg₂ (· * ·) rfl (integral_prod PF hF_prod)

lemma laplace2D_conv2D {F G : ℝ → ℝ → ℂ}
    (hF : IsPolyBounded2D F) (hG : IsPolyBounded2D G)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    laplace2D (conv2D F G) s t = laplace2D F s t * laplace2D G s t := by
  have hCFG := isPolyBounded2D_conv2D hF hG
  have hCFG_prod := integrable_prod_laplace2D_integrand hCFG hs ht
  have hF_prod := integrable_prod_laplace2D_integrand hF hs ht
  have hG_prod := integrable_prod_laplace2D_integrand hG hs ht
  let PF : ℝ × ℝ → ℂ := fun p =>
    if 0 ≤ p.1 ∧ 0 ≤ p.2 then Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) * F p.1 p.2 else 0
  let PG : ℝ × ℝ → ℂ := fun p =>
    if 0 ≤ p.1 ∧ 0 ≤ p.2 then Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) * G p.1 p.2 else 0
  have hexp_2 : Measurable (fun p : ℝ × ℝ =>
      Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t)) := by fun_prop
  have hPF_m : Measurable PF :=
    Measurable.ite (measurableSet_Ici.prod measurableSet_Ici) (hexp_2.mul hF.1) measurable_const
  have hPG_m : Measurable PG :=
    Measurable.ite (measurableSet_Ici.prod measurableSet_Ici) (hexp_2.mul hG.1) measurable_const
  have hjoint_swap :
      Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => PF q.1 * PG (q.2.1 - q.1.1, q.2.2 - q.1.2))
        ((volume.prod volume).prod (volume.prod volume)) := by
    have hjm : Measurable
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) => PF q.1 * PG (q.2.1 - q.1.1, q.2.2 - q.1.2)) :=
      (hPF_m.comp measurable_fst).mul
        (hPG_m.comp ((((measurable_fst.comp measurable_snd).sub
          (measurable_fst.comp measurable_fst))).prodMk
          (((measurable_snd.comp measurable_snd).sub
            (measurable_snd.comp measurable_fst)))))
    rw [integrable_prod_iff hjm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun u =>
      (integrable_prod_laplace2D_sub_right hG hs ht u.1 u.2).1.const_mul (PF u), ?_⟩
    have hnorm_eq :
        (fun u : ℝ × ℝ =>
          ∫ p : ℝ × ℝ, ‖PF u * PG (p.1 - u.1, p.2 - u.2)‖ ∂(volume.prod volume)) =
        fun u : ℝ × ℝ => ‖PF u‖ * ∫ p : ℝ × ℝ, ‖PG p‖ ∂(volume.prod volume) := by
      ext u
      simp_rw [norm_mul, integral_const_mul]
      exact congrArg (‖PF u‖ * ·) (integrable_prod_laplace2D_sub_right hG hs ht u.1 u.2).2.2
    dsimp only
    rw [hnorm_eq]
    exact hF_prod.norm.mul_const _
  have hpt : ∀ x y : ℝ,
      (if 0 ≤ x ∧ 0 ≤ y then
        Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * conv2D F G x y else 0) =
      ∫ u : ℝ × ℝ, PF u * PG (x - u.1, y - u.2) ∂(volume.prod volume) := by
    intro x y
    have hu_int : Integrable
        (fun u : ℝ × ℝ => PF u * PG (x - u.1, y - u.2)) (volume.prod volume) := by
      -- Swap u ↦ (x - u.1, y - u.2)? Even simpler: PF u * PG (x - u.1, y - u.2) vanishes outside [0, x] × [0, y] if x,y ≥ 0, or is 0 everywhere if ¬(x ≥ 0 ∧ y ≥ 0)!
      by_cases hxy : 0 ≤ x ∧ 0 ≤ y
      · rcases hxy with ⟨hx, hy⟩
        rcases hF with ⟨_, CF, kF, hCF, hbF⟩
        rcases hG with ⟨_, CG, kG, hCG, hbG⟩
        let M : ℝ := CF * CG * (1 + x + y) ^ (kF + kG)
        have hdom : Integrable
            ((Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) y).indicator (fun _ : ℝ × ℝ => M))
            (volume.prod volume) := by
          have h1 : Integrable ((Icc (0 : ℝ) x).indicator (fun _ : ℝ => M)) volume :=
            (integrable_indicator_iff measurableSet_Icc).mpr
              (continuousOn_const : ContinuousOn (fun _ : ℝ => M) (Icc 0 x)).integrableOn_Icc
          have h2 : Integrable ((Icc (0 : ℝ) y).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
            (integrable_indicator_iff measurableSet_Icc).mpr
              (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 y)).integrableOn_Icc
          have hp := h1.mul_prod h2
          refine hp.congr (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) y
          · rcases mem_prod.mp hu with ⟨hu1, hu2⟩
            dsimp only
            rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu1, Set.indicator_of_mem hu2, mul_one]
          · rw [Set.indicator_of_notMem hu]
            by_cases hu1 : u.1 ∈ Icc (0 : ℝ) x
            · have hu2 : u.2 ∉ Icc (0 : ℝ) y := fun h2 => hu (mem_prod.mpr ⟨hu1, h2⟩)
              simp [Set.indicator_of_notMem hu2]
            · simp [Set.indicator_of_notMem hu1]
        have hum : Measurable (fun u : ℝ × ℝ => PF u * PG (x - u.1, y - u.2)) :=
          hPF_m.mul (hPG_m.comp ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd)))
        refine hdom.mono' hum.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        dsimp [PF, PG]
        by_cases hu0 : 0 ≤ u.1 ∧ 0 ≤ u.2
        · by_cases hxu : 0 ≤ x - u.1 ∧ 0 ≤ y - u.2
          · have hmem : u ∈ Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) y :=
              mem_prod.mpr ⟨mem_Icc.mpr ⟨hu0.1, by linarith [hxu.1]⟩,
                mem_Icc.mpr ⟨hu0.2, by linarith [hxu.2]⟩⟩
            rw [Set.indicator_of_mem hmem, ite_eq_left hu0, ite_eq_left hxu]
            have hexp :
                Complex.exp (-(u.1 : ℂ) * s - (u.2 : ℂ) * t) * F u.1 u.2 *
                  (Complex.exp (-((x - u.1 : ℝ) : ℂ) * s - ((y - u.2 : ℝ) : ℂ) * t) *
                    G (x - u.1) (y - u.2)) =
                Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) * (F u.1 u.2 * G (x - u.1) (y - u.2)) := by
              have he : Complex.exp (-(u.1 : ℂ) * s - (u.2 : ℂ) * t) *
                  Complex.exp (-((x - u.1 : ℝ) : ℂ) * s - ((y - u.2 : ℝ) : ℂ) * t) =
                  Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) := by
                rw [← Complex.exp_add]; congr 1; push_cast; ring
              calc _ = (Complex.exp (-(u.1 : ℂ) * s - (u.2 : ℂ) * t) *
                      Complex.exp (-((x - u.1 : ℝ) : ℂ) * s - ((y - u.2 : ℝ) : ℂ) * t)) *
                      (F u.1 u.2 * G (x - u.1) (y - u.2)) := by ring
                _ = _ := by rw [he]
            rw [hexp, norm_mul, norm_mul, Complex.norm_exp]
            have hexp_le1 : Real.exp (-(x : ℂ) * s - (y : ℂ) * t).re ≤ 1 := by
              have hre : (-(x : ℂ) * s - (y : ℂ) * t).re = -s.re * x - t.re * y := by
                simp [sub_re, mul_re]; ring
              rw [hre]
              exact Real.exp_le_one_iff.mpr (by nlinarith only [hs, ht, hx, hy])
            have hFG_le : ‖F u.1 u.2‖ * ‖G (x - u.1) (y - u.2)‖ ≤ M := by
              dsimp [M]
              rw [pow_add]
              have h1 : (1 + u.1 + u.2) ^ kF ≤ (1 + x + y) ^ kF :=
                pow_le_pow_left₀ (by linarith) (by linarith) kF
              have h2 : (1 + (x - u.1) + (y - u.2)) ^ kG ≤ (1 + x + y) ^ kG :=
                pow_le_pow_left₀ (by linarith) (by linarith) kG
              calc ‖F u.1 u.2‖ * ‖G (x - u.1) (y - u.2)‖
                  ≤ (CF * (1 + u.1 + u.2) ^ kF) * (CG * (1 + (x - u.1) + (y - u.2)) ^ kG) :=
                    mul_le_mul (hbF u.1 u.2 hu0.1 hu0.2)
                      (hbG (x - u.1) (y - u.2) hxu.1 hxu.2) (norm_nonneg _)
                      (mul_nonneg hCF (pow_nonneg (by linarith) kF))
                _ ≤ (CF * (1 + x + y) ^ kF) * (CG * (1 + x + y) ^ kG) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h1 hCF)
                      (mul_le_mul_of_nonneg_left h2 hCG)
                      (mul_nonneg hCG (pow_nonneg (by linarith) kG))
                      (mul_nonneg hCF (pow_nonneg (by linarith) kF))
                _ = CF * CG * ((1 + x + y) ^ kF * (1 + x + y) ^ kG) := by ring
            calc Real.exp (-(x : ℂ) * s - (y : ℂ) * t).re *
                    (‖F u.1 u.2‖ * ‖G (x - u.1) (y - u.2)‖)
                ≤ 1 * M := mul_le_mul hexp_le1 hFG_le (by positivity) zero_le_one
              _ = M := one_mul M
          · rw [ite_eq_right hxu, mul_zero, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => by dsimp [M]; positivity) u
        · rw [ite_eq_right hu0, zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => by dsimp [M]; positivity) u
      · have hzero : (fun u : ℝ × ℝ => PF u * PG (x - u.1, y - u.2)) = fun _ => 0 := by
          ext u
          dsimp [PF, PG]
          by_cases hu0 : 0 ≤ u.1 ∧ 0 ≤ u.2
          · have hn : ¬ (0 ≤ x - u.1 ∧ 0 ≤ y - u.2) :=
              fun h => hxy ⟨by linarith [hu0.1, h.1], by linarith [hu0.2, h.2]⟩
            rw [ite_eq_right hn, mul_zero]
          · rw [ite_eq_right hu0, zero_mul]
        rw [hzero]; exact integrable_zero _ _ _
    rw [integral_prod _ hu_int]
    unfold conv2D
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      dsimp [PF, PG]
      by_cases hab : 0 ≤ a ∧ 0 ≤ b <;> by_cases hxyab : 0 ≤ x - a ∧ 0 ≤ y - b
      · rw [ite_eq_left hab, ite_eq_left hxyab, ite_eq_left hab, ite_eq_left hxyab]
        have hexp : Complex.exp (-(x : ℂ) * s - (y : ℂ) * t) =
            Complex.exp (-(a : ℂ) * s - (b : ℂ) * t) *
              Complex.exp (-((x - a : ℝ) : ℂ) * s - ((y - b : ℝ) : ℂ) * t) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      · rw [ite_eq_right hxyab, ite_eq_right hxyab, mul_zero, mul_zero, mul_zero]
      · rw [ite_eq_right hab, ite_eq_right hab, zero_mul, mul_zero, zero_mul]
      · rw [ite_eq_right hab, ite_eq_right hab, zero_mul, mul_zero, zero_mul]
    · rw [ite_eq_right hxy]
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun a =>
        integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_))
      dsimp [PF, PG]
      by_cases hab : 0 ≤ a ∧ 0 ≤ b
      · have hn : ¬ (0 ≤ x - a ∧ 0 ≤ y - b) :=
          fun h => hxy ⟨by linarith [hab.1, h.1], by linarith [hab.2, h.2]⟩
        rw [ite_eq_right hn, mul_zero]
      · rw [ite_eq_right hab, zero_mul]
  unfold laplace2D
  refine ((integral_prod _ hCFG_prod).symm).trans ?_
  have hpt_p : (fun p : ℝ × ℝ =>
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then
        Complex.exp (-(p.1 : ℂ) * s - (p.2 : ℂ) * t) * conv2D F G p.1 p.2 else 0) =
      fun p : ℝ × ℝ => ∫ u : ℝ × ℝ, PF u * PG (p.1 - u.1, p.2 - u.2) ∂(volume.prod volume) := by
    ext ⟨x, y⟩; exact hpt x y
  rw [hpt_p]
  have hunc_2d : Integrable
      (Function.uncurry fun (p u : ℝ × ℝ) => PF u * PG (p.1 - u.1, p.2 - u.2))
      ((volume.prod volume).prod (volume.prod volume)) := hjoint_swap.swap
  refine (integral_integral_swap
    (μ := volume.prod volume) (ν := volume.prod volume) hunc_2d).trans ?_
  have hinner :
      (fun u : ℝ × ℝ =>
        ∫ p : ℝ × ℝ, PF u * PG (p.1 - u.1, p.2 - u.2) ∂(volume.prod volume)) =
      fun u : ℝ × ℝ => PF u * ∫ p : ℝ × ℝ, PG p ∂(volume.prod volume) := by
    ext u
    rw [integral_const_mul]
    exact congrArg (PF u * ·) (integrable_prod_laplace2D_sub_right hG hs ht u.1 u.2).2.1
  rw [hinner, integral_mul_const]
  exact congrArg₂ (· * ·) (integral_prod PF hF_prod) (integral_prod PG hG_prod)


/-! ### Two-Probe Smooth 2D Kernel `probe2KernelC` and Exact Rational Laplace Transform -/

/-- Right-shift `(shift1D u r)(l) = u(r + l)`. -/
def shift1D (u : ℝ → ℂ) (r : ℝ) : ℝ → ℂ :=
  fun l => u (r + l)

/-- `∫_{r > 0} 1_{z < r} exp(-r * w) dr = exp(-z * w) / w` for `0 ≤ z` and `0 < w.re`. -/
lemma integral_Ioi_ite_lt_exp_neg_mul {w : ℂ} (hw : 0 < w.re) {z : ℝ} (hz : 0 ≤ z) :
    (∫ r : ℝ in Ioi (0 : ℝ), if z < r then Complex.exp (-(r : ℂ) * w) else 0) =
      Complex.exp (-(z : ℂ) * w) / w := by
  have hind1 :
      (∫ r : ℝ in Ioi (0 : ℝ), if z < r then Complex.exp (-(r : ℂ) * w) else 0) =
        ∫ r : ℝ, if z < r then Complex.exp (-(r : ℂ) * w) else 0 := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp [Set.indicator]
    by_cases hzr : z < r
    · have hr0 : r ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (lt_of_le_of_lt hz hzr)
      simp only [hr0, hzr, ↓reduceIte]
    · simp only [hzr, ↓reduceIte, ite_self]
  rw [hind1, ← integral_add_right_eq_self (fun u : ℝ =>
    if z < u then Complex.exp (-(u : ℂ) * w) else 0) z]
  have hpt : (fun u : ℝ => if z < u + z then Complex.exp (-((u + z : ℝ) : ℂ) * w) else 0) =
      fun u : ℝ => Complex.exp (-(z : ℂ) * w) *
        (Ioi (0 : ℝ)).indicator (fun r => Complex.exp (-(r : ℂ) * w)) u := by
    ext u
    dsimp [Set.indicator]
    by_cases hu : 0 < u
    · have hzu : z < u + z := by linarith only [hu]
      rw [ite_eq_left hzu, ite_eq_left (mem_Ioi.mpr hu), ← Complex.exp_add]
      congr 1; push_cast; ring
    · have hzu : ¬ (z < u + z) := by linarith only [hu]
      have hnu : u ∉ Ioi (0 : ℝ) := fun hm => hu (mem_Ioi.mp hm)
      rw [ite_eq_right hzu, ite_eq_right hnu, mul_zero]
  rw [hpt, integral_const_mul, integral_indicator measurableSet_Ioi,
    integral_Ioi_exp_neg_mul hw, mul_one_div]

/-- `∫_{r > 0} r * exp(-r * w) dr = 1 / w^2` whenever `0 < w.re`. -/
lemma integral_Ioi_mul_exp_neg_mul {w : ℂ} (hw : 0 < w.re) :
    (∫ r : ℝ in Ioi (0 : ℝ), (r : ℂ) * Complex.exp (-(r : ℂ) * w)) = 1 / w ^ 2 := by
  have hw_ne : w ≠ 0 := fun h => by rw [h, zero_re] at hw; exact lt_irrefl 0 hw
  have hw2_ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
  let F : ℝ → ℂ := fun r => -(1 + (r : ℂ) * w) * Complex.exp (-(r : ℂ) * w) / w ^ 2
  have hcont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 := by dsimp [F]; fun_prop
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt F ((r : ℂ) * Complex.exp (-(r : ℂ) * w)) r := by
    intro r _
    dsimp [F]
    have h1 : HasDerivAt (fun u : ℝ => -(1 + (u : ℂ) * w)) (-w) r := by
      have hc : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const w
      exact (hc.const_add (1 : ℂ)).neg
    have h2 : HasDerivAt (fun u : ℝ => -(u : ℂ) * w) (-w) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).neg.mul_const w
    have h3 := (h1.mul h2.cexp).div_const (w ^ 2)
    convert h3 using 1
    field_simp [hw2_ne]
    ring
  have hu1 : IsPolyBounded1D (fun r : ℝ => (r : ℂ)) := by
    refine ⟨Complex.continuous_ofReal.measurable, 1, 1, zero_le_one, fun r hr => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hr, pow_one, one_mul]
    linarith only [hr]
  have hint : IntegrableOn (fun r : ℝ => (r : ℂ) * Complex.exp (-(r : ℂ) * w))
      (Ioi (0 : ℝ)) volume := by
    have hfull := integrable_laplace1D_integrand hu1 hw
    have hind := (integrable_indicator_iff measurableSet_Ici).mp
      (hfull.congr (Eventually.of_forall fun r => by
        dsimp [Set.indicator]; by_cases hr : 0 ≤ r
        · rw [ite_eq_left hr, ite_eq_left (mem_Ici.mpr hr), mul_comm]
        · rw [ite_eq_right hr, ite_eq_right (fun hm => hr (mem_Ici.mp hm))]))
    rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm] at hind
  have htend : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    let K : ℝ := ((2 : ℝ) / min 1 (w.re / 2)) * ((1 + ‖w‖) / ‖w ^ 2‖)
    have hdom_t : Tendsto (fun r : ℝ => K * Real.exp (-(w.re / 2) * r)) atTop (𝓝 0) := by
      have hm : Tendsto (fun r : ℝ => (w.re / 2) * r) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (half_pos hw) tendsto_id
      have heq : (fun r : ℝ => K * Real.exp (-(w.re / 2) * r)) =
          fun r : ℝ => K * Real.exp (-((w.re / 2) * r)) := by ext r; ring_nf
      rw [heq]
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).const_mul K
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom_t
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    dsimp [F]
    rw [norm_div, norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-(r : ℂ) * w).re = -w.re * r := by simp [mul_re]; ring
    rw [hre]
    have hlin : ‖(1 : ℂ) + (r : ℂ) * w‖ ≤ (1 + ‖w‖) * (1 + r) := by
      calc ‖(1 : ℂ) + (r : ℂ) * w‖
          ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * w‖ := norm_add_le _ _
        _ = 1 + r * ‖w‖ := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
        _ ≤ (1 + ‖w‖) * (1 + r) := by nlinarith only [hr, norm_nonneg w]
    have hexp_b := one_add_pow_mul_exp_neg_le 1 hw hr
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hexp_b
    calc ‖(1 : ℂ) + (r : ℂ) * w‖ * Real.exp (-w.re * r) / ‖w ^ 2‖
        ≤ ((1 + ‖w‖) * ((1 + r) * Real.exp (-w.re * r))) / ‖w ^ 2‖ := by
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖(1 : ℂ) + (r : ℂ) * w‖ * Real.exp (-w.re * r)
              ≤ ((1 + ‖w‖) * (1 + r)) * Real.exp (-w.re * r) :=
                mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
            _ = (1 + ‖w‖) * ((1 + r) * Real.exp (-w.re * r)) := by ring
      _ ≤ ((1 + ‖w‖) * (((2 : ℝ) / min 1 (w.re / 2)) *
            Real.exp (-(w.re / 2) * r))) / ‖w ^ 2‖ := by
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hexp_b (by positivity)
      _ = K * Real.exp (-(w.re / 2) * r) := by dsimp [K]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend]
  dsimp [F]
  simp only [zero_sub, zero_mul, add_zero, neg_zero, Complex.exp_zero,
    mul_one, neg_div, neg_neg]

/-- `∫_{r > 0} min(r, z) * exp(-r * w) dr = (1 - exp(-z * w)) / w^2` for `0 ≤ z`, `0 < w.re`. -/
lemma integral_Ioi_min_mul_exp_neg_mul {w : ℂ} (hw : 0 < w.re) {z : ℝ} (hz : 0 ≤ z) :
    (∫ r : ℝ in Ioi (0 : ℝ), ((min r z : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * w)) =
      (1 - Complex.exp (-(z : ℂ) * w)) / w ^ 2 := by
  have hu1 : IsPolyBounded1D (fun r : ℝ => (r : ℂ)) := by
    refine ⟨Complex.continuous_ofReal.measurable, 1, 1, zero_le_one, fun r hr => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hr, pow_one, one_mul]; linarith only [hr]
  have hint_r : IntegrableOn (fun r : ℝ => (r : ℂ) * Complex.exp (-(r : ℂ) * w))
      (Ioi (0 : ℝ)) volume := by
    have hfull := integrable_laplace1D_integrand hu1 hw
    have hind := (integrable_indicator_iff measurableSet_Ici).mp
      (hfull.congr (Eventually.of_forall fun r => by
        dsimp [Set.indicator]; by_cases hr : 0 ≤ r
        · rw [ite_eq_left hr, ite_eq_left (mem_Ici.mpr hr), mul_comm]
        · rw [ite_eq_right hr, ite_eq_right (fun hm => hr (mem_Ici.mp hm))]))
    rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm] at hind
  have hint_max : IntegrableOn
      (fun r : ℝ => ((max 0 (r - z) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * w))
      (Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn]
    have hint_r' : Integrable (fun r : ℝ => ‖(r : ℂ) * Complex.exp (-(r : ℂ) * w)‖)
        (volume.restrict (Ioi (0 : ℝ))) := hint_r.norm
    refine hint_r'.mono' ?_ (Eventually.of_forall fun r => ?_)
    · exact (by fun_prop : Continuous fun r : ℝ =>
        ((max 0 (r - z) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * w)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left 0 _)]
      by_cases hr : 0 ≤ r
      · calc max 0 (r - z) * ‖Complex.exp (-(r : ℂ) * w)‖
            ≤ r * ‖Complex.exp (-(r : ℂ) * w)‖ :=
              mul_le_mul_of_nonneg_right (max_le hr (by linarith only [hz])) (norm_nonneg _)
          _ = ‖(r : ℂ) * Complex.exp (-(r : ℂ) * w)‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
      · rw [max_eq_left (by linarith only [hr, hz]), zero_mul]; exact norm_nonneg _
  have hmin_eq : ∀ r : ℝ, ((min r z : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * w) =
      (r : ℂ) * Complex.exp (-(r : ℂ) * w) -
        ((max 0 (r - z) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * w) := by
    intro r
    have hreal : min r z = r - max 0 (r - z) := by
      by_cases hrz : r ≤ z
      · rw [min_eq_left hrz, max_eq_left (by linarith only [hrz]), sub_zero]
      · rw [min_eq_right (le_of_not_ge hrz), max_eq_right (by linarith only [hrz])]; ring
    rw [hreal]; push_cast; ring
  simp_rw [hmin_eq]
  rw [integral_sub hint_r hint_max, integral_Ioi_mul_exp_neg_mul hw]
  have hmax_val :
      (∫ r : ℝ in Ioi (0 : ℝ), ((max 0 (r - z) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * w)) =
        Complex.exp (-(z : ℂ) * w) / w ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi]
    have hfull_eq :
        (Ioi (0 : ℝ)).indicator
          (fun r : ℝ => ((max 0 (r - z) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * w)) =
        fun r : ℝ => ((max 0 (r - z) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * w) := by
      ext r
      dsimp [Set.indicator]
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · rw [ite_eq_left hr]
      · have hr0 : r ≤ 0 := not_lt.mp fun h => hr (mem_Ioi.mpr h)
        rw [ite_eq_right hr, max_eq_left (by linarith only [hr0, hz]),
          Complex.ofReal_zero, zero_mul]
    rw [hfull_eq, ← integral_add_right_eq_self
      (fun r : ℝ => ((max 0 (r - z) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * w)) z]
    have hshift :
        (fun u : ℝ => ((max 0 (u + z - z) : ℝ) : ℂ) * Complex.exp (-((u + z : ℝ) : ℂ) * w)) =
        fun u : ℝ => Complex.exp (-(z : ℂ) * w) *
          (Ioi (0 : ℝ)).indicator (fun u : ℝ => (u : ℂ) * Complex.exp (-(u : ℂ) * w)) u := by
      ext u
      dsimp [Set.indicator]
      rw [add_sub_cancel_right]
      by_cases hu : 0 < u
      · rw [ite_eq_left (mem_Ioi.mpr hu), max_eq_right hu.le]
        have hex : Complex.exp (-((u + z : ℝ) : ℂ) * w) =
            Complex.exp (-(z : ℂ) * w) * Complex.exp (-(u : ℂ) * w) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hex]; ring
      · have hu0 : u ≤ 0 := not_lt.mp hu
        have hnu : u ∉ Ioi (0 : ℝ) := fun hm => hu (mem_Ioi.mp hm)
        rw [ite_eq_right hnu, max_eq_left hu0, Complex.ofReal_zero, zero_mul, mul_zero]
    rw [hshift, integral_const_mul, integral_indicator measurableSet_Ioi,
      integral_Ioi_mul_exp_neg_mul hw, mul_one_div]
  rw [hmax_val, sub_div]

/-- Line 1 of the smooth 2-probe 2D kernel (`(probes:bv)` with `d ≡ 1`):
`D * T_b * T_e = conv1Dx e D₁[b] + conv1Dy e D₁[b] + conv2D (sumArg2D ep) D₁[b]`. -/
noncomputable def probe2Line1C (b e ep : ℝ → ℂ) (x y : ℝ) : ℂ :=
  conv1Dx e (probe1KernelC b) x y +
    conv1Dy e (probe1KernelC b) x y +
    conv2D (sumArg2D ep) (probe1KernelC b) x y

/-- `r`-correlated `min(r, z)` 1D convolution helper for Line 2 of `probe2KernelC`. -/
noncomputable def corrMinConv1D (bp ep : ℝ → ℂ) (z q : ℝ) : ℂ :=
  ∫ r : ℝ in Ioi (0 : ℝ),
    ((min r z : ℝ) : ℂ) * conv1D (shift1D bp r) (shift1D ep r) q

/-- `r`-correlated `min(r, z)` symmetrized tensor helper for Line 2 of `probe2KernelC`. -/
noncomputable def corrMinSymTensor (bp ep : ℝ → ℂ) (z q1 q2 : ℝ) : ℂ :=
  ∫ r : ℝ in Ioi (0 : ℝ),
    ((min r z : ℝ) : ℂ) * (bp (r + q1) * ep (r + q2) + ep (r + q1) * bp (r + q2))

/-- Line 2 of the smooth 2-probe 2D kernel (`-∫_{r>0} ∫_0^r D * J_z * K_{b_r} * K_{e_r} dz dr`). -/
noncomputable def probe2Line2C (bp ep : ℝ → ℂ) (x y : ℝ) : ℂ :=
  -((1 / 4 : ℝ) : ℂ) *
    ((if 0 ≤ y ∧ 0 ≤ x - y then corrMinConv1D bp ep y (x - y) else 0) +
      (if 0 ≤ x ∧ 0 < y - x then corrMinConv1D bp ep x (y - x) else 0) -
      ∫ z : ℝ,
        if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          corrMinSymTensor bp ep z (x - z) (y - z)
        else 0)

/-- Smooth 2D cross-kernel `H2d` for Line 3 of `probe2KernelC`. -/
noncomputable def probe2H2dC (b bp e ep : ℝ → ℂ) (q1 q2 : ℝ) : ℂ :=
  -((1 / 2 : ℝ) : ℂ) * (tensor2D e bp q1 q2 + tensor2D ep b q1 q2) +
    ((1 / 4 : ℝ) : ℂ) * (conv1Dx bp (sumArg2D ep) q1 q2 - conv1Dx ep (sumArg2D bp) q1 q2) +
    ((1 / 4 : ℝ) : ℂ) * (conv1Dy ep (sumArg2D bp) q1 q2 - conv1Dy bp (sumArg2D ep) q1 q2)

/-- `r`-tail 1D convolution helper (`z < r`) for Line 3 of `probe2KernelC`. -/
noncomputable def corrTailConv1D (u v : ℝ → ℂ) (z q : ℝ) : ℂ :=
  ∫ r : ℝ in Ioi (0 : ℝ),
    if z < r then conv1D (shift1D u r) (shift1D v r) q else 0

/-- `r`-tail 2D `H2d` helper (`z < r`) for Line 3 of `probe2KernelC`. -/
noncomputable def corrTailH2d (b bp e ep : ℝ → ℂ) (z q1 q2 : ℝ) : ℂ :=
  ∫ r : ℝ in Ioi (0 : ℝ),
    if z < r then
      probe2H2dC (shift1D b r) (shift1D bp r) (shift1D e r) (shift1D ep r) q1 q2
    else 0

/-- Line 3 of the smooth 2-probe 2D kernel
(`∫_{r>0} (J_0 - J_r) * D * (K_{b_r} * P_{e_r}^1 - P_{b_r}^2 * K_{e_r}) dr`). -/
noncomputable def probe2Line3C (b bp e ep : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (if 0 ≤ y ∧ 0 ≤ x - y then corrTailConv1D bp e y (x - y) else 0) +
    ((1 / 2 : ℝ) : ℂ) * (if 0 ≤ x ∧ 0 < y - x then corrTailConv1D b ep x (y - x) else 0) +
    ∫ z : ℝ,
      if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
        corrTailH2d b bp e ep z (x - z) (y - z)
      else 0

/-- Smooth 2D kernel `P_b^2 * P_e^1` for Line 4 of `probe2KernelC`. -/
noncomputable def probe2G2dC (b bp e ep : ℝ → ℂ) (q1 q2 : ℝ) : ℂ :=
  tensor2D e b q1 q2 +
    ((1 / 2 : ℝ) : ℂ) * conv1Dx e (sumArg2D bp) q1 q2 +
    ((1 / 2 : ℝ) : ℂ) * conv1Dy b (sumArg2D ep) q1 q2 +
    ((1 / 4 : ℝ) : ℂ) * conv2D (sumArg2D bp) (sumArg2D ep) q1 q2

/-- Line 4 of the smooth 2-probe 2D kernel (`∫_{r>0} (J_0 - J_r) * D' * P_{b_r}^2 * P_{e_r}^1 dr`). -/
noncomputable def probe2Line4C (b bp e ep : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (∫ r : ℝ in Ioi (0 : ℝ),
    probe2G2dC (shift1D b r) (shift1D bp r) (shift1D e r) (shift1D ep r) x y) -
  (∫ r : ℝ in Ioi (0 : ℝ),
    if 0 ≤ x - r ∧ 0 ≤ y - r then
      probe2G2dC (shift1D b r) (shift1D bp r) (shift1D e r) (shift1D ep r) (x - r) (y - r)
    else 0)

/-- Complete smooth 2-probe 2D kernel `D₂[b, b', e, e'](ξ, η)`. -/
noncomputable def probe2KernelC (b bp e ep : ℝ → ℂ) (ξ η : ℝ) : ℂ :=
  probe2Line1C b e ep ξ η +
    probe2Line2C bp ep ξ η +
    probe2Line3C b bp e ep ξ η +
    probe2Line4C b bp e ep ξ η

lemma isPolyBounded2D_probe1KernelC_exp {u : ℂ} (hu : 0 ≤ u.re) :
    IsPolyBounded2D (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * u))) := by
  let eu : ℝ → ℂ := fun l => Complex.exp (-(l : ℂ) * u)
  let c1 : ℝ → ℂ := fun _ => (1 : ℂ)
  have heu : IsPolyBounded1D eu := isPolyBounded1D_exp_neg hu
  have hc1 : IsPolyBounded1D c1 := isPolyBounded1D_const 1
  have hmeas : Measurable (Function.uncurry (probe1KernelC eu)) := by
    unfold probe1KernelC
    have hm1 : Measurable (fun p : ℝ × ℝ =>
        Complex.exp (-((|p.1 - p.2| : ℝ) : ℂ) * u)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_fst.sub continuous_snd).abs).neg.mul
          continuous_const)).measurable
    have hm2 : Measurable (fun p : ℝ × ℝ =>
        Complex.exp (-((p.1 + p.2 : ℝ) : ℂ) * u)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_fst.add continuous_snd)).neg.mul
          continuous_const)).measurable
    exact (measurable_const.mul hm1).add (measurable_const.mul hm2)
  refine ⟨hmeas, 1, 0, zero_le_one, fun x y hx hy => ?_⟩
  unfold probe1KernelC
  rw [pow_zero, mul_one]
  have hb1 : ‖Complex.exp (-((|x - y| : ℝ) : ℂ) * u)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (-((|x - y| : ℝ) : ℂ) * u).re = -u.re * |x - y| := by simp [mul_re]; ring
    rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith [hu, abs_nonneg (x - y)])
  have hb2 : ‖Complex.exp (-((x + y : ℝ) : ℂ) * u)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (-((x + y : ℝ) : ℂ) * u).re = -u.re * (x + y) := by simp [mul_re]; ring
    rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith [hu, hx, hy])
  have hnorm_half : ‖((1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  calc ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (-((|x - y| : ℝ) : ℂ) * u) +
          ((1 / 2 : ℝ) : ℂ) * Complex.exp (-((x + y : ℝ) : ℂ) * u)‖
      ≤ ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (-((|x - y| : ℝ) : ℂ) * u)‖ +
          ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (-((x + y : ℝ) : ℂ) * u)‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖Complex.exp (-((|x - y| : ℝ) : ℂ) * u)‖ +
          (1 / 2 : ℝ) * ‖Complex.exp (-((x + y : ℝ) : ℂ) * u)‖ := by
        rw [norm_mul, norm_mul, hnorm_half]
    _ ≤ 1 := by linarith only [hb1, hb2]

lemma shift1D_exp_mul (c w : ℂ) (r : ℝ) :
    shift1D (fun l : ℝ => c * Complex.exp (-(l : ℂ) * w)) r =
      fun l : ℝ => Complex.exp (-(r : ℂ) * w) * (c * Complex.exp (-(l : ℂ) * w)) := by
  ext l
  unfold shift1D
  dsimp only
  have hexp : Complex.exp (-((r + l : ℝ) : ℂ) * w) =
      Complex.exp (-(r : ℂ) * w) * Complex.exp (-(l : ℂ) * w) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

lemma conv1D_const_mul_both (α β : ℂ) (u v : ℝ → ℂ) (q : ℝ) :
    conv1D (fun l => α * u l) (fun l => β * v l) q = (α * β) * conv1D u v q := by
  unfold conv1D
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  by_cases ha : 0 ≤ a <;> by_cases hqa : 0 ≤ q - a
  · rw [ite_eq_left ha, ite_eq_left hqa, ite_eq_left ha, ite_eq_left hqa]; ring
  · rw [ite_eq_right hqa, ite_eq_right hqa, mul_zero, mul_zero, mul_zero]
  · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, zero_mul, mul_zero]
  · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, zero_mul, mul_zero]

lemma conv1Dx_const_mul_both (α β : ℂ) (u : ℝ → ℂ) (F : ℝ → ℝ → ℂ) (x y : ℝ) :
    conv1Dx (fun l => α * u l) (fun a b => β * F a b) x y = (α * β) * conv1Dx u F x y := by
  unfold conv1Dx
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  by_cases ha : 0 ≤ a <;> by_cases hxya : 0 ≤ x - a ∧ 0 ≤ y
  · rw [ite_eq_left ha, ite_eq_left hxya, ite_eq_left ha, ite_eq_left hxya]; ring
  · rw [ite_eq_right hxya, ite_eq_right hxya, mul_zero, mul_zero, mul_zero]
  · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, zero_mul, mul_zero]
  · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, zero_mul, mul_zero]

lemma conv1Dy_const_mul_both (α β : ℂ) (v : ℝ → ℂ) (F : ℝ → ℝ → ℂ) (x y : ℝ) :
    conv1Dy (fun l => α * v l) (fun a b => β * F a b) x y = (α * β) * conv1Dy v F x y := by
  unfold conv1Dy
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  dsimp only
  by_cases hb : 0 ≤ b <;> by_cases hxyb : 0 ≤ x ∧ 0 ≤ y - b
  · rw [ite_eq_left hb, ite_eq_left hxyb, ite_eq_left hb, ite_eq_left hxyb]; ring
  · rw [ite_eq_right hxyb, ite_eq_right hxyb, mul_zero, mul_zero, mul_zero]
  · rw [ite_eq_right hb, ite_eq_right hb, zero_mul, zero_mul, mul_zero]
  · rw [ite_eq_right hb, ite_eq_right hb, zero_mul, zero_mul, mul_zero]

lemma conv2D_const_mul_both (α β : ℂ) (F G : ℝ → ℝ → ℂ) (x y : ℝ) :
    conv2D (fun a b => α * F a b) (fun a b => β * G a b) x y = (α * β) * conv2D F G x y := by
  unfold conv2D
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  dsimp only
  by_cases hab : 0 ≤ a ∧ 0 ≤ b <;> by_cases hxyab : 0 ≤ x - a ∧ 0 ≤ y - b
  · rw [ite_eq_left hab, ite_eq_left hxyab, ite_eq_left hab, ite_eq_left hxyab]; ring
  · rw [ite_eq_right hxyab, ite_eq_right hxyab, mul_zero, mul_zero, mul_zero]
  · rw [ite_eq_right hab, ite_eq_right hab, zero_mul, zero_mul, mul_zero]
  · rw [ite_eq_right hab, ite_eq_right hab, zero_mul, zero_mul, mul_zero]

lemma sumArg2D_exp_eq_tensor2D (c w : ℂ) :
    sumArg2D (fun l : ℝ => c * Complex.exp (-(l : ℂ) * w)) =
      fun x y : ℝ => c * tensor2D (fun l => Complex.exp (-(l : ℂ) * w))
        (fun l => Complex.exp (-(l : ℂ) * w)) x y := by
  ext x y
  unfold sumArg2D tensor2D
  dsimp only
  have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * w) =
      Complex.exp (-(x : ℂ) * w) * Complex.exp (-(y : ℂ) * w) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]

lemma laplace2D_sumArg2D_exp (c : ℂ) {w s t : ℂ}
    (hsw : 0 < (s + w).re) (htw : 0 < (t + w).re) :
    laplace2D (sumArg2D (fun l : ℝ => c * Complex.exp (-(l : ℂ) * w))) s t =
      c / ((s + w) * (t + w)) := by
  rw [sumArg2D_exp_eq_tensor2D, laplace2D_const_mul, laplace2D_tensor2D,
    laplace1D_exp hsw, laplace1D_exp htw, div_mul_div_comm, one_mul, mul_div_assoc', mul_one]

/-- **Exact 2D Laplace Transform of the 2-Probe Exponential Kernel**:
For `0 < s.re`, `0 < t.re`, `0 < u.re`, and `0 < v.re`, setting `S = s + t`, `w' = u + v`,
`T_u = (S + u) / ((s + u)(t + u))`, and `T_v = (S + v) / ((s + v)(t + v))`,
`laplace2D (probe2KernelC (exp(-· u)) (-u exp(-· u)) (exp(-· v)) (-v exp(-· v))) s t =
  (T_u * T_v / S) * (1 + s * t / (w' * (w' + S)))`. -/
theorem laplace2D_probe2_exp_full {s t u v : ℂ}
    (hs : 0 < s.re) (ht : 0 < t.re) (hu : 0 < u.re) (hv : 0 < v.re) :
    IsPolyBounded2D
      (probe2KernelC
        (fun l => Complex.exp (-(l : ℂ) * u))
        (fun l => -u * Complex.exp (-(l : ℂ) * u))
        (fun l => Complex.exp (-(l : ℂ) * v))
        (fun l => -v * Complex.exp (-(l : ℂ) * v))) ∧
    laplace2D
      (probe2KernelC
        (fun l => Complex.exp (-(l : ℂ) * u))
        (fun l => -u * Complex.exp (-(l : ℂ) * u))
        (fun l => Complex.exp (-(l : ℂ) * v))
        (fun l => -v * Complex.exp (-(l : ℂ) * v))) s t =
      (((s + t + u) / ((s + u) * (t + u))) * ((s + t + v) / ((s + v) * (t + v))) / (s + t)) *
        (1 + s * t / ((u + v) * ((u + v) + (s + t)))) := by
  let eu : ℝ → ℂ := fun l => Complex.exp (-(l : ℂ) * u)
  let du : ℝ → ℂ := fun l => -u * Complex.exp (-(l : ℂ) * u)
  let ev : ℝ → ℂ := fun l => Complex.exp (-(l : ℂ) * v)
  let dv : ℝ → ℂ := fun l => -v * Complex.exp (-(l : ℂ) * v)
  let wp : ℂ := u + v
  have hwp : 0 < wp.re := by change 0 < (u + v).re; rw [add_re]; exact add_pos hu hv
  have hwp_ne : wp ≠ 0 := fun h => by rw [h, zero_re] at hwp; exact lt_irrefl 0 hwp
  have heu : IsPolyBounded1D eu := isPolyBounded1D_exp_neg hu.le
  have hdu : IsPolyBounded1D du := isPolyBounded1D_const_mul (-u) heu
  have hev : IsPolyBounded1D ev := isPolyBounded1D_exp_neg hv.le
  have hdv : IsPolyBounded1D dv := isPolyBounded1D_const_mul (-v) hev
  let ewp : ℝ → ℂ := fun z => Complex.exp (-(z : ℂ) * wp)
  let c1 : ℝ → ℂ := fun _ => (1 : ℂ)
  let d2 : ℝ → ℂ := fun z => (1 / wp ^ 2) * (c1 z - ewp z)
  let d3 : ℝ → ℂ := fun z => (1 / wp) * ewp z
  have hewp : IsPolyBounded1D ewp := isPolyBounded1D_exp_neg hwp.le
  have hc1 : IsPolyBounded1D c1 := isPolyBounded1D_const 1
  have hd2 : IsPolyBounded1D d2 :=
    isPolyBounded1D_const_mul (1 / wp ^ 2) (isPolyBounded1D_sub hc1 hewp)
  have hd3 : IsPolyBounded1D d3 := isPolyBounded1D_const_mul (1 / wp) hewp
  have hD1b : IsPolyBounded2D (probe1KernelC eu) := isPolyBounded2D_probe1KernelC_exp hu.le
  -- Shift scaling helpers for eu, du, ev, dv
  have hshift_eu : ∀ r : ℝ, shift1D eu r = fun l => Complex.exp (-(r : ℂ) * u) * eu l := by
    intro r; simpa [eu] using shift1D_exp_mul 1 u r
  have hshift_du : ∀ r : ℝ, shift1D du r = fun l => Complex.exp (-(r : ℂ) * u) * du l :=
    fun r => shift1D_exp_mul (-u) u r
  have hshift_ev : ∀ r : ℝ, shift1D ev r = fun l => Complex.exp (-(r : ℂ) * v) * ev l := by
    intro r; simpa [ev] using shift1D_exp_mul 1 v r
  have hshift_dv : ∀ r : ℝ, shift1D dv r = fun l => Complex.exp (-(r : ℂ) * v) * dv l :=
    fun r => shift1D_exp_mul (-v) v r
  have hexp_uv : ∀ r : ℝ,
      Complex.exp (-(r : ℂ) * u) * Complex.exp (-(r : ℂ) * v) =
        Complex.exp (-(r : ℂ) * wp) := by
    intro r; dsimp [wp]; rw [← Complex.exp_add]; congr 1; ring
  have hexp_vu : ∀ r : ℝ,
      Complex.exp (-(r : ℂ) * v) * Complex.exp (-(r : ℂ) * u) =
        Complex.exp (-(r : ℂ) * wp) := by
    intro r; rw [mul_comm, hexp_uv]
  -- Pointwise reduction of Line 2 to combinators
  have hL2_eq : probe2Line2C du dv = fun x y =>
      -((1 / 4 : ℝ) : ℂ) *
        (diagPush1 d2 (conv1D du dv) x y +
          diagPush2Strict d2 (conv1D du dv) x y -
          convDiag d2 (fun q1 q2 => tensor2D du dv q1 q2 + tensor2D dv du q1 q2) x y) := by
    ext x y
    unfold probe2Line2C diagPush1 diagPush2Strict convDiag
    have hcm1 : ∀ z q : ℝ, 0 ≤ z → corrMinConv1D du dv z q = d2 z * conv1D du dv q := by
      intro z q hz
      unfold corrMinConv1D
      have hpt : (fun r : ℝ => ((min r z : ℝ) : ℂ) * conv1D (shift1D du r) (shift1D dv r) q) =
          fun r : ℝ => (((min r z : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * wp)) * conv1D du dv q := by
        ext r
        rw [hshift_du r, hshift_dv r, conv1D_const_mul_both, hexp_uv r]; ring
      rw [hpt, integral_mul_const, integral_Ioi_min_mul_exp_neg_mul hwp hz]
      dsimp [d2, c1, ewp]; ring
    have hcm2 : ∀ z q1 q2 : ℝ, 0 ≤ z →
        corrMinSymTensor du dv z q1 q2 =
          d2 z * (tensor2D du dv q1 q2 + tensor2D dv du q1 q2) := by
      intro z q1 q2 hz
      unfold corrMinSymTensor tensor2D
      have hpt : (fun r : ℝ => ((min r z : ℝ) : ℂ) *
            (du (r + q1) * dv (r + q2) + dv (r + q1) * du (r + q2))) =
          fun r : ℝ => (((min r z : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * wp)) *
            (du q1 * dv q2 + dv q1 * du q2) := by
        ext r
        have h1 : du (r + q1) = Complex.exp (-(r : ℂ) * u) * du q1 :=
          congrFun (hshift_du r) q1
        have h2 : dv (r + q2) = Complex.exp (-(r : ℂ) * v) * dv q2 :=
          congrFun (hshift_dv r) q2
        have h3 : dv (r + q1) = Complex.exp (-(r : ℂ) * v) * dv q1 :=
          congrFun (hshift_dv r) q1
        have h4 : du (r + q2) = Complex.exp (-(r : ℂ) * u) * du q2 :=
          congrFun (hshift_du r) q2
        rw [h1, h2, h3, h4]
        calc ((min r z : ℝ) : ℂ) *
              ((Complex.exp (-(r : ℂ) * u) * du q1) * (Complex.exp (-(r : ℂ) * v) * dv q2) +
                (Complex.exp (-(r : ℂ) * v) * dv q1) * (Complex.exp (-(r : ℂ) * u) * du q2))
            = ((min r z : ℝ) : ℂ) *
              ((Complex.exp (-(r : ℂ) * u) * Complex.exp (-(r : ℂ) * v)) *
                (du q1 * dv q2 + dv q1 * du q2)) := by ring
          _ = _ := by rw [hexp_uv r]; ring
      rw [hpt, integral_mul_const, integral_Ioi_min_mul_exp_neg_mul hwp hz]
      dsimp [d2, c1, ewp]; ring
    congr 1
    congr 1
    · congr 1
      · by_cases h1 : 0 ≤ y ∧ 0 ≤ x - y
        · rw [ite_eq_left h1, ite_eq_left h1, hcm1 y (x - y) h1.1]
        · rw [ite_eq_right h1, ite_eq_right h1]
      · by_cases h2 : 0 ≤ x ∧ 0 < y - x
        · rw [ite_eq_left h2, ite_eq_left h2, hcm1 x (y - x) h2.1]
        · rw [ite_eq_right h2, ite_eq_right h2]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : 0 ≤ z <;> by_cases hxyz : 0 ≤ x - z ∧ 0 ≤ y - z
      · rw [ite_eq_left ⟨hz, hxyz⟩, ite_eq_left hz, ite_eq_left hxyz, hcm2 z (x - z) (y - z) hz]
      · rw [ite_eq_right (fun h => hxyz h.2), ite_eq_right hxyz, mul_zero]
      · rw [ite_eq_right (fun h => hz h.1), ite_eq_right hz, zero_mul]
      · rw [ite_eq_right (fun h => hz h.1), ite_eq_right hz, zero_mul]
  -- Scaling of H2d and G2d under shift1D
  have hH2d_shift : ∀ r q1 q2 : ℝ,
      probe2H2dC (shift1D eu r) (shift1D du r) (shift1D ev r) (shift1D dv r) q1 q2 =
        Complex.exp (-(r : ℂ) * wp) * probe2H2dC eu du ev dv q1 q2 := by
    intro r q1 q2
    unfold probe2H2dC
    have hsum_du : sumArg2D (shift1D du r) =
        fun a b => Complex.exp (-(r : ℂ) * u) * sumArg2D du a b := by
      ext a b; unfold sumArg2D; exact congrFun (hshift_du r) (a + b)
    have hsum_dv : sumArg2D (shift1D dv r) =
        fun a b => Complex.exp (-(r : ℂ) * v) * sumArg2D dv a b := by
      ext a b; unfold sumArg2D; exact congrFun (hshift_dv r) (a + b)
    rw [hsum_du, hsum_dv, hshift_eu r, hshift_du r, hshift_ev r, hshift_dv r,
      conv1Dx_const_mul_both, conv1Dx_const_mul_both,
      conv1Dy_const_mul_both, conv1Dy_const_mul_both]
    unfold tensor2D
    dsimp only
    calc -((1 / 2 : ℝ) : ℂ) *
            ((Complex.exp (-(r : ℂ) * v) * ev q1) * (Complex.exp (-(r : ℂ) * u) * du q2) +
              (Complex.exp (-(r : ℂ) * v) * dv q1) * (Complex.exp (-(r : ℂ) * u) * eu q2)) +
          ((1 / 4 : ℝ) : ℂ) *
            ((Complex.exp (-(r : ℂ) * u) * Complex.exp (-(r : ℂ) * v)) *
                conv1Dx du (sumArg2D dv) q1 q2 -
              (Complex.exp (-(r : ℂ) * v) * Complex.exp (-(r : ℂ) * u)) *
                conv1Dx dv (sumArg2D du) q1 q2) +
          ((1 / 4 : ℝ) : ℂ) *
            ((Complex.exp (-(r : ℂ) * v) * Complex.exp (-(r : ℂ) * u)) *
                conv1Dy dv (sumArg2D du) q1 q2 -
              (Complex.exp (-(r : ℂ) * u) * Complex.exp (-(r : ℂ) * v)) *
                conv1Dy du (sumArg2D dv) q1 q2)
        = (Complex.exp (-(r : ℂ) * u) * Complex.exp (-(r : ℂ) * v)) *
            (-((1 / 2 : ℝ) : ℂ) * (ev q1 * du q2 + dv q1 * eu q2) +
              ((1 / 4 : ℝ) : ℂ) *
                (conv1Dx du (sumArg2D dv) q1 q2 - conv1Dx dv (sumArg2D du) q1 q2) +
              ((1 / 4 : ℝ) : ℂ) *
                (conv1Dy dv (sumArg2D du) q1 q2 - conv1Dy du (sumArg2D dv) q1 q2)) := by ring
      _ = _ := by rw [hexp_uv r]
  have hG2d_shift : ∀ r q1 q2 : ℝ,
      probe2G2dC (shift1D eu r) (shift1D du r) (shift1D ev r) (shift1D dv r) q1 q2 =
        Complex.exp (-(r : ℂ) * wp) * probe2G2dC eu du ev dv q1 q2 := by
    intro r q1 q2
    unfold probe2G2dC
    have hsum_du : sumArg2D (shift1D du r) =
        fun a b => Complex.exp (-(r : ℂ) * u) * sumArg2D du a b := by
      ext a b; unfold sumArg2D; exact congrFun (hshift_du r) (a + b)
    have hsum_dv : sumArg2D (shift1D dv r) =
        fun a b => Complex.exp (-(r : ℂ) * v) * sumArg2D dv a b := by
      ext a b; unfold sumArg2D; exact congrFun (hshift_dv r) (a + b)
    rw [hsum_du, hsum_dv, hshift_eu r, hshift_ev r,
      conv1Dx_const_mul_both, conv1Dy_const_mul_both, conv2D_const_mul_both]
    unfold tensor2D
    dsimp only
    calc (Complex.exp (-(r : ℂ) * v) * ev q1) * (Complex.exp (-(r : ℂ) * u) * eu q2) +
          ((1 / 2 : ℝ) : ℂ) * ((Complex.exp (-(r : ℂ) * v) * Complex.exp (-(r : ℂ) * u)) *
            conv1Dx ev (sumArg2D du) q1 q2) +
          ((1 / 2 : ℝ) : ℂ) * ((Complex.exp (-(r : ℂ) * u) * Complex.exp (-(r : ℂ) * v)) *
            conv1Dy eu (sumArg2D dv) q1 q2) +
          ((1 / 4 : ℝ) : ℂ) * ((Complex.exp (-(r : ℂ) * u) * Complex.exp (-(r : ℂ) * v)) *
            conv2D (sumArg2D du) (sumArg2D dv) q1 q2)
        = (Complex.exp (-(r : ℂ) * u) * Complex.exp (-(r : ℂ) * v)) *
            (ev q1 * eu q2 + ((1 / 2 : ℝ) : ℂ) * conv1Dx ev (sumArg2D du) q1 q2 +
              ((1 / 2 : ℝ) : ℂ) * conv1Dy eu (sumArg2D dv) q1 q2 +
              ((1 / 4 : ℝ) : ℂ) * conv2D (sumArg2D du) (sumArg2D dv) q1 q2) := by ring
      _ = _ := by rw [hexp_uv r]
  -- Pointwise reduction of Line 3 to combinators
  have hL3_eq : probe2Line3C eu du ev dv = fun x y =>
      ((1 / 2 : ℝ) : ℂ) * diagPush1 d3 (conv1D du ev) x y +
        ((1 / 2 : ℝ) : ℂ) * diagPush2Strict d3 (conv1D eu dv) x y +
        convDiag d3 (probe2H2dC eu du ev dv) x y := by
    ext x y
    unfold probe2Line3C diagPush1 diagPush2Strict convDiag
    have hct_duev : ∀ z q : ℝ, 0 ≤ z → corrTailConv1D du ev z q = d3 z * conv1D du ev q := by
      intro z q hz
      unfold corrTailConv1D
      have hpt : (fun r : ℝ => if z < r then conv1D (shift1D du r) (shift1D ev r) q else 0) =
          fun r : ℝ => (if z < r then Complex.exp (-(r : ℂ) * wp) else 0) * conv1D du ev q := by
        ext r
        by_cases hzr : z < r
        · rw [ite_eq_left hzr, ite_eq_left hzr, hshift_du r, hshift_ev r,
            conv1D_const_mul_both, hexp_uv r]
        · rw [ite_eq_right hzr, ite_eq_right hzr, zero_mul]
      rw [hpt, integral_mul_const, integral_Ioi_ite_lt_exp_neg_mul hwp hz]
      dsimp [d3, ewp]; ring
    have hct_eudv : ∀ z q : ℝ, 0 ≤ z → corrTailConv1D eu dv z q = d3 z * conv1D eu dv q := by
      intro z q hz
      unfold corrTailConv1D
      have hpt : (fun r : ℝ => if z < r then conv1D (shift1D eu r) (shift1D dv r) q else 0) =
          fun r : ℝ => (if z < r then Complex.exp (-(r : ℂ) * wp) else 0) * conv1D eu dv q := by
        ext r
        by_cases hzr : z < r
        · rw [ite_eq_left hzr, ite_eq_left hzr, hshift_eu r, hshift_dv r,
            conv1D_const_mul_both, hexp_uv r]
        · rw [ite_eq_right hzr, ite_eq_right hzr, zero_mul]
      rw [hpt, integral_mul_const, integral_Ioi_ite_lt_exp_neg_mul hwp hz]
      dsimp [d3, ewp]; ring
    have hct_H : ∀ z q1 q2 : ℝ, 0 ≤ z →
        corrTailH2d eu du ev dv z q1 q2 = d3 z * probe2H2dC eu du ev dv q1 q2 := by
      intro z q1 q2 hz
      unfold corrTailH2d
      have hpt : (fun r : ℝ => if z < r then
            probe2H2dC (shift1D eu r) (shift1D du r) (shift1D ev r) (shift1D dv r) q1 q2 else 0) =
          fun r : ℝ => (if z < r then Complex.exp (-(r : ℂ) * wp) else 0) *
            probe2H2dC eu du ev dv q1 q2 := by
        ext r
        by_cases hzr : z < r
        · rw [ite_eq_left hzr, ite_eq_left hzr, hH2d_shift r q1 q2]
        · rw [ite_eq_right hzr, ite_eq_right hzr, zero_mul]
      rw [hpt, integral_mul_const, integral_Ioi_ite_lt_exp_neg_mul hwp hz]
      dsimp [d3, ewp]; ring
    congr 1
    · congr 1
      · congr 1
        by_cases h1 : 0 ≤ y ∧ 0 ≤ x - y
        · rw [ite_eq_left h1, ite_eq_left h1, hct_duev y (x - y) h1.1]
        · rw [ite_eq_right h1, ite_eq_right h1]
      · congr 1
        by_cases h2 : 0 ≤ x ∧ 0 < y - x
        · rw [ite_eq_left h2, ite_eq_left h2, hct_eudv x (y - x) h2.1]
        · rw [ite_eq_right h2, ite_eq_right h2]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : 0 ≤ z <;> by_cases hxyz : 0 ≤ x - z ∧ 0 ≤ y - z
      · rw [ite_eq_left ⟨hz, hxyz⟩, ite_eq_left hz, ite_eq_left hxyz, hct_H z (x - z) (y - z) hz]
      · rw [ite_eq_right (fun h => hxyz h.2), ite_eq_right hxyz, mul_zero]
      · rw [ite_eq_right (fun h => hz h.1), ite_eq_right hz, zero_mul]
      · rw [ite_eq_right (fun h => hz h.1), ite_eq_right hz, zero_mul]
  -- Pointwise reduction of Line 4 to combinators
  have hL4_eq : probe2Line4C eu du ev dv = fun x y =>
      (1 / wp) * probe2G2dC eu du ev dv x y -
        convDiag ewp (probe2G2dC eu du ev dv) x y := by
    ext x y
    unfold probe2Line4C convDiag
    congr 1
    · simp_rw [hG2d_shift]
      rw [integral_mul_const, integral_Ioi_exp_neg_mul hwp]
    · have hind : (fun r : ℝ =>
          (if 0 ≤ r then ewp r else 0) *
            (if 0 ≤ x - r ∧ 0 ≤ y - r then probe2G2dC eu du ev dv (x - r) (y - r) else 0)) =
          (Ici (0 : ℝ)).indicator (fun r : ℝ =>
            if 0 ≤ x - r ∧ 0 ≤ y - r then
              Complex.exp (-(r : ℂ) * wp) * probe2G2dC eu du ev dv (x - r) (y - r)
            else 0) := by
        ext r
        dsimp [Set.indicator, ewp]
        by_cases hr : 0 ≤ r <;> by_cases hxyr : 0 ≤ x - r ∧ 0 ≤ y - r
        · rw [ite_eq_left hr, ite_eq_left hxyr, ite_eq_left (mem_Ici.mpr hr), ite_eq_left hxyr]
        · rw [ite_eq_left hr, ite_eq_right hxyr, ite_eq_left (mem_Ici.mpr hr),
            ite_eq_right hxyr, mul_zero]
        · rw [ite_eq_right hr, zero_mul, ite_eq_right (fun hm => hr (mem_Ici.mp hm))]
        · rw [ite_eq_right hr, zero_mul, ite_eq_right (fun hm => hr (mem_Ici.mp hm))]
      rw [hind, integral_indicator measurableSet_Ici,
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      dsimp only
      by_cases hxyr : 0 ≤ x - r ∧ 0 ≤ y - r
      · rw [ite_eq_left hxyr, ite_eq_left hxyr, hG2d_shift r (x - r) (y - r)]
      · rw [ite_eq_right hxyr, ite_eq_right hxyr]
  -- IsPolyBounded2D for all 4 lines
  have hL1_pb : IsPolyBounded2D (probe2Line1C eu ev dv) :=
    isPolyBounded2D_add
      (isPolyBounded2D_add (isPolyBounded2D_conv1Dx hev hD1b)
        (isPolyBounded2D_conv1Dy hev hD1b))
      (isPolyBounded2D_conv2D (isPolyBounded2D_sumArg2D hdv) hD1b)
  have hH2d_pb : IsPolyBounded2D (probe2H2dC eu du ev dv) :=
    isPolyBounded2D_add
      (isPolyBounded2D_add
        (isPolyBounded2D_const_mul (-((1 / 2 : ℝ) : ℂ))
          (isPolyBounded2D_add (isPolyBounded2D_tensor2D hev hdu)
            (isPolyBounded2D_tensor2D hdv heu)))
        (isPolyBounded2D_const_mul ((1 / 4 : ℝ) : ℂ)
          (isPolyBounded2D_sub
            (isPolyBounded2D_conv1Dx hdu (isPolyBounded2D_sumArg2D hdv))
            (isPolyBounded2D_conv1Dx hdv (isPolyBounded2D_sumArg2D hdu)))))
      (isPolyBounded2D_const_mul ((1 / 4 : ℝ) : ℂ)
        (isPolyBounded2D_sub
          (isPolyBounded2D_conv1Dy hdv (isPolyBounded2D_sumArg2D hdu))
          (isPolyBounded2D_conv1Dy hdu (isPolyBounded2D_sumArg2D hdv))))
  have hG2d_pb : IsPolyBounded2D (probe2G2dC eu du ev dv) :=
    isPolyBounded2D_add
      (isPolyBounded2D_add
        (isPolyBounded2D_add (isPolyBounded2D_tensor2D hev heu)
          (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
            (isPolyBounded2D_conv1Dx hev (isPolyBounded2D_sumArg2D hdu))))
        (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
          (isPolyBounded2D_conv1Dy heu (isPolyBounded2D_sumArg2D hdv))))
      (isPolyBounded2D_const_mul ((1 / 4 : ℝ) : ℂ)
        (isPolyBounded2D_conv2D (isPolyBounded2D_sumArg2D hdu)
          (isPolyBounded2D_sumArg2D hdv)))
  have hL2_pb : IsPolyBounded2D (probe2Line2C du dv) := by
    rw [hL2_eq]
    exact isPolyBounded2D_const_mul (-((1 / 4 : ℝ) : ℂ))
      (isPolyBounded2D_sub
        (isPolyBounded2D_add
          (isPolyBounded2D_diagPush1 hd2 (isPolyBounded1D_conv1D hdu hdv))
          (isPolyBounded2D_diagPush2Strict hd2 (isPolyBounded1D_conv1D hdu hdv)))
        (isPolyBounded2D_convDiag hd2
          (isPolyBounded2D_add (isPolyBounded2D_tensor2D hdu hdv)
            (isPolyBounded2D_tensor2D hdv hdu))))
  have hL3_pb : IsPolyBounded2D (probe2Line3C eu du ev dv) := by
    rw [hL3_eq]
    exact isPolyBounded2D_add
      (isPolyBounded2D_add
        (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
          (isPolyBounded2D_diagPush1 hd3 (isPolyBounded1D_conv1D hdu hev)))
        (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
          (isPolyBounded2D_diagPush2Strict hd3 (isPolyBounded1D_conv1D heu hdv))))
      (isPolyBounded2D_convDiag hd3 hH2d_pb)
  have hL4_pb : IsPolyBounded2D (probe2Line4C eu du ev dv) := by
    rw [hL4_eq]
    exact isPolyBounded2D_sub
      (isPolyBounded2D_const_mul (1 / wp) hG2d_pb)
      (isPolyBounded2D_convDiag hewp hG2d_pb)
  -- Evaluate laplace2D of probe2KernelC line by line
  have hker_eq : probe2KernelC eu du ev dv = fun x y =>
      ((probe2Line1C eu ev dv x y + probe2Line2C du dv x y) +
        probe2Line3C eu du ev dv x y) + probe2Line4C eu du ev dv x y := rfl
  refine ⟨isPolyBounded2D_add (isPolyBounded2D_add (isPolyBounded2D_add hL1_pb hL2_pb) hL3_pb) hL4_pb, ?_⟩
  rw [hker_eq,
    laplace2D_add (isPolyBounded2D_add (isPolyBounded2D_add hL1_pb hL2_pb) hL3_pb) hL4_pb hs ht,
    laplace2D_add (isPolyBounded2D_add hL1_pb hL2_pb) hL3_pb hs ht,
    laplace2D_add hL1_pb hL2_pb hs ht]
  -- Positivity & nonvanishing of all denominators
  have hS : 0 < (s + t).re := by simp [add_re]; linarith only [hs, ht]
  have hsu : 0 < (s + u).re := by simp [add_re]; linarith only [hs, hu]
  have htu : 0 < (t + u).re := by simp [add_re]; linarith only [ht, hu]
  have hsv : 0 < (s + v).re := by simp [add_re]; linarith only [hs, hv]
  have htv : 0 < (t + v).re := by simp [add_re]; linarith only [ht, hv]
  have hSwp : 0 < ((s + t) + wp).re := by rw [add_re]; exact add_pos hS hwp
  have hwpS_ne : (u + v) + (s + t) ≠ 0 := by
    have hre : 0 < ((u + v) + (s + t)).re := by
      simp only [add_re]; linarith only [hs, ht, hu, hv]
    intro h0; rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
  have hSwp_ne : (s + t) + wp ≠ 0 := fun h0 => by rw [h0, zero_re] at hSwp; exact lt_irrefl 0 hSwp
  have hS_ne : s + t ≠ 0 := fun h0 => by rw [h0, zero_re] at hS; exact lt_irrefl 0 hS
  have hsu_ne : s + u ≠ 0 := fun h0 => by rw [h0, zero_re] at hsu; exact lt_irrefl 0 hsu
  have htu_ne : t + u ≠ 0 := fun h0 => by rw [h0, zero_re] at htu; exact lt_irrefl 0 htu
  have hsv_ne : s + v ≠ 0 := fun h0 => by rw [h0, zero_re] at hsv; exact lt_irrefl 0 hsv
  have htv_ne : t + v ≠ 0 := fun h0 => by rw [h0, zero_re] at htv; exact lt_irrefl 0 htv
  -- 1D Laplace transforms of eu, du, ev, dv, d2, d3, ewp
  have hL1_const_mul : ∀ (c : ℂ) (f : ℝ → ℂ) (z : ℂ),
      laplace1D (fun x => c * f x) z = c * laplace1D f z := by
    intro c f z
    unfold laplace1D
    have hpt : ∀ x : ℝ,
        (if 0 ≤ x then Complex.exp (-(x : ℂ) * z) * (c * f x) else 0) =
        c * (if 0 ≤ x then Complex.exp (-(x : ℂ) * z) * f x else 0) := by
      intro x; by_cases hx : 0 ≤ x
      · rw [ite_eq_left hx, ite_eq_left hx]; ring
      · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
    simp_rw [hpt, integral_const_mul]
  have hL1_sub : ∀ {f g : ℝ → ℂ}, IsPolyBounded1D f → IsPolyBounded1D g →
      ∀ {z : ℂ}, 0 < z.re → laplace1D (fun x => f x - g x) z = laplace1D f z - laplace1D g z := by
    intro f g hf hg z hz
    unfold laplace1D
    have hpt : ∀ x : ℝ,
        (if 0 ≤ x then Complex.exp (-(x : ℂ) * z) * (f x - g x) else 0) =
        (if 0 ≤ x then Complex.exp (-(x : ℂ) * z) * f x else 0) -
          (if 0 ≤ x then Complex.exp (-(x : ℂ) * z) * g x else 0) := by
      intro x; by_cases hx : 0 ≤ x
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, mul_sub]
      · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, sub_zero]
    simp_rw [hpt]
    exact integral_sub (integrable_laplace1D_integrand hf hz) (integrable_laplace1D_integrand hg hz)
  have h_eu_s : laplace1D eu s = 1 / (s + u) := laplace1D_exp hsu
  have h_eu_t : laplace1D eu t = 1 / (t + u) := laplace1D_exp htu
  have h_ev_s : laplace1D ev s = 1 / (s + v) := laplace1D_exp hsv
  have h_ev_t : laplace1D ev t = 1 / (t + v) := laplace1D_exp htv
  have h_du_s : laplace1D du s = -u / (s + u) := by
    dsimp [du]; rw [hL1_const_mul, h_eu_s]; ring
  have h_du_t : laplace1D du t = -u / (t + u) := by
    dsimp [du]; rw [hL1_const_mul, h_eu_t]; ring
  have h_dv_s : laplace1D dv s = -v / (s + v) := by
    dsimp [dv]; rw [hL1_const_mul, h_ev_s]; ring
  have h_dv_t : laplace1D dv t = -v / (t + v) := by
    dsimp [dv]; rw [hL1_const_mul, h_ev_t]; ring
  have h_ewp_S : laplace1D ewp (s + t) = 1 / ((s + t) + wp) := laplace1D_exp hSwp
  have h_d3_S : laplace1D d3 (s + t) = 1 / (wp * ((s + t) + wp)) := by
    dsimp [d3]; rw [hL1_const_mul, h_ewp_S]; field_simp [hwp_ne, hSwp_ne]
  have h_d2_S : laplace1D d2 (s + t) = 1 / ((s + t) * wp * ((s + t) + wp)) := by
    dsimp [d2]
    rw [hL1_const_mul, hL1_sub hc1 hewp hS, laplace1D_const_one hS, h_ewp_S]
    field_simp [hwp_ne, hS_ne, hSwp_ne]
    ring
  have h_sum_du : laplace2D (sumArg2D du) s t = -u / ((s + u) * (t + u)) :=
    laplace2D_sumArg2D_exp (-u) hsu htu
  have h_sum_dv : laplace2D (sumArg2D dv) s t = -v / ((s + v) * (t + v)) :=
    laplace2D_sumArg2D_exp (-v) hsv htv
  have h_D1b : laplace2D (probe1KernelC eu) s t = (s + t + u) / ((s + t) * (s + u) * (t + u)) :=
    laplace2D_probe1_exp hs ht hu.le
  -- Unfold each of the 4 line transforms
  have h_val1 : laplace2D (probe2Line1C eu ev dv) s t =
      (1 / (s + v) + 1 / (t + v) + (-v / ((s + v) * (t + v)))) *
        ((s + t + u) / ((s + t) * (s + u) * (t + u))) := by
    unfold probe2Line1C
    rw [laplace2D_add (isPolyBounded2D_add (isPolyBounded2D_conv1Dx hev hD1b)
          (isPolyBounded2D_conv1Dy hev hD1b))
          (isPolyBounded2D_conv2D (isPolyBounded2D_sumArg2D hdv) hD1b) hs ht,
      laplace2D_add (isPolyBounded2D_conv1Dx hev hD1b) (isPolyBounded2D_conv1Dy hev hD1b) hs ht,
      laplace2D_conv1Dx hev hD1b hs ht, laplace2D_conv1Dy hev hD1b hs ht,
      laplace2D_conv2D (isPolyBounded2D_sumArg2D hdv) hD1b hs ht,
      h_ev_s, h_ev_t, h_sum_dv, h_D1b]
    ring
  have h_val2 : laplace2D (probe2Line2C du dv) s t =
      -((1 / 4 : ℝ) : ℂ) *
        ((1 / ((s + t) * wp * ((s + t) + wp))) *
          ((-u / (s + u)) * (-v / (s + v)) + (-u / (t + u)) * (-v / (t + v)) -
            ((-u / (s + u)) * (-v / (t + v)) + (-v / (s + v)) * (-u / (t + u))))) := by
    rw [hL2_eq, laplace2D_const_mul,
      laplace2D_sub
        (isPolyBounded2D_add
          (isPolyBounded2D_diagPush1 hd2 (isPolyBounded1D_conv1D hdu hdv))
          (isPolyBounded2D_diagPush2Strict hd2 (isPolyBounded1D_conv1D hdu hdv)))
        (isPolyBounded2D_convDiag hd2
          (isPolyBounded2D_add (isPolyBounded2D_tensor2D hdu hdv)
            (isPolyBounded2D_tensor2D hdv hdu))) hs ht,
      laplace2D_add
        (isPolyBounded2D_diagPush1 hd2 (isPolyBounded1D_conv1D hdu hdv))
        (isPolyBounded2D_diagPush2Strict hd2 (isPolyBounded1D_conv1D hdu hdv)) hs ht,
      laplace2D_diagPush1 hd2 (isPolyBounded1D_conv1D hdu hdv) hs ht,
      laplace2D_diagPush2Strict,
      laplace2D_convDiag hd2
        (isPolyBounded2D_add (isPolyBounded2D_tensor2D hdu hdv)
          (isPolyBounded2D_tensor2D hdv hdu)) hs ht,
      laplace2D_add (isPolyBounded2D_tensor2D hdu hdv) (isPolyBounded2D_tensor2D hdv hdu) hs ht,
      laplace2D_tensor2D, laplace2D_tensor2D,
      laplace1D_conv1D hdu hdv hs, laplace1D_conv1D hdu hdv ht,
      h_d2_S, h_du_s, h_du_t, h_dv_s, h_dv_t]
    ring
  have h_val_H2d : laplace2D (probe2H2dC eu du ev dv) s t =
      -((1 / 2 : ℝ) : ℂ) * ((1 / (s + v)) * (-u / (t + u)) + (-v / (s + v)) * (1 / (t + u))) +
        ((1 / 4 : ℝ) : ℂ) *
          ((-u / (s + u)) * (-v / ((s + v) * (t + v))) -
            (-v / (s + v)) * (-u / ((s + u) * (t + u)))) +
        ((1 / 4 : ℝ) : ℂ) *
          ((-v / (t + v)) * (-u / ((s + u) * (t + u))) -
            (-u / (t + u)) * (-v / ((s + v) * (t + v)))) := by
    unfold probe2H2dC
    rw [laplace2D_add
          (isPolyBounded2D_add
            (isPolyBounded2D_const_mul (-((1 / 2 : ℝ) : ℂ))
              (isPolyBounded2D_add (isPolyBounded2D_tensor2D hev hdu)
                (isPolyBounded2D_tensor2D hdv heu)))
            (isPolyBounded2D_const_mul ((1 / 4 : ℝ) : ℂ)
              (isPolyBounded2D_sub
                (isPolyBounded2D_conv1Dx hdu (isPolyBounded2D_sumArg2D hdv))
                (isPolyBounded2D_conv1Dx hdv (isPolyBounded2D_sumArg2D hdu)))))
          (isPolyBounded2D_const_mul ((1 / 4 : ℝ) : ℂ)
            (isPolyBounded2D_sub
              (isPolyBounded2D_conv1Dy hdv (isPolyBounded2D_sumArg2D hdu))
              (isPolyBounded2D_conv1Dy hdu (isPolyBounded2D_sumArg2D hdv)))) hs ht,
      laplace2D_add
        (isPolyBounded2D_const_mul (-((1 / 2 : ℝ) : ℂ))
          (isPolyBounded2D_add (isPolyBounded2D_tensor2D hev hdu)
            (isPolyBounded2D_tensor2D hdv heu)))
        (isPolyBounded2D_const_mul ((1 / 4 : ℝ) : ℂ)
          (isPolyBounded2D_sub
            (isPolyBounded2D_conv1Dx hdu (isPolyBounded2D_sumArg2D hdv))
            (isPolyBounded2D_conv1Dx hdv (isPolyBounded2D_sumArg2D hdu)))) hs ht,
      laplace2D_const_mul, laplace2D_const_mul, laplace2D_const_mul,
      laplace2D_add (isPolyBounded2D_tensor2D hev hdu) (isPolyBounded2D_tensor2D hdv heu) hs ht,
      laplace2D_sub (isPolyBounded2D_conv1Dx hdu (isPolyBounded2D_sumArg2D hdv))
        (isPolyBounded2D_conv1Dx hdv (isPolyBounded2D_sumArg2D hdu)) hs ht,
      laplace2D_sub (isPolyBounded2D_conv1Dy hdv (isPolyBounded2D_sumArg2D hdu))
        (isPolyBounded2D_conv1Dy hdu (isPolyBounded2D_sumArg2D hdv)) hs ht,
      laplace2D_tensor2D, laplace2D_tensor2D,
      laplace2D_conv1Dx hdu (isPolyBounded2D_sumArg2D hdv) hs ht,
      laplace2D_conv1Dx hdv (isPolyBounded2D_sumArg2D hdu) hs ht,
      laplace2D_conv1Dy hdv (isPolyBounded2D_sumArg2D hdu) hs ht,
      laplace2D_conv1Dy hdu (isPolyBounded2D_sumArg2D hdv) hs ht,
      h_eu_t, h_ev_s, h_du_s, h_du_t, h_dv_s, h_dv_t, h_sum_du, h_sum_dv]
  have h_val3 : laplace2D (probe2Line3C eu du ev dv) s t =
      (1 / (wp * ((s + t) + wp))) *
        (((1 / 2 : ℝ) : ℂ) * ((-u / (s + u)) * (1 / (s + v))) +
          ((1 / 2 : ℝ) : ℂ) * ((1 / (t + u)) * (-v / (t + v))) +
          laplace2D (probe2H2dC eu du ev dv) s t) := by
    rw [hL3_eq,
      laplace2D_add
        (isPolyBounded2D_add
          (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
            (isPolyBounded2D_diagPush1 hd3 (isPolyBounded1D_conv1D hdu hev)))
          (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
            (isPolyBounded2D_diagPush2Strict hd3 (isPolyBounded1D_conv1D heu hdv))))
        (isPolyBounded2D_convDiag hd3 hH2d_pb) hs ht,
      laplace2D_add
        (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
          (isPolyBounded2D_diagPush1 hd3 (isPolyBounded1D_conv1D hdu hev)))
        (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
          (isPolyBounded2D_diagPush2Strict hd3 (isPolyBounded1D_conv1D heu hdv))) hs ht,
      laplace2D_const_mul, laplace2D_const_mul,
      laplace2D_diagPush1 hd3 (isPolyBounded1D_conv1D hdu hev) hs ht,
      laplace2D_diagPush2Strict,
      laplace2D_convDiag hd3 hH2d_pb hs ht,
      laplace1D_conv1D hdu hev hs, laplace1D_conv1D heu hdv ht,
      h_d3_S, h_du_s, h_ev_s, h_eu_t, h_dv_t]
    ring
  have h_val_G2d : laplace2D (probe2G2dC eu du ev dv) s t =
      (1 / (s + v)) * (1 / (t + u)) +
        ((1 / 2 : ℝ) : ℂ) * ((1 / (s + v)) * (-u / ((s + u) * (t + u)))) +
        ((1 / 2 : ℝ) : ℂ) * ((1 / (t + u)) * (-v / ((s + v) * (t + v)))) +
        ((1 / 4 : ℝ) : ℂ) * ((-u / ((s + u) * (t + u))) * (-v / ((s + v) * (t + v)))) := by
    unfold probe2G2dC
    rw [laplace2D_add
          (isPolyBounded2D_add
            (isPolyBounded2D_add (isPolyBounded2D_tensor2D hev heu)
              (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
                (isPolyBounded2D_conv1Dx hev (isPolyBounded2D_sumArg2D hdu))))
            (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
              (isPolyBounded2D_conv1Dy heu (isPolyBounded2D_sumArg2D hdv))))
          (isPolyBounded2D_const_mul ((1 / 4 : ℝ) : ℂ)
            (isPolyBounded2D_conv2D (isPolyBounded2D_sumArg2D hdu)
              (isPolyBounded2D_sumArg2D hdv))) hs ht,
      laplace2D_add
        (isPolyBounded2D_add (isPolyBounded2D_tensor2D hev heu)
          (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
            (isPolyBounded2D_conv1Dx hev (isPolyBounded2D_sumArg2D hdu))))
        (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
          (isPolyBounded2D_conv1Dy heu (isPolyBounded2D_sumArg2D hdv))) hs ht,
      laplace2D_add (isPolyBounded2D_tensor2D hev heu)
        (isPolyBounded2D_const_mul ((1 / 2 : ℝ) : ℂ)
          (isPolyBounded2D_conv1Dx hev (isPolyBounded2D_sumArg2D hdu))) hs ht,
      laplace2D_const_mul, laplace2D_const_mul, laplace2D_const_mul,
      laplace2D_tensor2D,
      laplace2D_conv1Dx hev (isPolyBounded2D_sumArg2D hdu) hs ht,
      laplace2D_conv1Dy heu (isPolyBounded2D_sumArg2D hdv) hs ht,
      laplace2D_conv2D (isPolyBounded2D_sumArg2D hdu) (isPolyBounded2D_sumArg2D hdv) hs ht,
      h_ev_s, h_eu_t, h_sum_du, h_sum_dv]
  have h_val4 : laplace2D (probe2Line4C eu du ev dv) s t =
      (1 / wp - 1 / ((s + t) + wp)) * laplace2D (probe2G2dC eu du ev dv) s t := by
    rw [hL4_eq,
      laplace2D_sub (isPolyBounded2D_const_mul (1 / wp) hG2d_pb)
        (isPolyBounded2D_convDiag hewp hG2d_pb) hs ht,
      laplace2D_const_mul, laplace2D_convDiag hewp hG2d_pb hs ht, h_ewp_S]
    ring
  rw [h_val1, h_val2, h_val3, h_val4, h_val_H2d, h_val_G2d]
  dsimp [wp] at hwp_ne hSwp_ne ⊢
  have hSwp_ne' : s + t + (u + v) ≠ 0 := hSwp_ne
  push_cast
  field_simp [hS_ne, hsu_ne, htu_ne, hsv_ne, htv_ne, hwp_ne, hwpS_ne, hSwp_ne']
  ring


/-! ### Double Bromwich Superposition `probe2Density_bromwich` and 2D Laplace Identities -/

lemma im_integral_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf_im : ∀ a : α, (f a).im = 0) :
    (∫ a : α, f a ∂μ).im = 0 := by
  by_cases hf : Integrable f μ
  · have hcomm := Complex.imCLM.integral_comp_comm hf
    change ∫ a : α, (f a).im ∂μ = (∫ a : α, f a ∂μ).im at hcomm
    rw [← hcomm]
    simp_rw [hf_im, integral_zero]
  · rw [integral_undef hf, zero_im]

lemma ofReal_re_eq_self_of_im_zero {z : ℂ} (hz : z.im = 0) :
    ((z.re : ℝ) : ℂ) = z :=
  Complex.ext rfl (by simpa using hz.symm)

lemma integral_prod_mul {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    (∫ p : ℝ × ℝ, f₁ p.1 * f₂ p.2 ∂(volume.prod volume)) =
      (∫ τ₁ : ℝ, f₁ τ₁) * (∫ τ₂ : ℝ, f₂ τ₂) := by
  rw [integral_prod _ (hf₁.mul_prod hf₂)]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]

/-- Modular dominated double-Bromwich representation certificate. -/
structure HasBromwich2 (Φ : ℝ × ℝ → ℝ) (c2π : ℂ)
    (K : (ℝ × ℝ) → ℂ) (val : ℂ) (B : ℝ) : Prop where
  measurable : Measurable K
  bound_nonneg : 0 ≤ B
  norm_le : ∀ p : ℝ × ℝ, ‖K p‖ ≤ B * Φ p
  integral_eq : c2π * (∫ p : ℝ × ℝ, K p ∂(volume.prod volume)) = val

namespace HasBromwich2

lemma integrable {Φ : ℝ × ℝ → ℝ} {c2π : ℂ} {K : (ℝ × ℝ) → ℂ} {val : ℂ} {B : ℝ}
    (h : HasBromwich2 Φ c2π K val B) (hΦ : Integrable Φ (volume.prod volume)) :
    Integrable K (volume.prod volume) :=
  (hΦ.const_mul B).mono' h.measurable.aestronglyMeasurable (Eventually.of_forall h.norm_le)

lemma zero (Φ : ℝ × ℝ → ℝ) (c2π : ℂ) :
    HasBromwich2 Φ c2π (fun _ => 0) 0 0 :=
  ⟨measurable_const, le_rfl, fun _ => by simp, by simp⟩

lemma add {Φ : ℝ × ℝ → ℝ} {c2π : ℂ} {K₁ K₂ : (ℝ × ℝ) → ℂ} {v₁ v₂ : ℂ} {B₁ B₂ : ℝ}
    (h₁ : HasBromwich2 Φ c2π K₁ v₁ B₁) (h₂ : HasBromwich2 Φ c2π K₂ v₂ B₂)
    (hΦ : Integrable Φ (volume.prod volume)) :
    HasBromwich2 Φ c2π (fun p => K₁ p + K₂ p) (v₁ + v₂) (B₁ + B₂) where
  measurable := h₁.measurable.add h₂.measurable
  bound_nonneg := add_nonneg h₁.bound_nonneg h₂.bound_nonneg
  norm_le p := by
    refine (norm_add_le _ _).trans ?_
    calc ‖K₁ p‖ + ‖K₂ p‖ ≤ B₁ * Φ p + B₂ * Φ p := add_le_add (h₁.norm_le p) (h₂.norm_le p)
      _ = (B₁ + B₂) * Φ p := by ring
  integral_eq := by
    rw [integral_add (h₁.integrable hΦ) (h₂.integrable hΦ), mul_add,
      h₁.integral_eq, h₂.integral_eq]

lemma const_mul (c : ℂ) {Φ : ℝ × ℝ → ℝ} {c2π : ℂ} {K : (ℝ × ℝ) → ℂ} {v : ℂ} {B : ℝ}
    (h : HasBromwich2 Φ c2π K v B) :
    HasBromwich2 Φ c2π (fun p => c * K p) (c * v) (‖c‖ * B) where
  measurable := measurable_const.mul h.measurable
  bound_nonneg := mul_nonneg (norm_nonneg c) h.bound_nonneg
  norm_le p := by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_le p) (norm_nonneg c)
  integral_eq := by
    rw [integral_const_mul, ← mul_assoc, mul_comm c2π c, mul_assoc, h.integral_eq]

lemma sub {Φ : ℝ × ℝ → ℝ} {c2π : ℂ} {K₁ K₂ : (ℝ × ℝ) → ℂ} {v₁ v₂ : ℂ} {B₁ B₂ : ℝ}
    (h₁ : HasBromwich2 Φ c2π K₁ v₁ B₁) (h₂ : HasBromwich2 Φ c2π K₂ v₂ B₂)
    (hΦ : Integrable Φ (volume.prod volume)) :
    HasBromwich2 Φ c2π (fun p => K₁ p - K₂ p) (v₁ - v₂) (B₁ + B₂) := by
  have hneg := h₂.const_mul (-1 : ℂ)
  rw [norm_neg, norm_one, one_mul] at hneg
  have hsum := h₁.add hneg hΦ
  refine ⟨?_, hsum.bound_nonneg, ?_, ?_⟩
  · have heq : (fun p => K₁ p - K₂ p) = fun p => K₁ p + (-1 : ℂ) * K₂ p := by ext p; ring
    rw [heq]; exact hsum.measurable
  · intro p
    have heq : K₁ p - K₂ p = K₁ p + (-1 : ℂ) * K₂ p := by ring
    rw [heq]; exact hsum.norm_le p
  · have heq : (fun p => K₁ p - K₂ p) = fun p => K₁ p + (-1 : ℂ) * K₂ p := by ext p; ring
    rw [heq, hsum.integral_eq]; ring

lemma ite_prop {Φ : ℝ × ℝ → ℝ} (hΦ_nn : ∀ p, 0 ≤ Φ p) {c2π : ℂ}
    (P : Prop) [Decidable P] {K : (ℝ × ℝ) → ℂ} {v : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : P → HasBromwich2 Φ c2π K v B) :
    HasBromwich2 Φ c2π (fun p => if P then K p else 0) (if P then v else 0) B := by
  by_cases hP : P
  · simpa [hP] using h hP
  · refine ⟨by simp [hP],
      hB, fun p => ?_, by simp [hP]⟩
    simp only [hP, ↓reduceIte, norm_zero]
    exact mul_nonneg hB (hΦ_nn p)

lemma integral_Icc {Φ : ℝ × ℝ → ℝ} (hΦ : Integrable Φ (volume.prod volume))
    (hΦ_nn : ∀ p, 0 ≤ Φ p) {c2π : ℂ}
    {K : (ℝ × ℝ) → ℝ → ℂ} (hK_m : Measurable (Function.uncurry K))
    {val : ℝ → ℂ} (X B : ℝ) (hX : 0 ≤ X) (hB : 0 ≤ B)
    (hsupp : ∀ a : ℝ, ¬ (0 ≤ a ∧ a ≤ X) → (∀ p, K p a = 0) ∧ val a = 0)
    (hmem : ∀ a : ℝ, 0 ≤ a → a ≤ X → HasBromwich2 Φ c2π (fun p => K p a) (val a) B) :
    HasBromwich2 Φ c2π (fun p => ∫ a : ℝ, K p a) (∫ a : ℝ, val a) (X * B) where
  measurable := hK_m.stronglyMeasurable.integral_prod_right'.measurable
  bound_nonneg := mul_nonneg hX hB
  norm_le p := by
    have hfa_m : Measurable (fun a : ℝ => K p a) :=
      hK_m.comp (measurable_const.prodMk measurable_id)
    have hle := norm_integral_le_of_support_Icc hfa_m X (B * Φ p) hX
      (mul_nonneg hB (hΦ_nn p))
      (fun a ha => (hsupp a ha).1 p)
      (fun a ha0 haX => (hmem a ha0 haX).norm_le p)
    linarith only [hle]
  integral_eq := by
    let dom_a : ℝ → ℝ := (Icc (0 : ℝ) X).indicator (fun _ => B)
    have hdom_a : Integrable dom_a volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (continuousOn_const : ContinuousOn (fun _ : ℝ => B) (Icc 0 X)).integrableOn_Icc
    have hjoint : Integrable (Function.uncurry K) ((volume.prod volume).prod volume) := by
      refine (hΦ.mul_prod hdom_a).mono' hK_m.aestronglyMeasurable
        (Eventually.of_forall fun ⟨p, a⟩ => ?_)
      dsimp [Function.uncurry, dom_a]
      by_cases ha : 0 ≤ a ∧ a ≤ X
      · rw [Set.indicator_of_mem (mem_Icc.mpr ha), mul_comm (Φ p) B]
        exact (hmem a ha.1 ha.2).norm_le p
      · rw [Set.indicator_of_notMem (fun hm => ha (mem_Icc.mp hm)), mul_zero,
          (hsupp a ha).1 p, norm_zero]
    rw [integral_integral_swap (μ := volume.prod volume) (ν := volume) hjoint,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases ha : 0 ≤ a ∧ a ≤ X
    · exact (hmem a ha.1 ha.2).integral_eq
    · rcases hsupp a ha with ⟨hK0, hv0⟩
      simp_rw [hK0]
      rw [integral_zero, mul_zero, hv0]

lemma integral_Ioi {Φ : ℝ × ℝ → ℝ} (hΦ : Integrable Φ (volume.prod volume))
    (_hΦ_nn : ∀ p, 0 ≤ Φ p) {c2π : ℂ}
    {K : (ℝ × ℝ) → ℝ → ℂ} (hK_m : Measurable (Function.uncurry K))
    {val : ℝ → ℂ} {ψ : ℝ → ℝ} (_hψ_m : Measurable ψ)
    (hψ_nn : ∀ r : ℝ, 0 < r → 0 ≤ ψ r)
    (hψ_int : IntegrableOn ψ (Ioi (0 : ℝ)) volume)
    (hmem : ∀ r : ℝ, 0 < r → HasBromwich2 Φ c2π (fun p => K p r) (val r) (ψ r)) :
    HasBromwich2 Φ c2π
      (fun p => ∫ r : ℝ in Ioi (0 : ℝ), K p r)
      (∫ r : ℝ in Ioi (0 : ℝ), val r)
      (∫ r : ℝ in Ioi (0 : ℝ), ψ r) where
  measurable := by
    have h1 : Measurable (Function.uncurry fun (p : ℝ × ℝ) (r : ℝ) =>
        (Ioi (0 : ℝ)).indicator (K p) r) :=
      Measurable.ite (measurableSet_Ioi.preimage measurable_snd) hK_m measurable_const
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have heq : (fun p : ℝ × ℝ => ∫ r : ℝ in Ioi (0 : ℝ), K p r) =
        fun p : ℝ × ℝ => ∫ r : ℝ, (Ioi (0 : ℝ)).indicator (K p) r := by
      ext p; exact (integral_indicator (μ := volume) measurableSet_Ioi).symm
    rwa [heq]
  bound_nonneg := setIntegral_nonneg measurableSet_Ioi hψ_nn
  norm_le p := by
    let dom_r : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun r => ψ r * Φ p)
    have hψ_full : Integrable ((Ioi (0 : ℝ)).indicator ψ) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hψ_int
    have hdom_r : Integrable dom_r volume := by
      have heq : dom_r = fun r => ((Ioi (0 : ℝ)).indicator ψ r) * Φ p := by
        ext r; dsimp [dom_r, Set.indicator]; by_cases hr : r ∈ Ioi (0 : ℝ) <;> simp [hr]
      rw [heq]; exact hψ_full.mul_const (Φ p)
    have hKr_m : Measurable (fun r : ℝ => (Ioi (0 : ℝ)).indicator (K p) r) :=
      Measurable.ite measurableSet_Ioi
        (hK_m.comp (measurable_const.prodMk measurable_id)) measurable_const
    have hpt : ∀ r : ℝ, ‖(Ioi (0 : ℝ)).indicator (K p) r‖ ≤ dom_r r := by
      intro r; dsimp [dom_r, Set.indicator]
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · rw [ite_eq_left hr, ite_eq_left hr]
        exact (hmem r (mem_Ioi.mp hr)).norm_le p
      · rw [ite_eq_right hr, ite_eq_right hr, norm_zero]
    have hKr_int : Integrable (fun r : ℝ => (Ioi (0 : ℝ)).indicator (K p) r) volume :=
      hdom_r.mono' hKr_m.aestronglyMeasurable (Eventually.of_forall hpt)
    rw [← integral_indicator measurableSet_Ioi]
    calc ‖∫ r : ℝ, (Ioi (0 : ℝ)).indicator (K p) r‖
        ≤ ∫ r : ℝ, ‖(Ioi (0 : ℝ)).indicator (K p) r‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r : ℝ, dom_r r := integral_mono hKr_int.norm hdom_r hpt
      _ = (∫ r : ℝ in Ioi (0 : ℝ), ψ r) * Φ p := by
          have heq : dom_r = fun r => ((Ioi (0 : ℝ)).indicator ψ r) * Φ p := by
            ext r; dsimp [dom_r, Set.indicator]; by_cases hr : r ∈ Ioi (0 : ℝ) <;> simp [hr]
          rw [heq, integral_mul_const, integral_indicator measurableSet_Ioi]
  integral_eq := by
    let ψ_full : ℝ → ℝ := (Ioi (0 : ℝ)).indicator ψ
    have hψ_full : Integrable ψ_full volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hψ_int
    let K_ind : (ℝ × ℝ) → ℝ → ℂ := fun p r => (Ioi (0 : ℝ)).indicator (K p) r
    have hKi_m : Measurable (Function.uncurry K_ind) :=
      Measurable.ite (measurableSet_Ioi.preimage measurable_snd) hK_m measurable_const
    have hjoint : Integrable (Function.uncurry K_ind) ((volume.prod volume).prod volume) := by
      refine (hΦ.mul_prod hψ_full).mono' hKi_m.aestronglyMeasurable
        (Eventually.of_forall fun ⟨p, r⟩ => ?_)
      dsimp [Function.uncurry, K_ind, ψ_full, Set.indicator]
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · rw [ite_eq_left hr, ite_eq_left hr, mul_comm (Φ p) (ψ r)]
        exact (hmem r (mem_Ioi.mp hr)).norm_le p
      · rw [ite_eq_right hr, ite_eq_right hr, mul_zero, norm_zero]
    have hL : (fun p : ℝ × ℝ => ∫ r : ℝ in Ioi (0 : ℝ), K p r) =
        fun p : ℝ × ℝ => ∫ r : ℝ, K_ind p r := by
      ext p; exact (integral_indicator (μ := volume) measurableSet_Ioi).symm
    rw [hL, integral_integral_swap (μ := volume.prod volume) (ν := volume) hjoint,
      ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp [K_ind, Set.indicator]
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · simp only [hr, ↓reduceIte]
      exact (hmem r (mem_Ioi.mp hr)).integral_eq
    · simp only [hr, ↓reduceIte, integral_zero, mul_zero]

end HasBromwich2

/-- Real 2-probe 2D density on `[0, ∞)²` for a pair of `SmoothTruncProbe`s `(P1, P2)`. -/
noncomputable def probe2Density (P1 P2 : SmoothTruncProbe) (ξ η : ℝ) : ℝ :=
  if 0 ≤ ξ ∧ 0 ≤ η then
    (probe2KernelC
      (fun l => ((P1.band l : ℝ) : ℂ))
      (fun l => ((P1.bandDeriv l : ℝ) : ℂ))
      (fun l => ((P2.band l : ℝ) : ℂ))
      (fun l => ((P2.bandDeriv l : ℝ) : ℂ)) ξ η).re
  else 0

lemma probe2KernelC_ofReal_im_zero (b bp e ep : ℝ → ℝ) (ξ η : ℝ) :
    (probe2KernelC
      (fun l => ((b l : ℝ) : ℂ))
      (fun l => ((bp l : ℝ) : ℂ))
      (fun l => ((e l : ℝ) : ℂ))
      (fun l => ((ep l : ℝ) : ℂ)) ξ η).im = 0 := by
  have him_add : ∀ z w : ℂ, z.im = 0 → w.im = 0 → (z + w).im = 0 := by
    intro z w hz hw; rw [add_im, hz, hw, add_zero]
  have him_sub : ∀ z w : ℂ, z.im = 0 → w.im = 0 → (z - w).im = 0 := by
    intro z w hz hw; rw [sub_im, hz, hw, sub_zero]
  have him_mul : ∀ z w : ℂ, z.im = 0 → w.im = 0 → (z * w).im = 0 := by
    intro z w hz hw; rw [mul_im, hz, hw, mul_zero, zero_mul, add_zero]
  have him_neg : ∀ z : ℂ, z.im = 0 → (-z).im = 0 := by
    intro z hz; rw [neg_im, hz, neg_zero]
  have him_ite : ∀ (P : Prop) [Decidable P] (z : ℂ), z.im = 0 → (if P then z else 0).im = 0 := by
    intro P _ z hz; by_cases hP : P
    · rw [ite_eq_left hP]; exact hz
    · rw [ite_eq_right hP]; exact zero_im
  have h_sh : ∀ (u : ℝ → ℝ) (r l : ℝ), (shift1D (fun t => ((u t : ℝ) : ℂ)) r l).im = 0 :=
    fun u r l => ofReal_im (u (r + l))
  have h_conv1D : ∀ (u v : ℝ → ℂ), (∀ l, (u l).im = 0) → (∀ l, (v l).im = 0) →
      ∀ q, (conv1D u v q).im = 0 := by
    intro u v hu hv q; unfold conv1D
    exact im_integral_eq_zero fun a => him_mul _ _ (him_ite _ _ (hu _)) (him_ite _ _ (hv _))
  have h_c1x : ∀ (u : ℝ → ℂ) (F : ℝ → ℝ → ℂ), (∀ l, (u l).im = 0) → (∀ a b, (F a b).im = 0) →
      ∀ x y, (conv1Dx u F x y).im = 0 := by
    intro u F hu hF x y; unfold conv1Dx
    exact im_integral_eq_zero fun a => him_mul _ _ (him_ite _ _ (hu _)) (him_ite _ _ (hF _ _))
  have h_c1y : ∀ (v : ℝ → ℂ) (F : ℝ → ℝ → ℂ), (∀ l, (v l).im = 0) → (∀ a b, (F a b).im = 0) →
      ∀ x y, (conv1Dy v F x y).im = 0 := by
    intro v F hv hF x y; unfold conv1Dy
    exact im_integral_eq_zero fun b0 => him_mul _ _ (him_ite _ _ (hv _)) (him_ite _ _ (hF _ _))
  have h_c2 : ∀ (F G : ℝ → ℝ → ℂ), (∀ a b, (F a b).im = 0) → (∀ a b, (G a b).im = 0) →
      ∀ x y, (conv2D F G x y).im = 0 := by
    intro F G hF hG x y; unfold conv2D
    exact im_integral_eq_zero fun a => im_integral_eq_zero fun b0 =>
      him_mul _ _ (him_ite _ _ (hF _ _)) (him_ite _ _ (hG _ _))
  have h_D1 : ∀ x y : ℝ, (probe1KernelC (fun l => ((b l : ℝ) : ℂ)) x y).im = 0 := by
    intro x y; unfold probe1KernelC
    exact him_add _ _ (him_mul _ _ (ofReal_im _) (ofReal_im _))
      (him_mul _ _ (ofReal_im _) (ofReal_im _))
  have hL1 : (probe2Line1C (fun l => ((b l : ℝ) : ℂ)) (fun l => ((e l : ℝ) : ℂ))
      (fun l => ((ep l : ℝ) : ℂ)) ξ η).im = 0 := by
    unfold probe2Line1C
    exact him_add _ _
      (him_add _ _ (h_c1x _ _ (fun _ => ofReal_im _) h_D1 ξ η)
        (h_c1y _ _ (fun _ => ofReal_im _) h_D1 ξ η))
      (h_c2 _ _ (fun _ _ => ofReal_im _) h_D1 ξ η)
  have hL2 : (probe2Line2C (fun l => ((bp l : ℝ) : ℂ))
      (fun l => ((ep l : ℝ) : ℂ)) ξ η).im = 0 := by
    unfold probe2Line2C corrMinConv1D corrMinSymTensor
    refine him_mul _ _ (him_neg _ (ofReal_im _)) (him_sub _ _ (him_add _ _ ?_ ?_) ?_)
    · exact him_ite _ _ (im_integral_eq_zero fun r =>
        him_mul _ _ (ofReal_im _) (h_conv1D _ _ (h_sh bp r) (h_sh ep r) _))
    · exact him_ite _ _ (im_integral_eq_zero fun r =>
        him_mul _ _ (ofReal_im _) (h_conv1D _ _ (h_sh bp r) (h_sh ep r) _))
    · exact im_integral_eq_zero fun z => him_ite _ _ (im_integral_eq_zero fun r =>
        him_mul _ _ (ofReal_im _) (him_add _ _ (him_mul _ _ (ofReal_im _) (ofReal_im _))
          (him_mul _ _ (ofReal_im _) (ofReal_im _))))
  have hH2d : ∀ r q1 q2,
      (probe2H2dC (shift1D (fun l => ((b l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((bp l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((e l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((ep l : ℝ) : ℂ)) r) q1 q2).im = 0 := by
    intro r q1 q2; unfold probe2H2dC tensor2D
    refine him_add _ _ (him_add _ _ ?_ ?_) ?_
    · exact him_mul _ _ (him_neg _ (ofReal_im _))
        (him_add _ _ (him_mul _ _ (h_sh e r _) (h_sh bp r _))
          (him_mul _ _ (h_sh ep r _) (h_sh b r _)))
    · exact him_mul _ _ (ofReal_im _)
        (him_sub _ _ (h_c1x _ _ (h_sh bp r) (fun _ _ => h_sh ep r _) q1 q2)
          (h_c1x _ _ (h_sh ep r) (fun _ _ => h_sh bp r _) q1 q2))
    · exact him_mul _ _ (ofReal_im _)
        (him_sub _ _ (h_c1y _ _ (h_sh ep r) (fun _ _ => h_sh bp r _) q1 q2)
          (h_c1y _ _ (h_sh bp r) (fun _ _ => h_sh ep r _) q1 q2))
  have hL3 : (probe2Line3C (fun l => ((b l : ℝ) : ℂ)) (fun l => ((bp l : ℝ) : ℂ))
      (fun l => ((e l : ℝ) : ℂ)) (fun l => ((ep l : ℝ) : ℂ)) ξ η).im = 0 := by
    unfold probe2Line3C corrTailConv1D corrTailH2d
    refine him_add _ _ (him_add _ _ ?_ ?_) ?_
    · exact him_mul _ _ (ofReal_im _) (him_ite _ _ (im_integral_eq_zero fun r =>
        him_ite _ _ (h_conv1D _ _ (h_sh bp r) (h_sh e r) _)))
    · exact him_mul _ _ (ofReal_im _) (him_ite _ _ (im_integral_eq_zero fun r =>
        him_ite _ _ (h_conv1D _ _ (h_sh b r) (h_sh ep r) _)))
    · exact im_integral_eq_zero fun z => him_ite _ _ (im_integral_eq_zero fun r =>
        him_ite _ _ (hH2d r _ _))
  have hG2d : ∀ r q1 q2,
      (probe2G2dC (shift1D (fun l => ((b l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((bp l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((e l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((ep l : ℝ) : ℂ)) r) q1 q2).im = 0 := by
    intro r q1 q2; unfold probe2G2dC tensor2D
    refine him_add _ _ (him_add _ _ (him_add _ _ ?_ ?_) ?_) ?_
    · exact him_mul _ _ (h_sh e r _) (h_sh b r _)
    · exact him_mul _ _ (ofReal_im _) (h_c1x _ _ (h_sh e r) (fun _ _ => h_sh bp r _) q1 q2)
    · exact him_mul _ _ (ofReal_im _) (h_c1y _ _ (h_sh b r) (fun _ _ => h_sh ep r _) q1 q2)
    · exact him_mul _ _ (ofReal_im _)
        (h_c2 _ _ (fun _ _ => h_sh bp r _) (fun _ _ => h_sh ep r _) q1 q2)
  have hL4 : (probe2Line4C (fun l => ((b l : ℝ) : ℂ)) (fun l => ((bp l : ℝ) : ℂ))
      (fun l => ((e l : ℝ) : ℂ)) (fun l => ((ep l : ℝ) : ℂ)) ξ η).im = 0 := by
    unfold probe2Line4C
    exact him_sub _ _ (im_integral_eq_zero fun r => hG2d r ξ η)
      (im_integral_eq_zero fun r => him_ite _ _ (hG2d r (ξ - r) (η - r)))
  unfold probe2KernelC
  exact him_add _ _ (him_add _ _ (him_add _ _ hL1 hL2) hL3) hL4

lemma probe2Density_ofReal (P1 P2 : SmoothTruncProbe) {ξ η : ℝ}
    (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
    ((probe2Density P1 P2 ξ η : ℝ) : ℂ) =
      probe2KernelC
        (fun l => ((P1.band l : ℝ) : ℂ))
        (fun l => ((P1.bandDeriv l : ℝ) : ℂ))
        (fun l => ((P2.band l : ℝ) : ℂ))
        (fun l => ((P2.bandDeriv l : ℝ) : ℂ)) ξ η := by
  unfold probe2Density
  rw [ite_eq_left ⟨hξ, hη⟩]
  exact ofReal_re_eq_self_of_im_zero
    (probe2KernelC_ofReal_im_zero P1.band P1.bandDeriv P2.band P2.bandDeriv ξ η)


lemma HasBromwich2.mono_bound {Φ : ℝ × ℝ → ℝ} (hΦ_nn : ∀ p, 0 ≤ Φ p)
    {c2π : ℂ} {K : (ℝ × ℝ) → ℂ} {val : ℂ} {B₁ B₂ : ℝ}
    (h : HasBromwich2 Φ c2π K val B₁) (hle : B₁ ≤ B₂) :
    HasBromwich2 Φ c2π K val B₂ where
  measurable := h.measurable
  bound_nonneg := le_trans h.bound_nonneg hle
  norm_le p := (h.norm_le p).trans (mul_le_mul_of_nonneg_right hle (hΦ_nn p))
  integral_eq := h.integral_eq

private lemma measurable_comp_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : β → γ} {f : α → β} {h : α → γ}
    (hg : Measurable g) (hf : Measurable f) (heq : ∀ x, g (f x) = h x) :
    Measurable h := by
  have hfun : g ∘ f = h := funext heq
  rw [← hfun]
  exact hg.comp hf

private lemma measurable_param_conv1Dx (α : Type) [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α]
    (u : α → ℝ → ℂ) (F : α → ℝ → ℝ → ℂ)
    (hu : Measurable (fun p : α × ℝ => u p.1 p.2))
    (hF : Measurable (fun t : α × (ℝ × ℝ) => F t.1 t.2.1 t.2.2)) :
    Measurable (fun t : α × (ℝ × ℝ) => conv1Dx (u t.1) (F t.1) t.2.1 t.2.2) := by
  let g : (α × (ℝ × ℝ)) × ℝ → ℂ := fun t =>
    (if 0 ≤ t.2 then u t.1.1 t.2 else 0) *
      (if 0 ≤ t.1.2.1 - t.2 ∧ 0 ≤ t.1.2.2 then F t.1.1 (t.1.2.1 - t.2) t.1.2.2 else 0)
  have hg : Measurable g := by
    refine (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
      (measurable_comp_eq hu
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (fun _ => rfl))
      measurable_const).mul ?_
    have hs : MeasurableSet {t : (α × (ℝ × ℝ)) × ℝ | 0 ≤ t.1.2.1 - t.2 ∧ 0 ≤ t.1.2.2} :=
      (measurableSet_Ici.preimage
        (((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))).inter
        (measurableSet_Ici.preimage (measurable_snd.comp (measurable_snd.comp measurable_fst)))
    exact Measurable.ite hs
      (measurable_comp_eq hF
        ((measurable_fst.comp measurable_fst).prodMk
          ((((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub measurable_snd)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))
        (fun _ => rfl))
      measurable_const
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_param_conv1Dy (α : Type) [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α]
    (v : α → ℝ → ℂ) (F : α → ℝ → ℝ → ℂ)
    (hv : Measurable (fun p : α × ℝ => v p.1 p.2))
    (hF : Measurable (fun t : α × (ℝ × ℝ) => F t.1 t.2.1 t.2.2)) :
    Measurable (fun t : α × (ℝ × ℝ) => conv1Dy (v t.1) (F t.1) t.2.1 t.2.2) := by
  let g : (α × (ℝ × ℝ)) × ℝ → ℂ := fun t =>
    (if 0 ≤ t.2 then v t.1.1 t.2 else 0) *
      (if 0 ≤ t.1.2.1 ∧ 0 ≤ t.1.2.2 - t.2 then F t.1.1 t.1.2.1 (t.1.2.2 - t.2) else 0)
  have hg : Measurable g := by
    refine (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
      (measurable_comp_eq hv
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (fun _ => rfl))
      measurable_const).mul ?_
    have hs : MeasurableSet {t : (α × (ℝ × ℝ)) × ℝ | 0 ≤ t.1.2.1 ∧ 0 ≤ t.1.2.2 - t.2} :=
      (measurableSet_Ici.preimage (measurable_fst.comp (measurable_snd.comp measurable_fst))).inter
        (measurableSet_Ici.preimage
          (((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd)))
    exact Measurable.ite hs
      (measurable_comp_eq hF
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            (((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))))
        (fun _ => rfl))
      measurable_const
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_param_conv2D (α : Type) [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α]
    (F G : α → ℝ → ℝ → ℂ)
    (hF : Measurable (fun t : α × (ℝ × ℝ) => F t.1 t.2.1 t.2.2))
    (hG : Measurable (fun t : α × (ℝ × ℝ) => G t.1 t.2.1 t.2.2)) :
    Measurable (fun t : α × (ℝ × ℝ) => conv2D (F t.1) (G t.1) t.2.1 t.2.2) := by
  let g : ((α × (ℝ × ℝ)) × ℝ) × ℝ → ℂ := fun t =>
    (if 0 ≤ t.1.2 ∧ 0 ≤ t.2 then F t.1.1.1 t.1.2 t.2 else 0) *
      (if 0 ≤ t.1.1.2.1 - t.1.2 ∧ 0 ≤ t.1.1.2.2 - t.2 then
        G t.1.1.1 (t.1.1.2.1 - t.1.2) (t.1.1.2.2 - t.2) else 0)
  have hg : Measurable g := by
    have hs1 : MeasurableSet {t : ((α × (ℝ × ℝ)) × ℝ) × ℝ | 0 ≤ t.1.2 ∧ 0 ≤ t.2} :=
      (measurableSet_Ici.preimage (measurable_snd.comp measurable_fst)).inter
        (measurableSet_Ici.preimage measurable_snd)
    have hs2 : MeasurableSet {t : ((α × (ℝ × ℝ)) × ℝ) × ℝ |
        0 ≤ t.1.1.2.1 - t.1.2 ∧ 0 ≤ t.1.1.2.2 - t.2} :=
      (measurableSet_Ici.preimage
        (((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).sub
          (measurable_snd.comp measurable_fst)))).inter
        (measurableSet_Ici.preimage
          (((measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).sub
            measurable_snd)))
    refine (Measurable.ite hs1
      (measurable_comp_eq hF
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        (fun _ => rfl))
      measurable_const).mul ?_
    exact Measurable.ite hs2
      (measurable_comp_eq hG
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).sub
            (measurable_snd.comp measurable_fst))).prodMk
            (((measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).sub
              measurable_snd))))
        (fun _ => rfl))
      measurable_const
  exact hg.stronglyMeasurable.integral_prod_right'.measurable
    |>.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable

private lemma measurable_param_integral_Ioi (α : Type) [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α]
    {g : α → ℝ → ℂ} (hg : Measurable (fun xr : α × ℝ => g xr.1 xr.2)) :
    Measurable (fun x : α => ∫ r : ℝ in Ioi (0 : ℝ), g x r) := by
  have hi : Measurable (fun t : α × ℝ => (Ioi (0 : ℝ)).indicator (fun r => g t.1 r) t.2) :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_snd) hg measurable_const
  have hm := (hi.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have heq : (fun x : α => ∫ r : ℝ in Ioi (0 : ℝ), g x r) =
      fun x : α => ∫ r : ℝ, (Ioi (0 : ℝ)).indicator (fun r => g x r) r := by
    ext x; exact (integral_indicator (μ := volume) measurableSet_Ioi).symm
  rwa [heq]

/-- Parametric joint measurability of `probe2KernelC (b p) (bp p) (e p) (ep p) x y`
for any family parameterized by `p : ℝ × ℝ`. -/
lemma measurable_param_probe2KernelC
    {b bp e ep : (ℝ × ℝ) → ℝ → ℂ}
    (hb : Measurable (fun p : (ℝ × ℝ) × ℝ => b p.1 p.2))
    (hbp : Measurable (fun p : (ℝ × ℝ) × ℝ => bp p.1 p.2))
    (he : Measurable (fun p : (ℝ × ℝ) × ℝ => e p.1 p.2))
    (hep : Measurable (fun p : (ℝ × ℝ) × ℝ => ep p.1 p.2)) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      probe2KernelC (b q.1) (bp q.1) (e q.1) (ep q.1) q.2.1 q.2.2) := by
  have h_sh : ∀ (u : (ℝ × ℝ) → ℝ → ℂ), Measurable (fun p : (ℝ × ℝ) × ℝ => u p.1 p.2) →
      Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ => shift1D (u q.1.1) q.1.2 q.2) := by
    intro u hu
    exact measurable_comp_eq hu
      (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1, q.1.2 + q.2)).measurable
      (fun _ => rfl)
  have h_c1d : ∀ (u v : ((ℝ × ℝ) × ℝ) → ℝ → ℂ),
      Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => u p.1 p.2) →
      Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => v p.1 p.2) →
      Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ => conv1D (u q.1) (v q.1) q.2) := by
    intro u v hu hv
    let g : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ → ℂ := fun t =>
      (if 0 ≤ t.2 then u t.1.1 t.2 else 0) *
        (if 0 ≤ t.1.2 - t.2 then v t.1.1 (t.1.2 - t.2) else 0)
    have hg : Measurable g := by
      refine (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
        (measurable_comp_eq hu
          (by fun_prop : Continuous fun t : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => (t.1.1, t.2)).measurable
          (fun _ => rfl))
        measurable_const).mul ?_
      exact Measurable.ite
        (measurableSet_Ici.preimage ((measurable_snd.comp measurable_fst).sub measurable_snd))
        (measurable_comp_eq hv
          (by fun_prop : Continuous fun t : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
            (t.1.1, t.1.2 - t.2)).measurable
          (fun _ => rfl))
        measurable_const
    exact hg.stronglyMeasurable.integral_prod_right'.measurable
  -- Line 1 measurability
  have hD1_m : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      probe1KernelC (b q.1) q.2.1 q.2.2) := by
    unfold probe1KernelC
    refine (measurable_const.mul
      (measurable_comp_eq hb
        (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1, |q.2.1 - q.2.2|)).measurable
        (fun _ => rfl))).add ?_
    exact measurable_const.mul
      (measurable_comp_eq hb
        (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1, q.2.1 + q.2.2)).measurable
        (fun _ => rfl))
  have hsum_ep : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => sumArg2D (ep q.1) q.2.1 q.2.2) :=
    measurable_comp_eq hep
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1, q.2.1 + q.2.2)).measurable
      (fun _ => rfl)
  have hL1_m : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      probe2Line1C (b q.1) (e q.1) (ep q.1) q.2.1 q.2.2) := by
    unfold probe2Line1C
    exact ((measurable_param_conv1Dx (ℝ × ℝ) e (fun p => probe1KernelC (b p)) he hD1_m).add
      (measurable_param_conv1Dy (ℝ × ℝ) e (fun p => probe1KernelC (b p)) he hD1_m)).add
      (measurable_param_conv2D (ℝ × ℝ) (fun p => sumArg2D (ep p))
        (fun p => probe1KernelC (b p)) hsum_ep hD1_m)
  -- Line 2 measurability
  have hsh_b := h_sh b hb
  have hsh_bp := h_sh bp hbp
  have hsh_e := h_sh e he
  have hsh_ep := h_sh ep hep
  have hc_bpep := h_c1d (fun pr => shift1D (bp pr.1) pr.2) (fun pr => shift1D (ep pr.1) pr.2)
    hsh_bp hsh_ep
  have hcm1_m : Measurable (fun t : ((ℝ × ℝ) × ℝ) × ℝ =>
      corrMinConv1D (bp t.1.1) (ep t.1.1) t.1.2 t.2) := by
    unfold corrMinConv1D
    refine measurable_param_integral_Ioi (((ℝ × ℝ) × ℝ) × ℝ) ?_
    have hmin_m : Measurable (fun s : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
        ((min s.2 s.1.1.2 : ℝ) : ℂ)) :=
      (by fun_prop : Continuous fun s : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
        ((min s.2 s.1.1.2 : ℝ) : ℂ)).measurable
    exact hmin_m.mul
      (measurable_comp_eq hc_bpep
        (by fun_prop : Continuous fun s : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
          ((s.1.1.1, s.2), s.1.2)).measurable
        (fun _ => rfl))
  have hcm2_m : Measurable (fun t : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      corrMinSymTensor (bp t.1.1) (ep t.1.1) t.2 (t.1.2.1 - t.2) (t.1.2.2 - t.2)) := by
    unfold corrMinSymTensor
    refine measurable_param_integral_Ioi (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) ?_
    have hmin_m : Measurable (fun s : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ =>
        ((min s.2 s.1.2 : ℝ) : ℂ)) :=
      (by fun_prop : Continuous fun s : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ =>
        ((min s.2 s.1.2 : ℝ) : ℂ)).measurable
    have hm1 := measurable_comp_eq hbp
      (by fun_prop : Continuous fun s : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ =>
        (s.1.1.1, s.2 + (s.1.1.2.1 - s.1.2))).measurable (fun _ => rfl)
    have hm2 := measurable_comp_eq hep
      (by fun_prop : Continuous fun s : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ =>
        (s.1.1.1, s.2 + (s.1.1.2.2 - s.1.2))).measurable (fun _ => rfl)
    have hm3 := measurable_comp_eq hep
      (by fun_prop : Continuous fun s : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ =>
        (s.1.1.1, s.2 + (s.1.1.2.1 - s.1.2))).measurable (fun _ => rfl)
    have hm4 := measurable_comp_eq hbp
      (by fun_prop : Continuous fun s : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ =>
        (s.1.1.1, s.2 + (s.1.1.2.2 - s.1.2))).measurable (fun _ => rfl)
    exact hmin_m.mul ((hm1.mul hm2).add (hm3.mul hm4))
  have hL2_m : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      probe2Line2C (bp q.1) (ep q.1) q.2.1 q.2.2) := by
    unfold probe2Line2C
    have hs1 : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ q.2.2 ∧ 0 ≤ q.2.1 - q.2.2} :=
      (measurableSet_Ici.preimage (measurable_snd.comp measurable_snd)).inter
        (measurableSet_Ici.preimage
          ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))
    have hs2 : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ q.2.1 ∧ 0 < q.2.2 - q.2.1} :=
      (measurableSet_Ici.preimage (measurable_fst.comp measurable_snd)).inter
        (measurableSet_Ioi.preimage
          ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)))
    have hs3 : MeasurableSet {t : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ |
        0 ≤ t.2 ∧ 0 ≤ t.1.2.1 - t.2 ∧ 0 ≤ t.1.2.2 - t.2} :=
      (measurableSet_Ici.preimage measurable_snd).inter
        ((measurableSet_Ici.preimage
          (((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))).inter
          (measurableSet_Ici.preimage
            (((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))))
    let g2 : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℂ := fun t =>
      if 0 ≤ t.2 ∧ 0 ≤ t.1.2.1 - t.2 ∧ 0 ≤ t.1.2.2 - t.2 then
        corrMinSymTensor (bp t.1.1) (ep t.1.1) t.2 (t.1.2.1 - t.2) (t.1.2.2 - t.2)
      else 0
    have hg2 : Measurable g2 := Measurable.ite hs3 hcm2_m measurable_const
    have ht3 := hg2.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
    refine measurable_const.mul (Measurable.sub ?_ ht3)
    refine (Measurable.ite hs1 ?_ measurable_const).add (Measurable.ite hs2 ?_ measurable_const)
    · exact measurable_comp_eq hcm1_m
        (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          ((q.1, q.2.2), q.2.1 - q.2.2)).measurable (fun _ => rfl)
    · exact measurable_comp_eq hcm1_m
        (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          ((q.1, q.2.1), q.2.2 - q.2.1)).measurable (fun _ => rfl)
  -- Shifted H2d and G2d measurability on ((ℝ × ℝ) × ℝ) × (ℝ × ℝ)
  have hsum_sh_bp : Measurable (fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
      sumArg2D (shift1D (bp t.1.1) t.1.2) t.2.1 t.2.2) :=
    measurable_comp_eq hsh_bp
      (by fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        (t.1, t.2.1 + t.2.2)).measurable (fun _ => rfl)
  have hsum_sh_ep : Measurable (fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
      sumArg2D (shift1D (ep t.1.1) t.1.2) t.2.1 t.2.2) :=
    measurable_comp_eq hsh_ep
      (by fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        (t.1, t.2.1 + t.2.2)).measurable (fun _ => rfl)
  have hH2d_m : Measurable (fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
      probe2H2dC (shift1D (b t.1.1) t.1.2) (shift1D (bp t.1.1) t.1.2)
        (shift1D (e t.1.1) t.1.2) (shift1D (ep t.1.1) t.1.2) t.2.1 t.2.2) := by
    unfold probe2H2dC tensor2D
    have hten1 :=
      (measurable_comp_eq hsh_e
        (by fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => (t.1, t.2.1)).measurable
        (fun _ => rfl)).mul
      (measurable_comp_eq hsh_bp
        (by fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => (t.1, t.2.2)).measurable
        (fun _ => rfl))
    have hten2 :=
      (measurable_comp_eq hsh_ep
        (by fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => (t.1, t.2.1)).measurable
        (fun _ => rfl)).mul
      (measurable_comp_eq hsh_b
        (by fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => (t.1, t.2.2)).measurable
        (fun _ => rfl))
    exact ((measurable_const.mul (hten1.add hten2)).add
      (measurable_const.mul
        ((measurable_param_conv1Dx ((ℝ × ℝ) × ℝ)
            (fun pr => shift1D (bp pr.1) pr.2) (fun pr => sumArg2D (shift1D (ep pr.1) pr.2))
            hsh_bp hsum_sh_ep).sub
          (measurable_param_conv1Dx ((ℝ × ℝ) × ℝ)
            (fun pr => shift1D (ep pr.1) pr.2) (fun pr => sumArg2D (shift1D (bp pr.1) pr.2))
            hsh_ep hsum_sh_bp)))).add
      (measurable_const.mul
        ((measurable_param_conv1Dy ((ℝ × ℝ) × ℝ)
            (fun pr => shift1D (ep pr.1) pr.2) (fun pr => sumArg2D (shift1D (bp pr.1) pr.2))
            hsh_ep hsum_sh_bp).sub
          (measurable_param_conv1Dy ((ℝ × ℝ) × ℝ)
            (fun pr => shift1D (bp pr.1) pr.2) (fun pr => sumArg2D (shift1D (ep pr.1) pr.2))
            hsh_bp hsum_sh_ep)))
  have hG2d_m : Measurable (fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
      probe2G2dC (shift1D (b t.1.1) t.1.2) (shift1D (bp t.1.1) t.1.2)
        (shift1D (e t.1.1) t.1.2) (shift1D (ep t.1.1) t.1.2) t.2.1 t.2.2) := by
    unfold probe2G2dC tensor2D
    have hten :=
      (measurable_comp_eq hsh_e
        (by fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => (t.1, t.2.1)).measurable
        (fun _ => rfl)).mul
      (measurable_comp_eq hsh_b
        (by fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => (t.1, t.2.2)).measurable
        (fun _ => rfl))
    exact ((hten.add (measurable_const.mul
      (measurable_param_conv1Dx ((ℝ × ℝ) × ℝ)
        (fun pr => shift1D (e pr.1) pr.2) (fun pr => sumArg2D (shift1D (bp pr.1) pr.2))
        hsh_e hsum_sh_bp))).add
      (measurable_const.mul
        (measurable_param_conv1Dy ((ℝ × ℝ) × ℝ)
          (fun pr => shift1D (b pr.1) pr.2) (fun pr => sumArg2D (shift1D (ep pr.1) pr.2))
          hsh_b hsum_sh_ep))).add
      (measurable_const.mul
        (measurable_param_conv2D ((ℝ × ℝ) × ℝ)
          (fun pr => sumArg2D (shift1D (bp pr.1) pr.2))
          (fun pr => sumArg2D (shift1D (ep pr.1) pr.2))
          hsum_sh_bp hsum_sh_ep))
  -- Line 3 measurability
  have hc_bpe := h_c1d (fun pr => shift1D (bp pr.1) pr.2) (fun pr => shift1D (e pr.1) pr.2)
    hsh_bp hsh_e
  have hc_bep := h_c1d (fun pr => shift1D (b pr.1) pr.2) (fun pr => shift1D (ep pr.1) pr.2)
    hsh_b hsh_ep
  have hct_a : Measurable (fun t : ((ℝ × ℝ) × ℝ) × ℝ =>
      corrTailConv1D (bp t.1.1) (e t.1.1) t.1.2 t.2) := by
    unfold corrTailConv1D
    refine measurable_param_integral_Ioi (((ℝ × ℝ) × ℝ) × ℝ) ?_
    have hs_lt : MeasurableSet {s : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ | s.1.1.2 < s.2} :=
      isOpen_lt (continuous_snd.comp (continuous_fst.comp continuous_fst)) continuous_snd
        |>.measurableSet
    exact Measurable.ite hs_lt
      (measurable_comp_eq hc_bpe
        (by fun_prop : Continuous fun s : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
          ((s.1.1.1, s.2), s.1.2)).measurable (fun _ => rfl))
      measurable_const
  have hct_b : Measurable (fun t : ((ℝ × ℝ) × ℝ) × ℝ =>
      corrTailConv1D (b t.1.1) (ep t.1.1) t.1.2 t.2) := by
    unfold corrTailConv1D
    refine measurable_param_integral_Ioi (((ℝ × ℝ) × ℝ) × ℝ) ?_
    have hs_lt : MeasurableSet {s : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ | s.1.1.2 < s.2} :=
      isOpen_lt (continuous_snd.comp (continuous_fst.comp continuous_fst)) continuous_snd
        |>.measurableSet
    exact Measurable.ite hs_lt
      (measurable_comp_eq hc_bep
        (by fun_prop : Continuous fun s : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
          ((s.1.1.1, s.2), s.1.2)).measurable (fun _ => rfl))
      measurable_const
  have hct_H : Measurable (fun t : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      corrTailH2d (b t.1.1) (bp t.1.1) (e t.1.1) (ep t.1.1) t.2 (t.1.2.1 - t.2) (t.1.2.2 - t.2)) := by
    unfold corrTailH2d
    refine measurable_param_integral_Ioi (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) ?_
    have hs_lt : MeasurableSet {s : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ | s.1.2 < s.2} :=
      isOpen_lt (continuous_snd.comp continuous_fst) continuous_snd |>.measurableSet
    exact Measurable.ite hs_lt
      (measurable_comp_eq hH2d_m
        (by fun_prop : Continuous fun s : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ =>
          ((s.1.1.1, s.2), (s.1.1.2.1 - s.1.2, s.1.1.2.2 - s.1.2))).measurable
        (fun _ => rfl))
      measurable_const
  have hL3_m : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      probe2Line3C (b q.1) (bp q.1) (e q.1) (ep q.1) q.2.1 q.2.2) := by
    unfold probe2Line3C
    have hs1 : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ q.2.2 ∧ 0 ≤ q.2.1 - q.2.2} :=
      (measurableSet_Ici.preimage (measurable_snd.comp measurable_snd)).inter
        (measurableSet_Ici.preimage
          ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))
    have hs2 : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ q.2.1 ∧ 0 < q.2.2 - q.2.1} :=
      (measurableSet_Ici.preimage (measurable_fst.comp measurable_snd)).inter
        (measurableSet_Ioi.preimage
          ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)))
    have hs3 : MeasurableSet {t : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ |
        0 ≤ t.2 ∧ 0 ≤ t.1.2.1 - t.2 ∧ 0 ≤ t.1.2.2 - t.2} :=
      (measurableSet_Ici.preimage measurable_snd).inter
        ((measurableSet_Ici.preimage
          (((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))).inter
          (measurableSet_Ici.preimage
            (((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))))
    let g3 : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℂ := fun t =>
      if 0 ≤ t.2 ∧ 0 ≤ t.1.2.1 - t.2 ∧ 0 ≤ t.1.2.2 - t.2 then
        corrTailH2d (b t.1.1) (bp t.1.1) (e t.1.1) (ep t.1.1) t.2 (t.1.2.1 - t.2) (t.1.2.2 - t.2)
      else 0
    have hg3 : Measurable g3 := Measurable.ite hs3 hct_H measurable_const
    have ht3 := hg3.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
    refine ((measurable_const.mul (Measurable.ite hs1 ?_ measurable_const)).add
      (measurable_const.mul (Measurable.ite hs2 ?_ measurable_const))).add ht3
    · exact measurable_comp_eq hct_a
        (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          ((q.1, q.2.2), q.2.1 - q.2.2)).measurable (fun _ => rfl)
    · exact measurable_comp_eq hct_b
        (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          ((q.1, q.2.1), q.2.2 - q.2.1)).measurable (fun _ => rfl)
  -- Line 4 measurability
  have hL4_m : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      probe2Line4C (b q.1) (bp q.1) (e q.1) (ep q.1) q.2.1 q.2.2) := by
    unfold probe2Line4C
    refine (measurable_param_integral_Ioi ((ℝ × ℝ) × (ℝ × ℝ)) ?_).sub
      (measurable_param_integral_Ioi ((ℝ × ℝ) × (ℝ × ℝ)) ?_)
    · exact measurable_comp_eq hG2d_m
        (by fun_prop : Continuous fun s : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
          ((s.1.1, s.2), s.1.2)).measurable (fun _ => rfl)
    · have hs_r : MeasurableSet {s : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ |
          0 ≤ s.1.2.1 - s.2 ∧ 0 ≤ s.1.2.2 - s.2} :=
        (measurableSet_Ici.preimage
          (((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))).inter
          (measurableSet_Ici.preimage
            (((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd)))
      exact Measurable.ite hs_r
        (measurable_comp_eq hG2d_m
          (by fun_prop : Continuous fun s : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
            ((s.1.1, s.2), (s.1.2.1 - s.2, s.1.2.2 - s.2))).measurable (fun _ => rfl))
        measurable_const
  unfold probe2KernelC
  exact ((hL1_m.add hL2_m).add hL3_m).add hL4_m


theorem laplace2D_probe2_exp {s t u v : ℂ}
    (hs : 0 < s.re) (ht : 0 < t.re) (hu : 0 < u.re) (hv : 0 < v.re) :
    laplace2D
      (probe2KernelC
        (fun l => Complex.exp (-(l : ℂ) * u))
        (fun l => -u * Complex.exp (-(l : ℂ) * u))
        (fun l => Complex.exp (-(l : ℂ) * v))
        (fun l => -v * Complex.exp (-(l : ℂ) * v))) s t =
      (((s + t + u) / ((s + u) * (t + u))) * ((s + t + v) / ((s + v) * (t + v))) / (s + t)) *
        (1 + s * t / ((u + v) * ((u + v) + (s + t)))) :=
  (laplace2D_probe2_exp_full hs ht hu hv).2

/-- Double Bromwich Laplace weight `P1.bandLaplace (σ + i τ₁) * P2.bandLaplace (σ + i τ₂)`. -/
noncomputable def probe2BromwichWeight (P1 P2 : SmoothTruncProbe) (σ : ℝ) (p : ℝ × ℝ) : ℂ :=
  P1.bandLaplace ((σ : ℂ) + (p.1 : ℂ) * I) * P2.bandLaplace ((σ : ℂ) + (p.2 : ℂ) * I)

/-- Nonnegative `L¹(ℝ²)` dominator for double Bromwich integrals of `(P1, P2)`. -/
noncomputable def probe2BromwichDom (P1 P2 : SmoothTruncProbe) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (‖P1.bandLaplace ((σ : ℂ) + (p.1 : ℂ) * I)‖ +
      ‖P1.bandDerivLaplace ((σ : ℂ) + (p.1 : ℂ) * I)‖) *
    (‖P2.bandLaplace ((σ : ℂ) + (p.2 : ℂ) * I)‖ +
      ‖P2.bandDerivLaplace ((σ : ℂ) + (p.2 : ℂ) * I)‖)

/-- Exponential 2-probe kernel evaluated at `(u, v) = (σ + i p.1, σ + i p.2)`. -/
noncomputable def probe2ExpKernel (σ : ℝ) (p : ℝ × ℝ) (ξ η : ℝ) : ℂ :=
  let u : ℂ := (σ : ℂ) + (p.1 : ℂ) * I
  let v : ℂ := (σ : ℂ) + (p.2 : ℂ) * I
  probe2KernelC
    (fun l => Complex.exp (-(l : ℂ) * u))
    (fun l => -u * Complex.exp (-(l : ℂ) * u))
    (fun l => Complex.exp (-(l : ℂ) * v))
    (fun l => -v * Complex.exp (-(l : ℂ) * v)) ξ η

lemma probe2BromwichDom_nonneg (P1 P2 : SmoothTruncProbe) (σ : ℝ) (p : ℝ × ℝ) :
    0 ≤ probe2BromwichDom P1 P2 σ p :=
  mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

lemma integrable_probe2BromwichDom (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ) :
    Integrable (probe2BromwichDom P1 P2 σ) (volume.prod volume) :=
  ((P1.integrable_norm_bandLaplace hσ1).add (P1.integrable_norm_bandDerivLaplace hσ1)).mul_prod
    ((P2.integrable_norm_bandLaplace hσ1).add (P2.integrable_norm_bandDerivLaplace hσ1))

lemma integrableOn_Ioi_real_exp_neg_one :
    IntegrableOn (fun r : ℝ => Real.exp (-r)) (Ioi (0 : ℝ)) volume := by
  have h := integrableOn_exp_neg_mul_real (σ := 1) zero_lt_one
  have heq : (fun r : ℝ => Real.exp (-1 * r)) = fun r : ℝ => Real.exp (-r) := by
    ext r; ring_nf
  rwa [heq] at h

lemma integrableOn_Ioi_real_mul_exp_neg_one :
    IntegrableOn (fun r : ℝ => r * Real.exp (-r)) (Ioi (0 : ℝ)) volume := by
  have hc : IntegrableOn (fun r : ℝ => (r : ℂ) * Complex.exp (-(r : ℂ) * (1 : ℂ)))
      (Ioi (0 : ℝ)) volume := by
    have hu1 : IsPolyBounded1D (fun r : ℝ => (r : ℂ)) := by
      refine ⟨Complex.continuous_ofReal.measurable, 1, 1, zero_le_one, fun r hr => ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg hr, pow_one, one_mul]; linarith only [hr]
    have hfull := integrable_laplace1D_integrand hu1 (by simp : 0 < (1 : ℂ).re)
    have hind := (integrable_indicator_iff measurableSet_Ici).mp
      (hfull.congr (Eventually.of_forall fun r => by
        dsimp [Set.indicator]; by_cases hr : 0 ≤ r
        · rw [ite_eq_left hr, ite_eq_left (mem_Ici.mpr hr), mul_comm]
        · rw [ite_eq_right hr, ite_eq_right (fun hm => hr (mem_Ici.mp hm))]))
    rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm] at hind
  have hn : Integrable (fun r : ℝ => ‖(r : ℂ) * Complex.exp (-(r : ℂ) * (1 : ℂ))‖)
      (volume.restrict (Ioi (0 : ℝ))) := hc.norm
  rw [IntegrableOn]
  refine hn.mono' (by fun_prop : Continuous fun r : ℝ => r * Real.exp (-r)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
  rw [Real.norm_of_nonneg (mul_nonneg hr0 (Real.exp_nonneg _)), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp]
  have hre : (-(r : ℂ) * (1 : ℂ)).re = -r := by simp
  rw [hre]

lemma integral_Ioi_real_exp_neg_one :
    (∫ r : ℝ in Ioi (0 : ℝ), Real.exp (-r)) = 1 := by
  apply Complex.ofReal_inj.mp
  have hcomm : (((∫ r : ℝ in Ioi (0 : ℝ), Real.exp (-r)) : ℝ) : ℂ) =
      ∫ r : ℝ in Ioi (0 : ℝ), ((Real.exp (-r) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm integrableOn_Ioi_real_exp_neg_one).symm
  rw [Complex.ofReal_one, hcomm]
  have heq : (fun r : ℝ => ((Real.exp (-r) : ℝ) : ℂ)) =
      fun r : ℝ => Complex.exp (-(r : ℂ) * (1 : ℂ)) := by
    ext r; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [heq, integral_Ioi_exp_neg_mul (by simp : 0 < (1 : ℂ).re), div_one]

lemma integral_Ioi_real_mul_exp_neg_one :
    (∫ r : ℝ in Ioi (0 : ℝ), r * Real.exp (-r)) = 1 := by
  apply Complex.ofReal_inj.mp
  have hcomm : (((∫ r : ℝ in Ioi (0 : ℝ), r * Real.exp (-r)) : ℝ) : ℂ) =
      ∫ r : ℝ in Ioi (0 : ℝ), ((r * Real.exp (-r) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm integrableOn_Ioi_real_mul_exp_neg_one).symm
  rw [Complex.ofReal_one, hcomm]
  have heq : (fun r : ℝ => ((r * Real.exp (-r) : ℝ) : ℂ)) =
      fun r : ℝ => (r : ℂ) * Complex.exp (-(r : ℂ) * (1 : ℂ)) := by
    ext r; rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
  rw [heq, integral_Ioi_mul_exp_neg_mul (by simp : 0 < (1 : ℂ).re), one_pow, div_one]

noncomputable def expMode (derivMode : Bool) (s : ℂ) (l : ℝ) : ℂ :=
  if derivMode then -s * Complex.exp (-(l : ℂ) * s) else Complex.exp (-(l : ℂ) * s)

noncomputable def realMode (P : SmoothTruncProbe) (derivMode : Bool) (l : ℝ) : ℂ :=
  if derivMode then ((P.bandDeriv l : ℝ) : ℂ) else ((P.band l : ℝ) : ℂ)

lemma bromwich1_mode (P : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ) (m : Bool) (l : ℝ) :
    let g : ℝ → ℂ := fun τ =>
      P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) * expMode m ((σ : ℂ) + (τ : ℂ) * I) l
    Continuous g ∧
    (∀ τ : ℝ, ‖g τ‖ ≤
      (‖P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I)‖ +
        ‖P.bandDerivLaplace ((σ : ℂ) + (τ : ℂ) * I)‖) * Real.exp (-l * σ)) ∧
    Integrable g volume ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ τ : ℝ, g τ) = realMode P m l := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  have hcont_bL : Continuous (fun τ : ℝ => P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I)) := by
    unfold SmoothTruncProbe.bandLaplace SmoothTruncProbe.laplaceWeight
    refine Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) ?_)
    refine continuous_finsetSum _ (fun j _ => Continuous.div continuous_const (by fun_prop) ?_)
    intro τ; exact pow_ne_zero (j + 1) (norm_vertical_ne_zero hσ_pos τ)
  cases m with
  | false =>
    dsimp [expMode, realMode]
    have hcont : Continuous (fun τ : ℝ =>
        P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I))) :=
      hcont_bL.mul (by fun_prop)
    have hbd : ∀ τ : ℝ,
        ‖P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I))‖ ≤
        (‖P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I)‖ +
          ‖P.bandDerivLaplace ((σ : ℂ) + (τ : ℂ) * I)‖) * Real.exp (-l * σ) := by
      intro τ
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)).re = -l * σ := by simp [mul_re]
      rw [hre]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (norm_nonneg _)) (Real.exp_nonneg _)
    have hint : Integrable (fun τ : ℝ =>
        P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I))) volume :=
      (((P.integrable_norm_bandLaplace hσ1).add (P.integrable_norm_bandDerivLaplace hσ1)).mul_const
        (Real.exp (-l * σ))).mono' hcont.aestronglyMeasurable (Eventually.of_forall hbd)
    exact ⟨hcont, hbd, hint, P.bromwich_band hσ_pos l⟩
  | true =>
    dsimp [expMode, realMode]
    have hpt : ∀ τ : ℝ,
        P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) *
          (-((σ : ℂ) + (τ : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I))) =
        P.bandDerivLaplace ((σ : ℂ) + (τ : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)) := by
      intro τ; unfold SmoothTruncProbe.bandLaplace SmoothTruncProbe.bandDerivLaplace; ring
    have hcont : Continuous (fun τ : ℝ =>
        P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) *
          (-((σ : ℂ) + (τ : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)))) :=
      hcont_bL.mul ((Continuous.neg (by fun_prop)).mul (by fun_prop))
    have hbd : ∀ τ : ℝ,
        ‖P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) *
          (-((σ : ℂ) + (τ : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)))‖ ≤
        (‖P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I)‖ +
          ‖P.bandDerivLaplace ((σ : ℂ) + (τ : ℂ) * I)‖) * Real.exp (-l * σ) := by
      intro τ
      rw [hpt τ, norm_mul, Complex.norm_exp]
      have hre : (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)).re = -l * σ := by simp [mul_re]
      rw [hre]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (norm_nonneg _)) (Real.exp_nonneg _)
    have hint : Integrable (fun τ : ℝ =>
        P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) *
          (-((σ : ℂ) + (τ : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)))) volume :=
      (((P.integrable_norm_bandLaplace hσ1).add (P.integrable_norm_bandDerivLaplace hσ1)).mul_const
        (Real.exp (-l * σ))).mono' hcont.aestronglyMeasurable (Eventually.of_forall hbd)
    refine ⟨hcont, hbd, hint, ?_⟩
    simp_rw [hpt]
    exact P.bromwich_bandDeriv hσ_pos l

lemma hasBromwich2_mode_pair (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    (m1 m2 : Bool) (l1 l2 : ℝ) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p : ℝ × ℝ =>
        probe2BromwichWeight P1 P2 σ p *
          (expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l1 *
            expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l2))
      (realMode P1 m1 l1 * realMode P2 m2 l2)
      (Real.exp (-(l1 + l2) * σ)) := by
  rcases bromwich1_mode P1 hσ1 m1 l1 with ⟨hc1, hb1, hi1, heq1⟩
  rcases bromwich1_mode P2 hσ1 m2 l2 with ⟨hc2, hb2, hi2, heq2⟩
  have hrew : ∀ p : ℝ × ℝ,
      probe2BromwichWeight P1 P2 σ p *
        (expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l1 *
          expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l2) =
      (P1.bandLaplace ((σ : ℂ) + (p.1 : ℂ) * I) * expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l1) *
        (P2.bandLaplace ((σ : ℂ) + (p.2 : ℂ) * I) * expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l2) := by
    intro p; unfold probe2BromwichWeight; ring
  refine ⟨?_, Real.exp_nonneg _, ?_, ?_⟩
  · have h := (hc1.comp continuous_fst).mul (hc2.comp continuous_snd)
    have hfun : (fun p : ℝ × ℝ =>
        probe2BromwichWeight P1 P2 σ p *
          (expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l1 *
            expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l2)) =
        fun p : ℝ × ℝ =>
          (P1.bandLaplace ((σ : ℂ) + (p.1 : ℂ) * I) * expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l1) *
            (P2.bandLaplace ((σ : ℂ) + (p.2 : ℂ) * I) * expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l2) := by
      ext p; exact hrew p
    rw [hfun]; exact h.measurable
  · intro p
    rw [hrew p, norm_mul]
    calc ‖P1.bandLaplace ((σ : ℂ) + (p.1 : ℂ) * I) * expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l1‖ *
            ‖P2.bandLaplace ((σ : ℂ) + (p.2 : ℂ) * I) * expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l2‖
        ≤ ((‖P1.bandLaplace ((σ : ℂ) + (p.1 : ℂ) * I)‖ +
              ‖P1.bandDerivLaplace ((σ : ℂ) + (p.1 : ℂ) * I)‖) * Real.exp (-l1 * σ)) *
            ((‖P2.bandLaplace ((σ : ℂ) + (p.2 : ℂ) * I)‖ +
              ‖P2.bandDerivLaplace ((σ : ℂ) + (p.2 : ℂ) * I)‖) * Real.exp (-l2 * σ)) :=
          mul_le_mul (hb1 p.1) (hb2 p.2) (norm_nonneg _)
            (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _))
      _ = (Real.exp (-l1 * σ) * Real.exp (-l2 * σ)) * probe2BromwichDom P1 P2 σ p := by
          unfold probe2BromwichDom; ring
      _ = Real.exp (-(l1 + l2) * σ) * probe2BromwichDom P1 P2 σ p := by
          rw [← Real.exp_add]; congr 2; ring
  · simp_rw [hrew]
    rw [integral_prod_mul hi1 hi2]
    linear_combination (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ τ₂ : ℝ, P2.bandLaplace ((σ : ℂ) + (τ₂ : ℂ) * I) *
        expMode m2 ((σ : ℂ) + (τ₂ : ℂ) * I) l2) * heq1 +
      realMode P1 m1 l1 * heq2

private lemma continuous_probe2BromwichWeight (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ) :
    Continuous (probe2BromwichWeight P1 P2 σ) := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  unfold probe2BromwichWeight SmoothTruncProbe.bandLaplace SmoothTruncProbe.laplaceWeight
  have hc1 : Continuous (fun τ : ℝ =>
      ((σ : ℂ) + (τ : ℂ) * I) *
        (Complex.exp ((P1.cutoff : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)) *
          ∑ j ∈ P1.exponents, ((P1.coeff j : ℝ) : ℂ) / ((σ : ℂ) + (τ : ℂ) * I) ^ (j + 1))) :=
    Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop)
      (continuous_finsetSum _ fun j _ => Continuous.div continuous_const (by fun_prop)
        fun τ => pow_ne_zero (j + 1) (norm_vertical_ne_zero hσ_pos τ)))
  have hc2 : Continuous (fun τ : ℝ =>
      ((σ : ℂ) + (τ : ℂ) * I) *
        (Complex.exp ((P2.cutoff : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)) *
          ∑ j ∈ P2.exponents, ((P2.coeff j : ℝ) : ℂ) / ((σ : ℂ) + (τ : ℂ) * I) ^ (j + 1))) :=
    Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop)
      (continuous_finsetSum _ fun j _ => Continuous.div continuous_const (by fun_prop)
        fun τ => pow_ne_zero (j + 1) (norm_vertical_ne_zero hσ_pos τ)))
  exact (hc1.comp continuous_fst).mul (hc2.comp continuous_snd)

private lemma HasBromwich2.mul_integral_Icc
    {Φ : ℝ × ℝ → ℝ} (hΦ : Integrable Φ (volume.prod volume))
    (hΦ_nn : ∀ p, 0 ≤ Φ p) {c2π : ℂ}
    {w : ℝ × ℝ → ℂ} (hw_c : Continuous w)
    (K : (ℝ × ℝ) → ℝ → ℂ) (val : ℝ → ℂ) (X B : ℝ) (hX : 0 ≤ X) (hB : 0 ≤ B)
    (hK_m : Measurable (fun pa : (ℝ × ℝ) × ℝ => K pa.1 pa.2))
    (hsupp : ∀ a : ℝ, ¬ (0 ≤ a ∧ a ≤ X) → (∀ p, K p a = 0) ∧ val a = 0)
    (hmem : ∀ a : ℝ, 0 ≤ a → a ≤ X → HasBromwich2 Φ c2π (fun p => w p * K p a) (val a) B) :
    HasBromwich2 Φ c2π (fun p => w p * ∫ a : ℝ, K p a) (∫ a : ℝ, val a) (X * B) := by
  have hpull : (fun p => w p * ∫ a : ℝ, K p a) = fun p => ∫ a : ℝ, w p * K p a := by
    ext p; exact (integral_const_mul (w p) (K p)).symm
  rw [hpull]
  have hwK_m : Measurable (Function.uncurry fun (p : ℝ × ℝ) (a : ℝ) => w p * K p a) :=
    ((hw_c.comp continuous_fst).measurable).mul hK_m
  exact HasBromwich2.integral_Icc hΦ hΦ_nn hwK_m X B hX hB
    (fun a ha => ⟨fun p => by rw [(hsupp a ha).1 p, mul_zero], (hsupp a ha).2⟩) hmem

private lemma HasBromwich2.mul_integral_Ioi
    {Φ : ℝ × ℝ → ℝ} (hΦ : Integrable Φ (volume.prod volume))
    (hΦ_nn : ∀ p, 0 ≤ Φ p) {c2π : ℂ}
    {w : ℝ × ℝ → ℂ} (hw_c : Continuous w)
    (K : (ℝ × ℝ) → ℝ → ℂ) (val : ℝ → ℂ) (ψ : ℝ → ℝ) (hψ_m : Measurable ψ)
    (hψ_nn : ∀ r : ℝ, 0 < r → 0 ≤ ψ r)
    (hψ_int : IntegrableOn ψ (Ioi (0 : ℝ)) volume)
    (hK_m : Measurable (fun pr : (ℝ × ℝ) × ℝ => K pr.1 pr.2))
    (hmem : ∀ r : ℝ, 0 < r → HasBromwich2 Φ c2π (fun p => w p * K p r) (val r) (ψ r)) :
    HasBromwich2 Φ c2π
      (fun p => w p * ∫ r : ℝ in Ioi (0 : ℝ), K p r)
      (∫ r : ℝ in Ioi (0 : ℝ), val r)
      (∫ r : ℝ in Ioi (0 : ℝ), ψ r) := by
  have hpull : (fun p => w p * ∫ r : ℝ in Ioi (0 : ℝ), K p r) =
      fun p => ∫ r : ℝ in Ioi (0 : ℝ), w p * K p r := by
    ext p; exact (integral_const_mul (w p) _).symm
  rw [hpull]
  have hwK_m : Measurable (Function.uncurry fun (p : ℝ × ℝ) (r : ℝ) => w p * K p r) :=
    ((hw_c.comp continuous_fst).measurable).mul hK_m
  exact HasBromwich2.integral_Ioi hΦ hΦ_nn hwK_m hψ_m hψ_nn hψ_int hmem

private lemma hasBromwich2_mode_pair_shift (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    (m1 m2 : Bool) {r q1 q2 : ℝ} (hr : 0 ≤ r) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => probe2BromwichWeight P1 P2 σ p *
        (expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) (r + q1) *
          expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) (r + q2)))
      (realMode P1 m1 (r + q1) * realMode P2 m2 (r + q2))
      (Real.exp (-r)) :=
  (hasBromwich2_mode_pair P1 P2 hσ1 m1 m2 (r + q1) (r + q2)).mono_bound
    (probe2BromwichDom_nonneg P1 P2 σ)
    (Real.exp_le_exp.mpr (by nlinarith only [hσ1, hr, hq1, hq2]))

private lemma hasBromwich2_conv1D_shift (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    (m1 m2 : Bool) {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => probe2BromwichWeight P1 P2 σ p *
        conv1D (shift1D (fun l => expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l) r)
          (shift1D (fun l => expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l) r) q)
      (conv1D (shift1D (realMode P1 m1) r) (shift1D (realMode P2 m2) r) q)
      (q * Real.exp (-r)) := by
  have hΦ := integrable_probe2BromwichDom P1 P2 hσ1
  have hΦ_nn := probe2BromwichDom_nonneg P1 P2 σ
  have hw_c := continuous_probe2BromwichWeight P1 P2 hσ1
  unfold conv1D
  refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ q (Real.exp (-r)) hq (Real.exp_nonneg _)
    ?_ ?_ ?_
  · have hc1 : Continuous (fun pa : (ℝ × ℝ) × ℝ =>
        expMode m1 ((σ : ℂ) + (pa.1.1 : ℂ) * I) (r + pa.2)) := by
      cases m1 <;> (dsimp [expMode]; fun_prop)
    have hc2 : Continuous (fun pa : (ℝ × ℝ) × ℝ =>
        expMode m2 ((σ : ℂ) + (pa.1.2 : ℂ) * I) (r + (q - pa.2))) := by
      cases m2 <;> (dsimp [expMode]; fun_prop)
    unfold shift1D
    exact (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
      hc1.measurable measurable_const).mul
      (Measurable.ite (measurableSet_Ici.preimage (measurable_const.sub measurable_snd))
        hc2.measurable measurable_const)
  · intro a ha
    by_cases ha0 : 0 ≤ a
    · have hna : ¬ (0 ≤ q - a) := fun hh => ha ⟨ha0, by linarith⟩
      exact ⟨fun _ => by rw [ite_eq_right hna, mul_zero],
        by rw [ite_eq_right hna, mul_zero]⟩
    · exact ⟨fun _ => by rw [ite_eq_right ha0, zero_mul],
        by rw [ite_eq_right ha0, zero_mul]⟩
  · intro a ha0 haq
    have hqa : 0 ≤ q - a := by linarith
    unfold shift1D
    simp only [ha0, hqa, ↓reduceIte]
    exact hasBromwich2_mode_pair_shift P1 P2 hσ1 m1 m2 hr ha0 hqa

private lemma measurable_conv1D_shift_mode (σ : ℝ) (m1 m2 : Bool) :
    Measurable (fun t : ((ℝ × ℝ) × ℝ) × ℝ =>
      conv1D
        (shift1D (fun l => expMode m1 ((σ : ℂ) + (t.1.1.1 : ℂ) * I) l) t.1.2)
        (shift1D (fun l => expMode m2 ((σ : ℂ) + (t.1.1.2 : ℂ) * I) l) t.1.2) t.2) := by
  let g : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ → ℂ := fun s =>
    (if 0 ≤ s.2 then expMode m1 ((σ : ℂ) + (s.1.1.1.1 : ℂ) * I) (s.1.1.2 + s.2) else 0) *
      (if 0 ≤ s.1.2 - s.2 then
        expMode m2 ((σ : ℂ) + (s.1.1.1.2 : ℂ) * I) (s.1.1.2 + (s.1.2 - s.2)) else 0)
  have hc1 : Continuous (fun s : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      expMode m1 ((σ : ℂ) + (s.1.1.1.1 : ℂ) * I) (s.1.1.2 + s.2)) := by
    cases m1 <;> (dsimp [expMode]; fun_prop)
  have hc2 : Continuous (fun s : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      expMode m2 ((σ : ℂ) + (s.1.1.1.2 : ℂ) * I) (s.1.1.2 + (s.1.2 - s.2))) := by
    cases m2 <;> (dsimp [expMode]; fun_prop)
  have hg : Measurable g :=
    (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
      hc1.measurable measurable_const).mul
      (Measurable.ite (measurableSet_Ici.preimage ((measurable_snd.comp measurable_fst).sub measurable_snd))
        hc2.measurable measurable_const)
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

private lemma hasBromwich2_probe2Line1C (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => probe2BromwichWeight P1 P2 σ p *
        probe2Line1C
          (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
          (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
          (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
          ξ η)
      (probe2Line1C
        (fun l => ((P1.band l : ℝ) : ℂ))
        (fun l => ((P2.band l : ℝ) : ℂ))
        (fun l => ((P2.bandDeriv l : ℝ) : ℂ)) ξ η)
      ((1 + ξ + η) ^ 3) := by
  let Φ := probe2BromwichDom P1 P2 σ
  let c2π : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2
  let w := probe2BromwichWeight P1 P2 σ
  have hΦ := integrable_probe2BromwichDom P1 P2 hσ1
  have hΦ_nn := probe2BromwichDom_nonneg P1 P2 σ
  have hw_c := continuous_probe2BromwichWeight P1 P2 hσ1
  have hnorm_half : ‖((1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hD1_pair : ∀ (m2 : Bool) {x y l2 : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ l2 →
      HasBromwich2 Φ c2π
        (fun p => w p * (expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l2 *
          probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))) x y))
        (realMode P2 m2 l2 * probe1KernelC (fun l => ((P1.band l : ℝ) : ℂ)) x y) 1 := by
    intro m2 x y l2 hx hy hl2
    have hp0a := hasBromwich2_mode_pair_shift P1 P2 hσ1 false m2 (le_refl (0 : ℝ))
      (abs_nonneg (x - y)) hl2
    have hp0b := hasBromwich2_mode_pair_shift P1 P2 hσ1 false m2 (le_refl (0 : ℝ))
      (add_nonneg hx hy) hl2
    rw [neg_zero, Real.exp_zero] at hp0a hp0b
    simp only [zero_add] at hp0a hp0b
    have h1 := hp0a.const_mul ((1 / 2 : ℝ) : ℂ)
    have h2 := hp0b.const_mul ((1 / 2 : ℝ) : ℂ)
    have hsum := (h1.add h2 hΦ).mono_bound (B₂ := 1) hΦ_nn (by rw [hnorm_half]; norm_num)
    have hK_eq : (fun p : ℝ × ℝ =>
        ((1 / 2 : ℝ) : ℂ) * (w p * (expMode false ((σ : ℂ) + (p.1 : ℂ) * I) |x - y| *
            expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l2)) +
          ((1 / 2 : ℝ) : ℂ) * (w p * (expMode false ((σ : ℂ) + (p.1 : ℂ) * I) (x + y) *
            expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l2))) =
        fun p => w p * (expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l2 *
          probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))) x y) := by
      ext p; cases m2 <;> (dsimp [probe1KernelC, expMode]; ring)
    have hv_eq :
        ((1 / 2 : ℝ) : ℂ) * (realMode P1 false |x - y| * realMode P2 m2 l2) +
          ((1 / 2 : ℝ) : ℂ) * (realMode P1 false (x + y) * realMode P2 m2 l2) =
        realMode P2 m2 l2 * probe1KernelC (fun l => ((P1.band l : ℝ) : ℂ)) x y := by
      cases m2 <;> (dsimp [probe1KernelC, realMode]; ring)
    rwa [hK_eq, hv_eq] at hsum
  unfold probe2Line1C
  have h1a : HasBromwich2 Φ c2π
      (fun p => w p * conv1Dx (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
        (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))) ξ η)
      (conv1Dx (fun l => ((P2.band l : ℝ) : ℂ))
        (probe1KernelC (fun l => ((P1.band l : ℝ) : ℂ))) ξ η) (ξ * 1) := by
    unfold conv1Dx
    refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ ξ 1 hξ zero_le_one ?_ ?_ ?_
    · refine (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
        (by fun_prop : Continuous fun pa : (ℝ × ℝ) × ℝ =>
          Complex.exp (-(pa.2 : ℂ) * ((σ : ℂ) + (pa.1.2 : ℂ) * I))).measurable
        measurable_const).mul ?_
      exact Measurable.ite
        ((measurableSet_Ici.preimage (measurable_const.sub measurable_snd)).inter
          (MeasurableSet.const (0 ≤ η)))
        (by unfold probe1KernelC; fun_prop : Continuous fun pa : (ℝ × ℝ) × ℝ =>
          probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (pa.1.1 : ℂ) * I)))
            (ξ - pa.2) η).measurable
        measurable_const
    · intro a ha
      by_cases ha0 : 0 ≤ a
      · have hna : ¬ (0 ≤ ξ - a ∧ 0 ≤ η) := fun hh => ha ⟨ha0, by linarith [hh.1]⟩
        exact ⟨fun _ => by rw [ite_eq_right hna, mul_zero],
          by rw [ite_eq_right hna, mul_zero]⟩
      · exact ⟨fun _ => by rw [ite_eq_right ha0, zero_mul],
          by rw [ite_eq_right ha0, zero_mul]⟩
    · intro a ha0 haξ
      have hξa : 0 ≤ ξ - a := by linarith
      simp only [ha0, hξa, hη, and_self, ↓reduceIte]
      simpa [expMode, realMode] using hD1_pair false hξa hη ha0
  have h1b : HasBromwich2 Φ c2π
      (fun p => w p * conv1Dy (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
        (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))) ξ η)
      (conv1Dy (fun l => ((P2.band l : ℝ) : ℂ))
        (probe1KernelC (fun l => ((P1.band l : ℝ) : ℂ))) ξ η) (η * 1) := by
    unfold conv1Dy
    refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ η 1 hη zero_le_one ?_ ?_ ?_
    · refine (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
        (by fun_prop : Continuous fun pb : (ℝ × ℝ) × ℝ =>
          Complex.exp (-(pb.2 : ℂ) * ((σ : ℂ) + (pb.1.2 : ℂ) * I))).measurable
        measurable_const).mul ?_
      exact Measurable.ite
        ((MeasurableSet.const (0 ≤ ξ)).inter
          (measurableSet_Ici.preimage (measurable_const.sub measurable_snd)))
        (by unfold probe1KernelC; fun_prop : Continuous fun pb : (ℝ × ℝ) × ℝ =>
          probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (pb.1.1 : ℂ) * I)))
            ξ (η - pb.2)).measurable
        measurable_const
    · intro b hb
      by_cases hb0 : 0 ≤ b
      · have hnb : ¬ (0 ≤ ξ ∧ 0 ≤ η - b) := fun hh => hb ⟨hb0, by linarith [hh.2]⟩
        exact ⟨fun _ => by rw [ite_eq_right hnb, mul_zero],
          by rw [ite_eq_right hnb, mul_zero]⟩
      · exact ⟨fun _ => by rw [ite_eq_right hb0, zero_mul],
          by rw [ite_eq_right hb0, zero_mul]⟩
    · intro b hb0 hbη
      have hηb : 0 ≤ η - b := by linarith
      simp only [hb0, hξ, hηb, and_self, ↓reduceIte]
      simpa [expMode, realMode] using hD1_pair false hξ hηb hb0
  have h1c : HasBromwich2 Φ c2π
      (fun p => w p * conv2D
        (sumArg2D fun l => -((σ : ℂ) + (p.2 : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
        (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))) ξ η)
      (conv2D (sumArg2D fun l => ((P2.bandDeriv l : ℝ) : ℂ))
        (probe1KernelC (fun l => ((P1.band l : ℝ) : ℂ))) ξ η) (ξ * (η * 1)) := by
    unfold conv2D
    let g2 : ((ℝ × ℝ) × ℝ) × ℝ → ℂ := fun t =>
      (if 0 ≤ t.1.2 ∧ 0 ≤ t.2 then
        -((σ : ℂ) + (t.1.1.2 : ℂ) * I) *
          Complex.exp (-((t.1.2 + t.2 : ℝ) : ℂ) * ((σ : ℂ) + (t.1.1.2 : ℂ) * I)) else 0) *
      (if 0 ≤ ξ - t.1.2 ∧ 0 ≤ η - t.2 then
        probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t.1.1.1 : ℂ) * I)))
          (ξ - t.1.2) (η - t.2) else 0)
    have hg2_m : Measurable g2 := by
      have hs1 : MeasurableSet {t : ((ℝ × ℝ) × ℝ) × ℝ | 0 ≤ t.1.2 ∧ 0 ≤ t.2} :=
        (measurableSet_Ici.preimage (measurable_snd.comp measurable_fst)).inter
          (measurableSet_Ici.preimage measurable_snd)
      have hs2 : MeasurableSet {t : ((ℝ × ℝ) × ℝ) × ℝ | 0 ≤ ξ - t.1.2 ∧ 0 ≤ η - t.2} :=
        (measurableSet_Ici.preimage (measurable_const.sub (measurable_snd.comp measurable_fst))).inter
          (measurableSet_Ici.preimage (measurable_const.sub measurable_snd))
      refine (Measurable.ite hs1
        (by fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × ℝ =>
          -((σ : ℂ) + (t.1.1.2 : ℂ) * I) *
            Complex.exp (-((t.1.2 + t.2 : ℝ) : ℂ) * ((σ : ℂ) + (t.1.1.2 : ℂ) * I))).measurable
        measurable_const).mul ?_
      exact Measurable.ite hs2
        (by unfold probe1KernelC; fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × ℝ =>
          probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t.1.1.1 : ℂ) * I)))
            (ξ - t.1.2) (η - t.2)).measurable
        measurable_const
    refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ ξ (η * 1) hξ
      (mul_nonneg hη zero_le_one) ?_ ?_ ?_
    · exact (hg2_m.stronglyMeasurable.integral_prod_right').measurable
    · intro a ha
      by_cases ha0 : 0 ≤ a
      · have hna : ∀ b : ℝ, ¬ (0 ≤ ξ - a ∧ 0 ≤ η - b) :=
          fun _ hh => ha ⟨ha0, by linarith [hh.1]⟩
        exact ⟨fun _ => integral_eq_zero_of_ae (Eventually.of_forall fun b => by
          dsimp only; rw [ite_eq_right (hna b), mul_zero]; rfl),
          integral_eq_zero_of_ae (Eventually.of_forall fun b => by
          dsimp only; rw [ite_eq_right (hna b), mul_zero]; rfl)⟩
      · have hna0 : ∀ b : ℝ, ¬ (0 ≤ a ∧ 0 ≤ b) := fun _ hh => ha0 hh.1
        exact ⟨fun _ => integral_eq_zero_of_ae (Eventually.of_forall fun b => by
          dsimp only; rw [ite_eq_right (hna0 b), zero_mul]; rfl),
          integral_eq_zero_of_ae (Eventually.of_forall fun b => by
          dsimp only; rw [ite_eq_right (hna0 b), zero_mul]; rfl)⟩
    · intro a ha0 haξ
      have hξa : 0 ≤ ξ - a := by linarith
      refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ η 1 hη zero_le_one ?_ ?_ ?_
      · exact measurable_comp_eq hg2_m
          (by fun_prop : Continuous fun pb : (ℝ × ℝ) × ℝ => ((pb.1, a), pb.2)).measurable
          (fun _ => rfl)
      · intro b hb
        by_cases hb0 : 0 ≤ b
        · have hnb : ¬ (0 ≤ ξ - a ∧ 0 ≤ η - b) := fun hh => hb ⟨hb0, by linarith [hh.2]⟩
          exact ⟨fun _ => by rw [ite_eq_right hnb, mul_zero],
            by rw [ite_eq_right hnb, mul_zero]⟩
        · have hnb0 : ¬ (0 ≤ a ∧ 0 ≤ b) := fun hh => hb0 hh.2
          exact ⟨fun _ => by rw [ite_eq_right hnb0, zero_mul],
            by rw [ite_eq_right hnb0, zero_mul]⟩
      · intro b hb0 hbη
        have hηb : 0 ≤ η - b := by linarith
        unfold sumArg2D
        simp only [ha0, hb0, hξa, hηb, and_self, ↓reduceIte]
        simpa [expMode, realMode] using hD1_pair true hξa hηb (add_nonneg ha0 hb0)
  have hB1 : ξ * 1 + η * 1 + ξ * (η * 1) ≤ (1 + ξ + η) ^ 3 := by
    apply le_of_sub_nonneg
    have hpoly : (1 + ξ + η) ^ 3 - (ξ * 1 + η * 1 + ξ * (η * 1)) =
        1 + 2 * ξ + 2 * η + 3 * ξ ^ 2 + 5 * (ξ * η) + 3 * η ^ 2 +
          ξ ^ 3 + 3 * (ξ ^ 2 * η) + 3 * (ξ * η ^ 2) + η ^ 3 := by ring
    rw [hpoly]; positivity
  have hsum := ((h1a.add h1b hΦ).add h1c hΦ).mono_bound (B₂ := (1 + ξ + η) ^ 3) hΦ_nn hB1
  have hK_eq : (fun p : ℝ × ℝ =>
      w p * conv1Dx (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
          (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))) ξ η +
        w p * conv1Dy (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
          (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))) ξ η +
        w p * conv2D
          (sumArg2D fun l => -((σ : ℂ) + (p.2 : ℂ) * I) *
            Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
          (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))) ξ η) =
      fun p => w p *
        (conv1Dx (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))) ξ η +
          conv1Dy (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))) ξ η +
          conv2D
            (sumArg2D fun l => -((σ : ℂ) + (p.2 : ℂ) * I) *
              Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))) ξ η) := by
    ext p; ring
  rwa [hK_eq] at hsum

private lemma hasBromwich2_probe2Line2C (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => probe2BromwichWeight P1 P2 σ p *
        probe2Line2C
          (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
          (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
          ξ η)
      (probe2Line2C
        (fun l => ((P1.bandDeriv l : ℝ) : ℂ))
        (fun l => ((P2.bandDeriv l : ℝ) : ℂ)) ξ η)
      (2 * (1 + ξ + η) ^ 3) := by
  let Φ := probe2BromwichDom P1 P2 σ
  let c2π : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2
  let w := probe2BromwichWeight P1 P2 σ
  let du : (ℝ × ℝ) → ℝ → ℂ := fun p l =>
    -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))
  let dv : (ℝ × ℝ) → ℝ → ℂ := fun p l =>
    -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))
  let bp1C : ℝ → ℂ := fun l => ((P1.bandDeriv l : ℝ) : ℂ)
  let bp2C : ℝ → ℂ := fun l => ((P2.bandDeriv l : ℝ) : ℂ)
  have hΦ := integrable_probe2BromwichDom P1 P2 hσ1
  have hΦ_nn := probe2BromwichDom_nonneg P1 P2 σ
  have hw_c := continuous_probe2BromwichWeight P1 P2 hσ1
  have hnorm_nqtr : ‖(-((1 / 4 : ℝ) : ℂ))‖ = (1 / 4 : ℝ) := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hcm1_cert : ∀ {z q : ℝ}, 0 ≤ z → 0 ≤ q →
      HasBromwich2 Φ c2π
        (fun p => w p * corrMinConv1D (du p) (dv p) z q)
        (corrMinConv1D bp1C bp2C z q) q := by
    intro z q hz hq
    unfold corrMinConv1D
    have hpsi_int : IntegrableOn (fun r : ℝ => q * (r * Real.exp (-r))) (Ioi (0 : ℝ)) volume :=
      integrableOn_Ioi_real_mul_exp_neg_one.const_mul q
    have hm1 : Measurable (fun pr : (ℝ × ℝ) × ℝ => ((min pr.2 z : ℝ) : ℂ)) :=
      (by fun_prop : Continuous fun pr : (ℝ × ℝ) × ℝ => ((min pr.2 z : ℝ) : ℂ)).measurable
    have hm2 : Measurable (fun pr : (ℝ × ℝ) × ℝ => conv1D (shift1D (du pr.1) pr.2) (shift1D (dv pr.1) pr.2) q) :=
      measurable_comp_eq (measurable_conv1D_shift_mode σ true true)
        (by fun_prop : Continuous fun pr : (ℝ × ℝ) × ℝ => (pr, q)).measurable
        (fun _ => rfl)
    have h1 := HasBromwich2.mul_integral_Ioi hΦ hΦ_nn hw_c
      (fun p r => ((min r z : ℝ) : ℂ) * conv1D (shift1D (du p) r) (shift1D (dv p) r) q)
      (fun r => ((min r z : ℝ) : ℂ) * conv1D (shift1D bp1C r) (shift1D bp2C r) q)
      (fun r => q * (r * Real.exp (-r)))
      (by fun_prop : Continuous fun r : ℝ => q * (r * Real.exp (-r))).measurable
      (fun r hr => mul_nonneg hq (mul_nonneg hr.le (Real.exp_nonneg _)))
      hpsi_int (hm1.mul hm2)
      (fun r hr => by
        have hc := (hasBromwich2_conv1D_shift P1 P2 hσ1 true true hr.le hq).const_mul
          ((min r z : ℝ) : ℂ)
        dsimp [expMode, realMode] at hc
        have hmin_nn : 0 ≤ min r z := le_min hr.le hz
        have hmin_le : min r z ≤ r := min_le_left r z
        have hB_le : ‖((min r z : ℝ) : ℂ)‖ * (q * Real.exp (-r)) ≤ q * (r * Real.exp (-r)) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hmin_nn]
          nlinarith [mul_nonneg hq (Real.exp_nonneg (-r)), hmin_le]
        have hc' := hc.mono_bound (B₂ := q * (r * Real.exp (-r))) hΦ_nn hB_le
        have hK_eq : (fun p => ((min r z : ℝ) : ℂ) *
            (w p * conv1D (shift1D (du p) r) (shift1D (dv p) r) q)) =
            fun p => w p * (((min r z : ℝ) : ℂ) *
              conv1D (shift1D (du p) r) (shift1D (dv p) r) q) := by ext p; ring
        rwa [hK_eq] at hc')
    have hpsi_val : (∫ r : ℝ in Ioi (0 : ℝ), q * (r * Real.exp (-r))) = q := by
      rw [integral_const_mul, integral_Ioi_real_mul_exp_neg_one, mul_one]
    rwa [hpsi_val] at h1
  unfold probe2Line2C
  have ht1 : HasBromwich2 Φ c2π
      (fun p => if 0 ≤ η ∧ 0 ≤ ξ - η then w p * corrMinConv1D (du p) (dv p) η (ξ - η) else 0)
      (if 0 ≤ η ∧ 0 ≤ ξ - η then corrMinConv1D bp1C bp2C η (ξ - η) else 0) (ξ + η) :=
    HasBromwich2.ite_prop hΦ_nn _ (add_nonneg hξ hη) fun h =>
      (hcm1_cert h.1 h.2).mono_bound hΦ_nn (by linarith only [hξ, hη])
  have ht2 : HasBromwich2 Φ c2π
      (fun p => if 0 ≤ ξ ∧ 0 < η - ξ then w p * corrMinConv1D (du p) (dv p) ξ (η - ξ) else 0)
      (if 0 ≤ ξ ∧ 0 < η - ξ then corrMinConv1D bp1C bp2C ξ (η - ξ) else 0) (ξ + η) :=
    HasBromwich2.ite_prop hΦ_nn _ (add_nonneg hξ hη) fun h =>
      (hcm1_cert h.1 h.2.le).mono_bound hΦ_nn (by linarith only [hξ, hη])
  have ht3 : HasBromwich2 Φ c2π
      (fun p => w p * ∫ z : ℝ,
        if 0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z then
          corrMinSymTensor (du p) (dv p) z (ξ - z) (η - z) else 0)
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z then
        corrMinSymTensor bp1C bp2C z (ξ - z) (η - z) else 0) (ξ * 2) := by
    let g_raw : ((ℝ × ℝ) × ℝ) × ℝ → ℂ := fun t =>
      ((min t.2 t.1.2 : ℝ) : ℂ) *
        (du t.1.1 (t.2 + (ξ - t.1.2)) * dv t.1.1 (t.2 + (η - t.1.2)) +
          dv t.1.1 (t.2 + (ξ - t.1.2)) * du t.1.1 (t.2 + (η - t.1.2)))
    have hgraw_c : Continuous g_raw := by dsimp [g_raw, du, dv]; fun_prop
    have hcm2_pz : Measurable (fun pz : (ℝ × ℝ) × ℝ =>
        corrMinSymTensor (du pz.1) (dv pz.1) pz.2 (ξ - pz.2) (η - pz.2)) := by
      unfold corrMinSymTensor
      exact measurable_param_integral_Ioi ((ℝ × ℝ) × ℝ) hgraw_c.measurable
    refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ ξ 2 hξ (by norm_num) ?_ ?_ ?_
    · have hs : MeasurableSet {pz : (ℝ × ℝ) × ℝ | 0 ≤ pz.2 ∧ 0 ≤ ξ - pz.2 ∧ 0 ≤ η - pz.2} :=
        (measurableSet_Ici.preimage measurable_snd).inter
          ((measurableSet_Ici.preimage (measurable_const.sub measurable_snd)).inter
            (measurableSet_Ici.preimage (measurable_const.sub measurable_snd)))
      exact Measurable.ite hs hcm2_pz measurable_const
    · intro z hz
      have hnz : ¬ (0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z) :=
        fun hh => hz ⟨hh.1, by linarith [hh.2.1]⟩
      exact ⟨fun _ => by rw [ite_eq_right hnz], by rw [ite_eq_right hnz]⟩
    · intro z hz0 hzξ
      by_cases hηz : 0 ≤ η - z
      · have hξz : 0 ≤ ξ - z := by linarith
        simp only [hz0, hξz, hηz, and_self, ↓reduceIte]
        unfold corrMinSymTensor
        have hKr_m : Measurable (fun pr : (ℝ × ℝ) × ℝ =>
            ((min pr.2 z : ℝ) : ℂ) *
              (du pr.1 (pr.2 + (ξ - z)) * dv pr.1 (pr.2 + (η - z)) +
                dv pr.1 (pr.2 + (ξ - z)) * du pr.1 (pr.2 + (η - z)))) :=
          (by dsimp [du, dv]; fun_prop : Continuous _).measurable
        have hi := HasBromwich2.mul_integral_Ioi hΦ hΦ_nn hw_c
          (fun p r => ((min r z : ℝ) : ℂ) *
            (du p (r + (ξ - z)) * dv p (r + (η - z)) +
              dv p (r + (ξ - z)) * du p (r + (η - z))))
          (fun r => ((min r z : ℝ) : ℂ) *
            (bp1C (r + (ξ - z)) * bp2C (r + (η - z)) +
              bp2C (r + (ξ - z)) * bp1C (r + (η - z))))
          (fun r => 2 * (r * Real.exp (-r)))
          (by fun_prop : Continuous fun r : ℝ => 2 * (r * Real.exp (-r))).measurable
          (fun r _ => by positivity)
          (integrableOn_Ioi_real_mul_exp_neg_one.const_mul 2)
          hKr_m
          (fun r hr => by
            have hp1 := hasBromwich2_mode_pair_shift P1 P2 hσ1 true true hr.le hξz hηz
            have hp2 := hasBromwich2_mode_pair_shift P1 P2 hσ1 true true hr.le hηz hξz
            dsimp [expMode, realMode] at hp1 hp2
            change HasBromwich2 Φ c2π
              (fun p => w p * (du p (r + (ξ - z)) * dv p (r + (η - z))))
              (bp1C (r + (ξ - z)) * bp2C (r + (η - z))) (Real.exp (-r)) at hp1
            change HasBromwich2 Φ c2π
              (fun p => w p * (du p (r + (η - z)) * dv p (r + (ξ - z))))
              (bp1C (r + (η - z)) * bp2C (r + (ξ - z))) (Real.exp (-r)) at hp2
            have hp2' : HasBromwich2 Φ c2π
                (fun p => w p * (dv p (r + (ξ - z)) * du p (r + (η - z))))
                (bp2C (r + (ξ - z)) * bp1C (r + (η - z))) (Real.exp (-r)) := by
              have hK2 : (fun p => w p * (du p (r + (η - z)) * dv p (r + (ξ - z)))) =
                  fun p => w p * (dv p (r + (ξ - z)) * du p (r + (η - z))) := by ext p; ring
              have hv2 : bp1C (r + (η - z)) * bp2C (r + (ξ - z)) =
                  bp2C (r + (ξ - z)) * bp1C (r + (η - z)) := by ring
              rwa [hK2, hv2] at hp2
            have hsum_r := ((hp1.add hp2' hΦ).const_mul ((min r z : ℝ) : ℂ)).mono_bound
              (B₂ := 2 * (r * Real.exp (-r))) hΦ_nn
              (by
                have hmin_nn : 0 ≤ min r z := le_min hr.le hz0
                have hmin_le : min r z ≤ r := min_le_left r z
                rw [Complex.norm_real, Real.norm_of_nonneg hmin_nn]
                nlinarith [Real.exp_nonneg (-r), hmin_le])
            have hKr_eq : (fun p => ((min r z : ℝ) : ℂ) *
                (w p * (du p (r + (ξ - z)) * dv p (r + (η - z))) +
                  w p * (dv p (r + (ξ - z)) * du p (r + (η - z))))) =
                fun p => w p * (((min r z : ℝ) : ℂ) *
                  (du p (r + (ξ - z)) * dv p (r + (η - z)) +
                    dv p (r + (ξ - z)) * du p (r + (η - z)))) := by ext p; ring
            rwa [hKr_eq] at hsum_r)
        have hpsi_val : (∫ r : ℝ in Ioi (0 : ℝ), 2 * (r * Real.exp (-r))) = 2 := by
          rw [integral_const_mul, integral_Ioi_real_mul_exp_neg_one, mul_one]
        rwa [hpsi_val] at hi
      · have hnz : ¬ (0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z) := fun hh => hηz hh.2.2
        simp only [hnz, ↓reduceIte, mul_zero]
        exact (HasBromwich2.zero Φ c2π).mono_bound hΦ_nn (by norm_num)
  have hB2 : ‖(-((1 / 4 : ℝ) : ℂ))‖ * ((ξ + η) + (ξ + η) + ξ * 2) ≤ 2 * (1 + ξ + η) ^ 3 := by
    rw [hnorm_nqtr]
    apply le_of_sub_nonneg
    have hpoly : 2 * (1 + ξ + η) ^ 3 - (1 / 4) * ((ξ + η) + (ξ + η) + ξ * 2) =
        2 + 5 * ξ + (11 / 2) * η + 6 * ξ ^ 2 + 12 * (ξ * η) + 6 * η ^ 2 +
          2 * ξ ^ 3 + 6 * (ξ ^ 2 * η) + 6 * (ξ * η ^ 2) + 2 * η ^ 3 := by ring
    rw [hpoly]; positivity
  have hcomb := (((ht1.add ht2 hΦ).sub ht3 hΦ).const_mul (-((1 / 4 : ℝ) : ℂ))).mono_bound
    (B₂ := 2 * (1 + ξ + η) ^ 3) hΦ_nn hB2
  have hK_eq : (fun p => -((1 / 4 : ℝ) : ℂ) *
      (((if 0 ≤ η ∧ 0 ≤ ξ - η then w p * corrMinConv1D (du p) (dv p) η (ξ - η) else 0) +
        (if 0 ≤ ξ ∧ 0 < η - ξ then w p * corrMinConv1D (du p) (dv p) ξ (η - ξ) else 0)) -
        w p * ∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z then
          corrMinSymTensor (du p) (dv p) z (ξ - z) (η - z) else 0)) =
      fun p => w p * (-((1 / 4 : ℝ) : ℂ) *
        ((if 0 ≤ η ∧ 0 ≤ ξ - η then corrMinConv1D (du p) (dv p) η (ξ - η) else 0) +
          (if 0 ≤ ξ ∧ 0 < η - ξ then corrMinConv1D (du p) (dv p) ξ (η - ξ) else 0) -
          ∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z then
            corrMinSymTensor (du p) (dv p) z (ξ - z) (η - z) else 0)) := by
    ext p
    by_cases h1 : 0 ≤ η ∧ 0 ≤ ξ - η <;> by_cases h2 : 0 ≤ ξ ∧ 0 < η - ξ <;>
      simp only [h1, h2, and_self, ↓reduceIte] <;> ring
  rwa [hK_eq] at hcomb

private lemma hasBromwich2_conv1Dx_sum_r (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    (m1 m2 : Bool) (swapOrder : Bool) {r q1 q2 : ℝ} (hr : 0 ≤ r) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => probe2BromwichWeight P1 P2 σ p *
        (if swapOrder then
          conv1Dx (shift1D (fun l => expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l) r)
            (sumArg2D (shift1D (fun l => expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l) r)) q1 q2
        else
          conv1Dx (shift1D (fun l => expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l) r)
            (sumArg2D (shift1D (fun l => expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l) r)) q1 q2))
      (if swapOrder then
        conv1Dx (shift1D (realMode P2 m2) r) (sumArg2D (shift1D (realMode P1 m1) r)) q1 q2
      else
        conv1Dx (shift1D (realMode P1 m1) r) (sumArg2D (shift1D (realMode P2 m2) r)) q1 q2)
      (q1 * Real.exp (-r)) := by
  have hΦ := integrable_probe2BromwichDom P1 P2 hσ1
  have hΦ_nn := probe2BromwichDom_nonneg P1 P2 σ
  have hw_c := continuous_probe2BromwichWeight P1 P2 hσ1
  cases swapOrder with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold conv1Dx
    refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ q1 (Real.exp (-r)) hq1
      (Real.exp_nonneg _) ?_ ?_ ?_
    · have hc1 : Continuous (fun pa : (ℝ × ℝ) × ℝ =>
          expMode m1 ((σ : ℂ) + (pa.1.1 : ℂ) * I) (r + pa.2)) := by
        cases m1 <;> (dsimp [expMode]; fun_prop)
      have hc2 : Continuous (fun pa : (ℝ × ℝ) × ℝ =>
          expMode m2 ((σ : ℂ) + (pa.1.2 : ℂ) * I) (r + (q1 - pa.2 + q2))) := by
        cases m2 <;> (dsimp [expMode]; fun_prop)
      unfold shift1D sumArg2D
      exact (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
        hc1.measurable measurable_const).mul
        (Measurable.ite ((measurableSet_Ici.preimage (measurable_const.sub measurable_snd)).inter
            (MeasurableSet.const (0 ≤ q2)))
          hc2.measurable measurable_const)
    · intro a ha
      by_cases ha0 : 0 ≤ a
      · have hna : ¬ (0 ≤ q1 - a ∧ 0 ≤ q2) := fun hh => ha ⟨ha0, by linarith [hh.1]⟩
        exact ⟨fun _ => by rw [ite_eq_right hna, mul_zero],
          by rw [ite_eq_right hna, mul_zero]⟩
      · exact ⟨fun _ => by rw [ite_eq_right ha0, zero_mul],
          by rw [ite_eq_right ha0, zero_mul]⟩
    · intro a ha0 haq1
      have hq1a : 0 ≤ q1 - a := by linarith
      unfold shift1D sumArg2D
      simp only [ha0, hq1a, hq2, and_self, ↓reduceIte]
      exact hasBromwich2_mode_pair_shift P1 P2 hσ1 m1 m2 hr ha0 (add_nonneg hq1a hq2)
  | true =>
    simp only [↓reduceIte]
    unfold conv1Dx
    refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ q1 (Real.exp (-r)) hq1
      (Real.exp_nonneg _) ?_ ?_ ?_
    · have hc2 : Continuous (fun pa : (ℝ × ℝ) × ℝ =>
          expMode m2 ((σ : ℂ) + (pa.1.2 : ℂ) * I) (r + pa.2)) := by
        cases m2 <;> (dsimp [expMode]; fun_prop)
      have hc1 : Continuous (fun pa : (ℝ × ℝ) × ℝ =>
          expMode m1 ((σ : ℂ) + (pa.1.1 : ℂ) * I) (r + (q1 - pa.2 + q2))) := by
        cases m1 <;> (dsimp [expMode]; fun_prop)
      unfold shift1D sumArg2D
      exact (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
        hc2.measurable measurable_const).mul
        (Measurable.ite ((measurableSet_Ici.preimage (measurable_const.sub measurable_snd)).inter
            (MeasurableSet.const (0 ≤ q2)))
          hc1.measurable measurable_const)
    · intro a ha
      by_cases ha0 : 0 ≤ a
      · have hna : ¬ (0 ≤ q1 - a ∧ 0 ≤ q2) := fun hh => ha ⟨ha0, by linarith [hh.1]⟩
        exact ⟨fun _ => by rw [ite_eq_right hna, mul_zero],
          by rw [ite_eq_right hna, mul_zero]⟩
      · exact ⟨fun _ => by rw [ite_eq_right ha0, zero_mul],
          by rw [ite_eq_right ha0, zero_mul]⟩
    · intro a ha0 haq1
      have hq1a : 0 ≤ q1 - a := by linarith
      unfold shift1D sumArg2D
      simp only [ha0, hq1a, hq2, and_self, ↓reduceIte]
      have hp := hasBromwich2_mode_pair_shift P1 P2 hσ1 m1 m2 hr (add_nonneg hq1a hq2) ha0
      have hK_eq : (fun p : ℝ × ℝ =>
          probe2BromwichWeight P1 P2 σ p *
            (expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) (r + (q1 - a + q2)) *
              expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) (r + a))) =
          fun p => probe2BromwichWeight P1 P2 σ p *
            (expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) (r + a) *
              expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) (r + (q1 - a + q2))) := by ext p; ring
      have hv_eq : realMode P1 m1 (r + (q1 - a + q2)) * realMode P2 m2 (r + a) =
          realMode P2 m2 (r + a) * realMode P1 m1 (r + (q1 - a + q2)) := by ring
      rwa [hK_eq, hv_eq] at hp

private lemma hasBromwich2_conv1Dy_sum_r (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    (m1 m2 : Bool) (swapOrder : Bool) {r q1 q2 : ℝ} (hr : 0 ≤ r) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => probe2BromwichWeight P1 P2 σ p *
        (if swapOrder then
          conv1Dy (shift1D (fun l => expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l) r)
            (sumArg2D (shift1D (fun l => expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l) r)) q1 q2
        else
          conv1Dy (shift1D (fun l => expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l) r)
            (sumArg2D (shift1D (fun l => expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l) r)) q1 q2))
      (if swapOrder then
        conv1Dy (shift1D (realMode P2 m2) r) (sumArg2D (shift1D (realMode P1 m1) r)) q1 q2
      else
        conv1Dy (shift1D (realMode P1 m1) r) (sumArg2D (shift1D (realMode P2 m2) r)) q1 q2)
      (q2 * Real.exp (-r)) := by
  have hsum_sym : ∀ (f : ℝ → ℂ), swap2D (sumArg2D f) = sumArg2D f := by
    intro f; ext a b; unfold swap2D sumArg2D; rw [add_comm]
  cases swapOrder with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp_rw [conv1Dy_eq_swap2D_conv1Dx, swap2D, hsum_sym]
    exact hasBromwich2_conv1Dx_sum_r P1 P2 hσ1 m1 m2 false hr hq2 hq1
  | true =>
    simp only [↓reduceIte]
    simp_rw [conv1Dy_eq_swap2D_conv1Dx, swap2D, hsum_sym]
    exact hasBromwich2_conv1Dx_sum_r P1 P2 hσ1 m1 m2 true hr hq2 hq1

private lemma hasBromwich2_probe2H2dC_shift (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {r q1 q2 : ℝ} (hr : 0 ≤ r) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => probe2BromwichWeight P1 P2 σ p *
        probe2H2dC
          (shift1D (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))) r)
          (shift1D (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) *
            Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))) r)
          (shift1D (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))) r)
          (shift1D (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) *
            Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))) r) q1 q2)
      (probe2H2dC
        (shift1D (fun l => ((P1.band l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((P1.bandDeriv l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((P2.band l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((P2.bandDeriv l : ℝ) : ℂ)) r) q1 q2)
      ((1 + q1 + q2) * Real.exp (-r)) := by
  let Φ := probe2BromwichDom P1 P2 σ
  let c2π : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2
  let w := probe2BromwichWeight P1 P2 σ
  let eu : (ℝ × ℝ) → ℝ → ℂ := fun p l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))
  let du : (ℝ × ℝ) → ℝ → ℂ := fun p l =>
    -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))
  let ev : (ℝ × ℝ) → ℝ → ℂ := fun p l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))
  let dv : (ℝ × ℝ) → ℝ → ℂ := fun p l =>
    -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))
  let b1C : ℝ → ℂ := fun l => ((P1.band l : ℝ) : ℂ)
  let bp1C : ℝ → ℂ := fun l => ((P1.bandDeriv l : ℝ) : ℂ)
  let b2C : ℝ → ℂ := fun l => ((P2.band l : ℝ) : ℂ)
  let bp2C : ℝ → ℂ := fun l => ((P2.bandDeriv l : ℝ) : ℂ)
  have hΦ := integrable_probe2BromwichDom P1 P2 hσ1
  have hΦ_nn := probe2BromwichDom_nonneg P1 P2 σ
  have hnorm_nhalf : ‖(-((1 / 2 : ℝ) : ℂ))‖ = (1 / 2 : ℝ) := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hnorm_qtr : ‖((1 / 4 : ℝ) : ℂ)‖ = (1 / 4 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  unfold probe2H2dC tensor2D
  have ht0a : HasBromwich2 Φ c2π
      (fun p => w p * (shift1D (ev p) r q1 * shift1D (du p) r q2))
      (shift1D b2C r q1 * shift1D bp1C r q2) (Real.exp (-r)) := by
    unfold shift1D
    have hp := hasBromwich2_mode_pair_shift P1 P2 hσ1 true false hr hq2 hq1
    dsimp [expMode, realMode] at hp
    change HasBromwich2 Φ c2π (fun p => w p * (du p (r + q2) * ev p (r + q1)))
      (bp1C (r + q2) * b2C (r + q1)) (Real.exp (-r)) at hp
    have hK : (fun p => w p * (du p (r + q2) * ev p (r + q1))) =
        fun p => w p * (ev p (r + q1) * du p (r + q2)) := by ext p; ring
    have hv : bp1C (r + q2) * b2C (r + q1) = b2C (r + q1) * bp1C (r + q2) := by ring
    rwa [hK, hv] at hp
  have ht0b : HasBromwich2 Φ c2π
      (fun p => w p * (shift1D (dv p) r q1 * shift1D (eu p) r q2))
      (shift1D bp2C r q1 * shift1D b1C r q2) (Real.exp (-r)) := by
    unfold shift1D
    have hp := hasBromwich2_mode_pair_shift P1 P2 hσ1 false true hr hq2 hq1
    dsimp [expMode, realMode] at hp
    change HasBromwich2 Φ c2π (fun p => w p * (eu p (r + q2) * dv p (r + q1)))
      (b1C (r + q2) * bp2C (r + q1)) (Real.exp (-r)) at hp
    have hK : (fun p => w p * (eu p (r + q2) * dv p (r + q1))) =
        fun p => w p * (dv p (r + q1) * eu p (r + q2)) := by ext p; ring
    have hv : b1C (r + q2) * bp2C (r + q1) = bp2C (r + q1) * b1C (r + q2) := by ring
    rwa [hK, hv] at hp
  have hcx1 := hasBromwich2_conv1Dx_sum_r P1 P2 hσ1 true true false hr hq1 hq2
  have hcx2 := hasBromwich2_conv1Dx_sum_r P1 P2 hσ1 true true true hr hq1 hq2
  have hcy1 := hasBromwich2_conv1Dy_sum_r P1 P2 hσ1 true true true hr hq1 hq2
  have hcy2 := hasBromwich2_conv1Dy_sum_r P1 P2 hσ1 true true false hr hq1 hq2
  dsimp [expMode, realMode] at hcx1 hcx2 hcy1 hcy2
  have htot :=
    (((((ht0a.add ht0b hΦ).const_mul (-((1 / 2 : ℝ) : ℂ))).add
      ((hcx1.sub hcx2 hΦ).const_mul ((1 / 4 : ℝ) : ℂ)) hΦ).add
      ((hcy1.sub hcy2 hΦ).const_mul ((1 / 4 : ℝ) : ℂ)) hΦ)).mono_bound
      (B₂ := (1 + q1 + q2) * Real.exp (-r)) hΦ_nn
      (by rw [hnorm_nhalf, hnorm_qtr]; nlinarith [Real.exp_nonneg (-r), hq1, hq2])
  have hK : (fun p =>
      -((1 / 2 : ℝ) : ℂ) * (w p * (shift1D (ev p) r q1 * shift1D (du p) r q2) +
          w p * (shift1D (dv p) r q1 * shift1D (eu p) r q2)) +
        ((1 / 4 : ℝ) : ℂ) *
          (w p * conv1Dx (shift1D (du p) r) (sumArg2D (shift1D (dv p) r)) q1 q2 -
            w p * conv1Dx (shift1D (dv p) r) (sumArg2D (shift1D (du p) r)) q1 q2) +
        ((1 / 4 : ℝ) : ℂ) *
          (w p * conv1Dy (shift1D (dv p) r) (sumArg2D (shift1D (du p) r)) q1 q2 -
            w p * conv1Dy (shift1D (du p) r) (sumArg2D (shift1D (dv p) r)) q1 q2)) =
      fun p => w p *
        (-((1 / 2 : ℝ) : ℂ) * (shift1D (ev p) r q1 * shift1D (du p) r q2 +
            shift1D (dv p) r q1 * shift1D (eu p) r q2) +
          ((1 / 4 : ℝ) : ℂ) *
            (conv1Dx (shift1D (du p) r) (sumArg2D (shift1D (dv p) r)) q1 q2 -
              conv1Dx (shift1D (dv p) r) (sumArg2D (shift1D (du p) r)) q1 q2) +
          ((1 / 4 : ℝ) : ℂ) *
            (conv1Dy (shift1D (dv p) r) (sumArg2D (shift1D (du p) r)) q1 q2 -
              conv1Dy (shift1D (du p) r) (sumArg2D (shift1D (dv p) r)) q1 q2)) := by
    ext p; ring
  rwa [hK] at htot

private lemma hasBromwich2_probe2G2dC_shift (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {r q1 q2 : ℝ} (hr : 0 ≤ r) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => probe2BromwichWeight P1 P2 σ p *
        probe2G2dC
          (shift1D (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))) r)
          (shift1D (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) *
            Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))) r)
          (shift1D (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))) r)
          (shift1D (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) *
            Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))) r) q1 q2)
      (probe2G2dC
        (shift1D (fun l => ((P1.band l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((P1.bandDeriv l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((P2.band l : ℝ) : ℂ)) r)
        (shift1D (fun l => ((P2.bandDeriv l : ℝ) : ℂ)) r) q1 q2)
      ((1 + q1 + q2) ^ 2 * Real.exp (-r)) := by
  let Φ := probe2BromwichDom P1 P2 σ
  let c2π : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2
  let w := probe2BromwichWeight P1 P2 σ
  let eu : (ℝ × ℝ) → ℝ → ℂ := fun p l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))
  let du : (ℝ × ℝ) → ℝ → ℂ := fun p l =>
    -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))
  let ev : (ℝ × ℝ) → ℝ → ℂ := fun p l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))
  let dv : (ℝ × ℝ) → ℝ → ℂ := fun p l =>
    -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))
  let b1C : ℝ → ℂ := fun l => ((P1.band l : ℝ) : ℂ)
  let bp1C : ℝ → ℂ := fun l => ((P1.bandDeriv l : ℝ) : ℂ)
  let b2C : ℝ → ℂ := fun l => ((P2.band l : ℝ) : ℂ)
  let bp2C : ℝ → ℂ := fun l => ((P2.bandDeriv l : ℝ) : ℂ)
  have hΦ := integrable_probe2BromwichDom P1 P2 hσ1
  have hΦ_nn := probe2BromwichDom_nonneg P1 P2 σ
  have hw_c := continuous_probe2BromwichWeight P1 P2 hσ1
  have hnorm_half : ‖((1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hnorm_qtr : ‖((1 / 4 : ℝ) : ℂ)‖ = (1 / 4 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  unfold probe2G2dC tensor2D
  have ht0 : HasBromwich2 Φ c2π
      (fun p => w p * (shift1D (ev p) r q1 * shift1D (eu p) r q2))
      (shift1D b2C r q1 * shift1D b1C r q2) (Real.exp (-r)) := by
    unfold shift1D
    have hp := hasBromwich2_mode_pair_shift P1 P2 hσ1 false false hr hq2 hq1
    dsimp [expMode, realMode] at hp
    change HasBromwich2 Φ c2π (fun p => w p * (eu p (r + q2) * ev p (r + q1)))
      (b1C (r + q2) * b2C (r + q1)) (Real.exp (-r)) at hp
    have hK : (fun p => w p * (eu p (r + q2) * ev p (r + q1))) =
        fun p => w p * (ev p (r + q1) * eu p (r + q2)) := by ext p; ring
    have hv : b1C (r + q2) * b2C (r + q1) = b2C (r + q1) * b1C (r + q2) := by ring
    rwa [hK, hv] at hp
  have hcx := hasBromwich2_conv1Dx_sum_r P1 P2 hσ1 true false true hr hq1 hq2
  have hcy := hasBromwich2_conv1Dy_sum_r P1 P2 hσ1 false true false hr hq1 hq2
  dsimp [expMode, realMode] at hcx hcy
  have hc2 : HasBromwich2 Φ c2π
      (fun p => w p * conv2D (sumArg2D (shift1D (du p) r)) (sumArg2D (shift1D (dv p) r)) q1 q2)
      (conv2D (sumArg2D (shift1D bp1C r)) (sumArg2D (shift1D bp2C r)) q1 q2)
      (q1 * (q2 * Real.exp (-r))) := by
    unfold conv2D
    let g2 : ((ℝ × ℝ) × ℝ) × ℝ → ℂ := fun t =>
      (if 0 ≤ t.1.2 ∧ 0 ≤ t.2 then sumArg2D (shift1D (du t.1.1) r) t.1.2 t.2 else 0) *
        (if 0 ≤ q1 - t.1.2 ∧ 0 ≤ q2 - t.2 then
          sumArg2D (shift1D (dv t.1.1) r) (q1 - t.1.2) (q2 - t.2) else 0)
    have hg2_m : Measurable g2 := by
      have hs1 : MeasurableSet {t : ((ℝ × ℝ) × ℝ) × ℝ | 0 ≤ t.1.2 ∧ 0 ≤ t.2} :=
        (measurableSet_Ici.preimage (measurable_snd.comp measurable_fst)).inter
          (measurableSet_Ici.preimage measurable_snd)
      have hs2 : MeasurableSet {t : ((ℝ × ℝ) × ℝ) × ℝ | 0 ≤ q1 - t.1.2 ∧ 0 ≤ q2 - t.2} :=
        (measurableSet_Ici.preimage (measurable_const.sub (measurable_snd.comp measurable_fst))).inter
          (measurableSet_Ici.preimage (measurable_const.sub measurable_snd))
      exact (Measurable.ite hs1
        (by dsimp [sumArg2D, shift1D, du]; fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × ℝ =>
          sumArg2D (shift1D (du t.1.1) r) t.1.2 t.2).measurable
        measurable_const).mul
        (Measurable.ite hs2
          (by dsimp [sumArg2D, shift1D, dv]; fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × ℝ =>
            sumArg2D (shift1D (dv t.1.1) r) (q1 - t.1.2) (q2 - t.2)).measurable
          measurable_const)
    refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ q1 (q2 * Real.exp (-r)) hq1
      (mul_nonneg hq2 (Real.exp_nonneg _)) ?_ ?_ ?_
    · exact hg2_m.stronglyMeasurable.integral_prod_right'.measurable
    · intro a ha
      by_cases ha0 : 0 ≤ a
      · have hna : ∀ b : ℝ, ¬ (0 ≤ q1 - a ∧ 0 ≤ q2 - b) :=
          fun _ hh => ha ⟨ha0, by linarith [hh.1]⟩
        exact ⟨fun _ => integral_eq_zero_of_ae (Eventually.of_forall fun b => by
          dsimp only; rw [ite_eq_right (hna b), mul_zero]; rfl),
          integral_eq_zero_of_ae (Eventually.of_forall fun b => by
          dsimp only; rw [ite_eq_right (hna b), mul_zero]; rfl)⟩
      · have hna0 : ∀ b : ℝ, ¬ (0 ≤ a ∧ 0 ≤ b) := fun _ hh => ha0 hh.1
        exact ⟨fun _ => integral_eq_zero_of_ae (Eventually.of_forall fun b => by
          dsimp only; rw [ite_eq_right (hna0 b), zero_mul]; rfl),
          integral_eq_zero_of_ae (Eventually.of_forall fun b => by
          dsimp only; rw [ite_eq_right (hna0 b), zero_mul]; rfl)⟩
    · intro a ha0 haq1
      have hq1a : 0 ≤ q1 - a := by linarith
      refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ q2 (Real.exp (-r)) hq2
        (Real.exp_nonneg _) ?_ ?_ ?_
      · exact measurable_comp_eq hg2_m
          (by fun_prop : Continuous fun pb : (ℝ × ℝ) × ℝ => ((pb.1, a), pb.2)).measurable
          (fun _ => rfl)
      · intro b hb
        by_cases hb0 : 0 ≤ b
        · have hnb : ¬ (0 ≤ q1 - a ∧ 0 ≤ q2 - b) := fun hh => hb ⟨hb0, by linarith [hh.2]⟩
          exact ⟨fun _ => by rw [ite_eq_right hnb, mul_zero],
            by rw [ite_eq_right hnb, mul_zero]⟩
        · have hnb0 : ¬ (0 ≤ a ∧ 0 ≤ b) := fun hh => hb0 hh.2
          exact ⟨fun _ => by rw [ite_eq_right hnb0, zero_mul],
            by rw [ite_eq_right hnb0, zero_mul]⟩
      · intro b hb0 hbq2
        have hq2b : 0 ≤ q2 - b := by linarith
        unfold sumArg2D shift1D
        simp only [ha0, hb0, hq1a, hq2b, and_self, ↓reduceIte]
        have hp := hasBromwich2_mode_pair_shift P1 P2 hσ1 true true hr
          (add_nonneg ha0 hb0) (add_nonneg hq1a hq2b)
        dsimp [expMode, realMode] at hp
        exact hp
  have hBG : Real.exp (-r) + ‖((1 / 2 : ℝ) : ℂ)‖ * (q1 * Real.exp (-r)) +
      ‖((1 / 2 : ℝ) : ℂ)‖ * (q2 * Real.exp (-r)) +
      ‖((1 / 4 : ℝ) : ℂ)‖ * (q1 * (q2 * Real.exp (-r))) ≤
      (1 + q1 + q2) ^ 2 * Real.exp (-r) := by
    rw [hnorm_half, hnorm_qtr]
    apply le_of_sub_nonneg
    have hpoly : (1 + q1 + q2) ^ 2 * Real.exp (-r) -
        (Real.exp (-r) + (1 / 2) * (q1 * Real.exp (-r)) +
          (1 / 2) * (q2 * Real.exp (-r)) + (1 / 4) * (q1 * (q2 * Real.exp (-r)))) =
        ((3 / 2) * q1 + (3 / 2) * q2 + q1 ^ 2 + (7 / 4) * (q1 * q2) + q2 ^ 2) *
          Real.exp (-r) := by ring
    rw [hpoly]; positivity
  have htot :=
    ((((ht0.add (hcx.const_mul ((1 / 2 : ℝ) : ℂ)) hΦ).add
      (hcy.const_mul ((1 / 2 : ℝ) : ℂ)) hΦ).add
      (hc2.const_mul ((1 / 4 : ℝ) : ℂ)) hΦ)).mono_bound
      (B₂ := (1 + q1 + q2) ^ 2 * Real.exp (-r)) hΦ_nn hBG
  have hK : (fun p =>
      w p * (shift1D (ev p) r q1 * shift1D (eu p) r q2) +
        ((1 / 2 : ℝ) : ℂ) * (w p * conv1Dx (shift1D (ev p) r) (sumArg2D (shift1D (du p) r)) q1 q2) +
        ((1 / 2 : ℝ) : ℂ) * (w p * conv1Dy (shift1D (eu p) r) (sumArg2D (shift1D (dv p) r)) q1 q2) +
        ((1 / 4 : ℝ) : ℂ) * (w p * conv2D (sumArg2D (shift1D (du p) r))
          (sumArg2D (shift1D (dv p) r)) q1 q2)) =
      fun p => w p * (shift1D (ev p) r q1 * shift1D (eu p) r q2 +
        ((1 / 2 : ℝ) : ℂ) * conv1Dx (shift1D (ev p) r) (sumArg2D (shift1D (du p) r)) q1 q2 +
        ((1 / 2 : ℝ) : ℂ) * conv1Dy (shift1D (eu p) r) (sumArg2D (shift1D (dv p) r)) q1 q2 +
        ((1 / 4 : ℝ) : ℂ) * conv2D (sumArg2D (shift1D (du p) r))
          (sumArg2D (shift1D (dv p) r)) q1 q2) := by ext p; ring
  rwa [hK] at htot

private lemma measurable_probe2H2d_G2d_shift (σ : ℝ) :
    Measurable (fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
      probe2H2dC
        (shift1D (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t.1.1.1 : ℂ) * I))) t.1.2)
        (shift1D (fun l => -((σ : ℂ) + (t.1.1.1 : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t.1.1.1 : ℂ) * I))) t.1.2)
        (shift1D (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t.1.1.2 : ℂ) * I))) t.1.2)
        (shift1D (fun l => -((σ : ℂ) + (t.1.1.2 : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t.1.1.2 : ℂ) * I))) t.1.2) t.2.1 t.2.2) ∧
    Measurable (fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
      probe2G2dC
        (shift1D (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t.1.1.1 : ℂ) * I))) t.1.2)
        (shift1D (fun l => -((σ : ℂ) + (t.1.1.1 : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t.1.1.1 : ℂ) * I))) t.1.2)
        (shift1D (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t.1.1.2 : ℂ) * I))) t.1.2)
        (shift1D (fun l => -((σ : ℂ) + (t.1.1.2 : ℂ) * I) *
          Complex.exp (-(l : ℂ) * ((σ : ℂ) + (t.1.1.2 : ℂ) * I))) t.1.2) t.2.1 t.2.2) := by
  let u_eu : ((ℝ × ℝ) × ℝ) → ℝ → ℂ := fun pr =>
    shift1D (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (pr.1.1 : ℂ) * I))) pr.2
  let u_du : ((ℝ × ℝ) × ℝ) → ℝ → ℂ := fun pr =>
    shift1D (fun l => -((σ : ℂ) + (pr.1.1 : ℂ) * I) *
      Complex.exp (-(l : ℂ) * ((σ : ℂ) + (pr.1.1 : ℂ) * I))) pr.2
  let u_ev : ((ℝ × ℝ) × ℝ) → ℝ → ℂ := fun pr =>
    shift1D (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (pr.1.2 : ℂ) * I))) pr.2
  let u_dv : ((ℝ × ℝ) × ℝ) → ℝ → ℂ := fun pr =>
    shift1D (fun l => -((σ : ℂ) + (pr.1.2 : ℂ) * I) *
      Complex.exp (-(l : ℂ) * ((σ : ℂ) + (pr.1.2 : ℂ) * I))) pr.2
  have hsh_eu : Measurable (fun prl : ((ℝ × ℝ) × ℝ) × ℝ => u_eu prl.1 prl.2) :=
    (by dsimp [u_eu, shift1D]; fun_prop : Continuous _).measurable
  have hsh_du : Measurable (fun prl : ((ℝ × ℝ) × ℝ) × ℝ => u_du prl.1 prl.2) :=
    (by dsimp [u_du, shift1D]; fun_prop : Continuous _).measurable
  have hsh_ev : Measurable (fun prl : ((ℝ × ℝ) × ℝ) × ℝ => u_ev prl.1 prl.2) :=
    (by dsimp [u_ev, shift1D]; fun_prop : Continuous _).measurable
  have hsh_dv : Measurable (fun prl : ((ℝ × ℝ) × ℝ) × ℝ => u_dv prl.1 prl.2) :=
    (by dsimp [u_dv, shift1D]; fun_prop : Continuous _).measurable
  have hsum_du : Measurable (fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => sumArg2D (u_du t.1) t.2.1 t.2.2) :=
    (by dsimp [u_du, sumArg2D, shift1D]; fun_prop : Continuous _).measurable
  have hsum_dv : Measurable (fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => sumArg2D (u_dv t.1) t.2.1 t.2.2) :=
    (by dsimp [u_dv, sumArg2D, shift1D]; fun_prop : Continuous _).measurable
  constructor
  · unfold probe2H2dC tensor2D
    have hten : Measurable (fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        u_ev t.1 t.2.1 * u_du t.1 t.2.2 + u_dv t.1 t.2.1 * u_eu t.1 t.2.2) :=
      (by dsimp [u_eu, u_du, u_ev, u_dv, shift1D]; fun_prop : Continuous _).measurable
    exact ((measurable_const.mul hten).add
      (measurable_const.mul
        ((measurable_param_conv1Dx ((ℝ × ℝ) × ℝ) u_du (fun pr => sumArg2D (u_dv pr)) hsh_du hsum_dv).sub
          (measurable_param_conv1Dx ((ℝ × ℝ) × ℝ) u_dv (fun pr => sumArg2D (u_du pr)) hsh_dv hsum_du)))).add
      (measurable_const.mul
        ((measurable_param_conv1Dy ((ℝ × ℝ) × ℝ) u_dv (fun pr => sumArg2D (u_du pr)) hsh_dv hsum_du).sub
          (measurable_param_conv1Dy ((ℝ × ℝ) × ℝ) u_du (fun pr => sumArg2D (u_dv pr)) hsh_du hsum_dv)))
  · unfold probe2G2dC tensor2D
    have hten : Measurable (fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        u_ev t.1 t.2.1 * u_eu t.1 t.2.2) :=
      (by dsimp [u_eu, u_ev, shift1D]; fun_prop : Continuous _).measurable
    exact ((hten.add
      (measurable_const.mul
        (measurable_param_conv1Dx ((ℝ × ℝ) × ℝ) u_ev (fun pr => sumArg2D (u_du pr)) hsh_ev hsum_du))).add
      (measurable_const.mul
        (measurable_param_conv1Dy ((ℝ × ℝ) × ℝ) u_eu (fun pr => sumArg2D (u_dv pr)) hsh_eu hsum_dv))).add
      (measurable_const.mul
        (measurable_param_conv2D ((ℝ × ℝ) × ℝ) (fun pr => sumArg2D (u_du pr))
          (fun pr => sumArg2D (u_dv pr)) hsum_du hsum_dv))

private lemma hasBromwich2_probe2Line3C (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => probe2BromwichWeight P1 P2 σ p *
        probe2Line3C
          (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
          (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
          (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
          (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
          ξ η)
      (probe2Line3C
        (fun l => ((P1.band l : ℝ) : ℂ))
        (fun l => ((P1.bandDeriv l : ℝ) : ℂ))
        (fun l => ((P2.band l : ℝ) : ℂ))
        (fun l => ((P2.bandDeriv l : ℝ) : ℂ)) ξ η)
      (2 * (1 + ξ + η) ^ 3) := by
  let Φ := probe2BromwichDom P1 P2 σ
  let c2π : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2
  let w := probe2BromwichWeight P1 P2 σ
  let eu : (ℝ × ℝ) → ℝ → ℂ := fun p l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))
  let du : (ℝ × ℝ) → ℝ → ℂ := fun p l =>
    -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))
  let ev : (ℝ × ℝ) → ℝ → ℂ := fun p l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))
  let dv : (ℝ × ℝ) → ℝ → ℂ := fun p l =>
    -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))
  let b1C : ℝ → ℂ := fun l => ((P1.band l : ℝ) : ℂ)
  let bp1C : ℝ → ℂ := fun l => ((P1.bandDeriv l : ℝ) : ℂ)
  let b2C : ℝ → ℂ := fun l => ((P2.band l : ℝ) : ℂ)
  let bp2C : ℝ → ℂ := fun l => ((P2.bandDeriv l : ℝ) : ℂ)
  have hΦ := integrable_probe2BromwichDom P1 P2 hσ1
  have hΦ_nn := probe2BromwichDom_nonneg P1 P2 σ
  have hw_c := continuous_probe2BromwichWeight P1 P2 hσ1
  have hH2d_m := (measurable_probe2H2d_G2d_shift σ).1
  have hnorm_half : ‖((1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hct_conv : ∀ (m1 m2 : Bool) {z q : ℝ}, 0 ≤ q →
      HasBromwich2 Φ c2π
        (fun p => w p * corrTailConv1D
          (fun l => expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l)
          (fun l => expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l) z q)
        (corrTailConv1D (realMode P1 m1) (realMode P2 m2) z q) q := by
    intro m1 m2 z q hq
    unfold corrTailConv1D
    have hKm : Measurable (fun pr : (ℝ × ℝ) × ℝ =>
        if z < pr.2 then conv1D
          (shift1D (fun l => expMode m1 ((σ : ℂ) + (pr.1.1 : ℂ) * I) l) pr.2)
          (shift1D (fun l => expMode m2 ((σ : ℂ) + (pr.1.2 : ℂ) * I) l) pr.2) q else 0) :=
      Measurable.ite (measurableSet_Ioi.preimage measurable_snd)
        (measurable_comp_eq (measurable_conv1D_shift_mode σ m1 m2)
          (by fun_prop : Continuous fun pr : (ℝ × ℝ) × ℝ => (pr, q)).measurable
          (fun _ => rfl))
        measurable_const
    have hi := HasBromwich2.mul_integral_Ioi hΦ hΦ_nn hw_c _ _
      (fun r => q * Real.exp (-r))
      (by fun_prop : Continuous fun r : ℝ => q * Real.exp (-r)).measurable
      (fun r _ => mul_nonneg hq (Real.exp_nonneg _))
      (integrableOn_Ioi_real_exp_neg_one.const_mul q) hKm
      (fun r hr => by
        have hc := HasBromwich2.ite_prop hΦ_nn (z < r)
          (mul_nonneg hq (Real.exp_nonneg _))
          (fun _ => hasBromwich2_conv1D_shift P1 P2 hσ1 m1 m2 hr.le hq)
        have hK : (fun p => if z < r then w p * conv1D
            (shift1D (fun l => expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l) r)
            (shift1D (fun l => expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l) r) q else 0) =
            fun p => w p * (if z < r then conv1D
              (shift1D (fun l => expMode m1 ((σ : ℂ) + (p.1 : ℂ) * I) l) r)
              (shift1D (fun l => expMode m2 ((σ : ℂ) + (p.2 : ℂ) * I) l) r) q else 0) := by
          ext p; by_cases h : z < r <;> simp [h]
        rwa [hK] at hc)
    have hpsi_val : (∫ r : ℝ in Ioi (0 : ℝ), q * Real.exp (-r)) = q := by
      rw [integral_const_mul, integral_Ioi_real_exp_neg_one, mul_one]
    rwa [hpsi_val] at hi
  unfold probe2Line3C
  have ht1 : HasBromwich2 Φ c2π
      (fun p => ((1 / 2 : ℝ) : ℂ) *
        (if 0 ≤ η ∧ 0 ≤ ξ - η then w p * corrTailConv1D (du p) (ev p) η (ξ - η) else 0))
      (((1 / 2 : ℝ) : ℂ) *
        (if 0 ≤ η ∧ 0 ≤ ξ - η then corrTailConv1D bp1C b2C η (ξ - η) else 0)) (ξ + η) := by
    refine ((HasBromwich2.ite_prop hΦ_nn _ (add_nonneg hξ hη) fun h => ?_).const_mul
      ((1 / 2 : ℝ) : ℂ)).mono_bound hΦ_nn (by rw [hnorm_half]; linarith only [hξ, hη])
    have hc := hct_conv true false (z := η) h.2
    dsimp [expMode, realMode] at hc
    exact hc.mono_bound hΦ_nn (by linarith only [hξ, hη])
  have ht2 : HasBromwich2 Φ c2π
      (fun p => ((1 / 2 : ℝ) : ℂ) *
        (if 0 ≤ ξ ∧ 0 < η - ξ then w p * corrTailConv1D (eu p) (dv p) ξ (η - ξ) else 0))
      (((1 / 2 : ℝ) : ℂ) *
        (if 0 ≤ ξ ∧ 0 < η - ξ then corrTailConv1D b1C bp2C ξ (η - ξ) else 0)) (ξ + η) := by
    refine ((HasBromwich2.ite_prop hΦ_nn _ (add_nonneg hξ hη) fun h => ?_).const_mul
      ((1 / 2 : ℝ) : ℂ)).mono_bound hΦ_nn (by rw [hnorm_half]; linarith only [hξ, hη])
    have hc := hct_conv false true (z := ξ) h.2.le
    dsimp [expMode, realMode] at hc
    exact hc.mono_bound hΦ_nn (by linarith only [hξ, hη])
  have ht3 : HasBromwich2 Φ c2π
      (fun p => w p * ∫ z : ℝ,
        if 0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z then
          corrTailH2d (eu p) (du p) (ev p) (dv p) z (ξ - z) (η - z) else 0)
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z then
        corrTailH2d b1C bp1C b2C bp2C z (ξ - z) (η - z) else 0)
      (ξ * (1 + ξ + η)) := by
    have hctH_pz : Measurable (fun pz : (ℝ × ℝ) × ℝ =>
        corrTailH2d (eu pz.1) (du pz.1) (ev pz.1) (dv pz.1) pz.2 (ξ - pz.2) (η - pz.2)) := by
      unfold corrTailH2d
      refine measurable_param_integral_Ioi ((ℝ × ℝ) × ℝ) ?_
      have hs_lt : MeasurableSet {t : ((ℝ × ℝ) × ℝ) × ℝ | t.1.2 < t.2} :=
        isOpen_lt (continuous_snd.comp continuous_fst) continuous_snd |>.measurableSet
      exact Measurable.ite hs_lt
        (measurable_comp_eq hH2d_m
          (by fun_prop : Continuous fun t : ((ℝ × ℝ) × ℝ) × ℝ =>
            ((t.1.1, t.2), (ξ - t.1.2, η - t.1.2))).measurable
          (fun _ => rfl))
        measurable_const
    refine HasBromwich2.mul_integral_Icc hΦ hΦ_nn hw_c _ _ ξ (1 + ξ + η) hξ (by positivity) ?_ ?_ ?_
    · have hs : MeasurableSet {pz : (ℝ × ℝ) × ℝ | 0 ≤ pz.2 ∧ 0 ≤ ξ - pz.2 ∧ 0 ≤ η - pz.2} :=
        (measurableSet_Ici.preimage measurable_snd).inter
          ((measurableSet_Ici.preimage (measurable_const.sub measurable_snd)).inter
            (measurableSet_Ici.preimage (measurable_const.sub measurable_snd)))
      exact Measurable.ite hs hctH_pz measurable_const
    · intro z hz
      have hnz : ¬ (0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z) :=
        fun hh => hz ⟨hh.1, by linarith [hh.2.1]⟩
      exact ⟨fun _ => by rw [ite_eq_right hnz], by rw [ite_eq_right hnz]⟩
    · intro z hz0 hzξ
      by_cases hηz : 0 ≤ η - z
      · have hξz : 0 ≤ ξ - z := by linarith
        simp only [hz0, hξz, hηz, and_self, ↓reduceIte]
        unfold corrTailH2d
        have hKr_m : Measurable (fun pr : (ℝ × ℝ) × ℝ =>
            if z < pr.2 then
              probe2H2dC (shift1D (eu pr.1) pr.2) (shift1D (du pr.1) pr.2)
                (shift1D (ev pr.1) pr.2) (shift1D (dv pr.1) pr.2) (ξ - z) (η - z) else 0) :=
          Measurable.ite (measurableSet_Ioi.preimage measurable_snd)
            (measurable_comp_eq hH2d_m
              (by fun_prop : Continuous fun pr : (ℝ × ℝ) × ℝ =>
                (pr, (ξ - z, η - z))).measurable
              (fun _ => rfl))
            measurable_const
        have hi := HasBromwich2.mul_integral_Ioi hΦ hΦ_nn hw_c
          (fun p r => if z < r then
            probe2H2dC (shift1D (eu p) r) (shift1D (du p) r)
              (shift1D (ev p) r) (shift1D (dv p) r) (ξ - z) (η - z) else 0)
          (fun r => if z < r then
            probe2H2dC (shift1D b1C r) (shift1D bp1C r)
              (shift1D b2C r) (shift1D bp2C r) (ξ - z) (η - z) else 0)
          (fun r => (1 + ξ + η) * Real.exp (-r))
          (by fun_prop : Continuous fun r : ℝ => (1 + ξ + η) * Real.exp (-r)).measurable
          (fun r _ => by positivity)
          (integrableOn_Ioi_real_exp_neg_one.const_mul (1 + ξ + η))
          hKr_m
          (fun r hr => by
            have hc := HasBromwich2.ite_prop (B := (1 + ξ + η) * Real.exp (-r))
              hΦ_nn (z < r) (by positivity) fun _ =>
              (hasBromwich2_probe2H2dC_shift P1 P2 hσ1 hr.le hξz hηz).mono_bound
                (B₂ := (1 + ξ + η) * Real.exp (-r)) hΦ_nn
                (mul_le_mul_of_nonneg_right (by linarith only [hz0]) (Real.exp_nonneg _))
            have hK : (fun p => if z < r then w p * probe2H2dC (shift1D (eu p) r)
                (shift1D (du p) r) (shift1D (ev p) r) (shift1D (dv p) r) (ξ - z) (η - z) else 0) =
                fun p => w p * (if z < r then probe2H2dC (shift1D (eu p) r)
                  (shift1D (du p) r) (shift1D (ev p) r) (shift1D (dv p) r) (ξ - z) (η - z) else 0) := by
              ext p; by_cases h : z < r <;> simp [h]
            rwa [hK] at hc)
        have hpsi_val : (∫ r : ℝ in Ioi (0 : ℝ), (1 + ξ + η) * Real.exp (-r)) = 1 + ξ + η := by
          rw [integral_const_mul, integral_Ioi_real_exp_neg_one, mul_one]
        rwa [hpsi_val] at hi
      · have hnz : ¬ (0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z) := fun hh => hηz hh.2.2
        simp only [hnz, ↓reduceIte, mul_zero]
        exact (HasBromwich2.zero Φ c2π).mono_bound hΦ_nn (by positivity)
  have hB3 : (ξ + η) + (ξ + η) + ξ * (1 + ξ + η) ≤ 2 * (1 + ξ + η) ^ 3 := by
    apply le_of_sub_nonneg
    have hpoly : 2 * (1 + ξ + η) ^ 3 - ((ξ + η) + (ξ + η) + ξ * (1 + ξ + η)) =
        2 + 3 * ξ + 4 * η + 5 * ξ ^ 2 + 11 * (ξ * η) + 6 * η ^ 2 +
          2 * ξ ^ 3 + 6 * (ξ ^ 2 * η) + 6 * (ξ * η ^ 2) + 2 * η ^ 3 := by ring
    rw [hpoly]; positivity
  have hcomb := ((ht1.add ht2 hΦ).add ht3 hΦ).mono_bound (B₂ := 2 * (1 + ξ + η) ^ 3) hΦ_nn hB3
  have hK_eq : (fun p =>
      ((1 / 2 : ℝ) : ℂ) * (if 0 ≤ η ∧ 0 ≤ ξ - η then w p * corrTailConv1D (du p) (ev p) η (ξ - η) else 0) +
        ((1 / 2 : ℝ) : ℂ) * (if 0 ≤ ξ ∧ 0 < η - ξ then w p * corrTailConv1D (eu p) (dv p) ξ (η - ξ) else 0) +
        w p * ∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z then
          corrTailH2d (eu p) (du p) (ev p) (dv p) z (ξ - z) (η - z) else 0) =
      fun p => w p *
        (((1 / 2 : ℝ) : ℂ) * (if 0 ≤ η ∧ 0 ≤ ξ - η then corrTailConv1D (du p) (ev p) η (ξ - η) else 0) +
          ((1 / 2 : ℝ) : ℂ) * (if 0 ≤ ξ ∧ 0 < η - ξ then corrTailConv1D (eu p) (dv p) ξ (η - ξ) else 0) +
          ∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ ξ - z ∧ 0 ≤ η - z then
            corrTailH2d (eu p) (du p) (ev p) (dv p) z (ξ - z) (η - z) else 0) := by
    ext p
    by_cases h1 : 0 ≤ η ∧ 0 ≤ ξ - η <;> by_cases h2 : 0 ≤ ξ ∧ 0 < η - ξ <;>
      simp only [h1, h2, and_self, ↓reduceIte] <;> ring
  rwa [hK_eq] at hcomb

private lemma hasBromwich2_probe2Line4C (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => probe2BromwichWeight P1 P2 σ p *
        probe2Line4C
          (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
          (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
          (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
          (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
          ξ η)
      (probe2Line4C
        (fun l => ((P1.band l : ℝ) : ℂ))
        (fun l => ((P1.bandDeriv l : ℝ) : ℂ))
        (fun l => ((P2.band l : ℝ) : ℂ))
        (fun l => ((P2.bandDeriv l : ℝ) : ℂ)) ξ η)
      (2 * (1 + ξ + η) ^ 3) := by
  let Φ := probe2BromwichDom P1 P2 σ
  let c2π : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2
  let w := probe2BromwichWeight P1 P2 σ
  let eu : (ℝ × ℝ) → ℝ → ℂ := fun p l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))
  let du : (ℝ × ℝ) → ℝ → ℂ := fun p l =>
    -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I))
  let ev : (ℝ × ℝ) → ℝ → ℂ := fun p l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))
  let dv : (ℝ × ℝ) → ℝ → ℂ := fun p l =>
    -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I))
  let b1C : ℝ → ℂ := fun l => ((P1.band l : ℝ) : ℂ)
  let bp1C : ℝ → ℂ := fun l => ((P1.bandDeriv l : ℝ) : ℂ)
  let b2C : ℝ → ℂ := fun l => ((P2.band l : ℝ) : ℂ)
  let bp2C : ℝ → ℂ := fun l => ((P2.bandDeriv l : ℝ) : ℂ)
  have hΦ := integrable_probe2BromwichDom P1 P2 hσ1
  have hΦ_nn := probe2BromwichDom_nonneg P1 P2 σ
  have hw_c := continuous_probe2BromwichWeight P1 P2 hσ1
  have hG2d_m := (measurable_probe2H2d_G2d_shift σ).2
  unfold probe2Line4C
  have ht1 : HasBromwich2 Φ c2π
      (fun p => w p * ∫ r : ℝ in Ioi (0 : ℝ),
        probe2G2dC (shift1D (eu p) r) (shift1D (du p) r)
          (shift1D (ev p) r) (shift1D (dv p) r) ξ η)
      (∫ r : ℝ in Ioi (0 : ℝ),
        probe2G2dC (shift1D b1C r) (shift1D bp1C r) (shift1D b2C r) (shift1D bp2C r) ξ η)
      ((1 + ξ + η) ^ 2) := by
    have hKm : Measurable (fun pr : (ℝ × ℝ) × ℝ =>
        probe2G2dC (shift1D (eu pr.1) pr.2) (shift1D (du pr.1) pr.2)
          (shift1D (ev pr.1) pr.2) (shift1D (dv pr.1) pr.2) ξ η) :=
      measurable_comp_eq hG2d_m
        (by fun_prop : Continuous fun pr : (ℝ × ℝ) × ℝ => (pr, (ξ, η))).measurable
        (fun _ => rfl)
    have hi := HasBromwich2.mul_integral_Ioi hΦ hΦ_nn hw_c _ _
      (fun r => (1 + ξ + η) ^ 2 * Real.exp (-r))
      (by fun_prop : Continuous fun r : ℝ => (1 + ξ + η) ^ 2 * Real.exp (-r)).measurable
      (fun r _ => by positivity)
      (integrableOn_Ioi_real_exp_neg_one.const_mul ((1 + ξ + η) ^ 2))
      hKm (fun r hr => hasBromwich2_probe2G2dC_shift P1 P2 hσ1 hr.le hξ hη)
    have hpsi_val : (∫ r : ℝ in Ioi (0 : ℝ), (1 + ξ + η) ^ 2 * Real.exp (-r)) =
        (1 + ξ + η) ^ 2 := by
      rw [integral_const_mul, integral_Ioi_real_exp_neg_one, mul_one]
    rwa [hpsi_val] at hi
  have ht2 : HasBromwich2 Φ c2π
      (fun p => w p * ∫ r : ℝ in Ioi (0 : ℝ),
        if 0 ≤ ξ - r ∧ 0 ≤ η - r then
          probe2G2dC (shift1D (eu p) r) (shift1D (du p) r)
            (shift1D (ev p) r) (shift1D (dv p) r) (ξ - r) (η - r) else 0)
      (∫ r : ℝ in Ioi (0 : ℝ),
        if 0 ≤ ξ - r ∧ 0 ≤ η - r then
          probe2G2dC (shift1D b1C r) (shift1D bp1C r)
            (shift1D b2C r) (shift1D bp2C r) (ξ - r) (η - r) else 0)
      ((1 + ξ + η) ^ 2) := by
    have hKm : Measurable (fun pr : (ℝ × ℝ) × ℝ =>
        if 0 ≤ ξ - pr.2 ∧ 0 ≤ η - pr.2 then
          probe2G2dC (shift1D (eu pr.1) pr.2) (shift1D (du pr.1) pr.2)
            (shift1D (ev pr.1) pr.2) (shift1D (dv pr.1) pr.2) (ξ - pr.2) (η - pr.2) else 0) :=
      Measurable.ite
        ((measurableSet_Ici.preimage (measurable_const.sub measurable_snd)).inter
          (measurableSet_Ici.preimage (measurable_const.sub measurable_snd)))
        (measurable_comp_eq hG2d_m
          (by fun_prop : Continuous fun pr : (ℝ × ℝ) × ℝ =>
            (pr, (ξ - pr.2, η - pr.2))).measurable
          (fun _ => rfl))
        measurable_const
    have hi := HasBromwich2.mul_integral_Ioi hΦ hΦ_nn hw_c
      (fun p r => if 0 ≤ ξ - r ∧ 0 ≤ η - r then
        probe2G2dC (shift1D (eu p) r) (shift1D (du p) r)
          (shift1D (ev p) r) (shift1D (dv p) r) (ξ - r) (η - r) else 0)
      (fun r => if 0 ≤ ξ - r ∧ 0 ≤ η - r then
        probe2G2dC (shift1D b1C r) (shift1D bp1C r)
          (shift1D b2C r) (shift1D bp2C r) (ξ - r) (η - r) else 0)
      (fun r => (1 + ξ + η) ^ 2 * Real.exp (-r))
      (by fun_prop : Continuous fun r : ℝ => (1 + ξ + η) ^ 2 * Real.exp (-r)).measurable
      (fun r _ => by positivity)
      (integrableOn_Ioi_real_exp_neg_one.const_mul ((1 + ξ + η) ^ 2))
      hKm
      (fun r hr => by
        have hc := HasBromwich2.ite_prop (B := (1 + ξ + η) ^ 2 * Real.exp (-r))
          hΦ_nn (0 ≤ ξ - r ∧ 0 ≤ η - r) (by positivity) fun h =>
          (hasBromwich2_probe2G2dC_shift P1 P2 hσ1 hr.le h.1 h.2).mono_bound
            (B₂ := (1 + ξ + η) ^ 2 * Real.exp (-r)) hΦ_nn
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by linarith [h.1, h.2]) (by linarith [hr.le]) 2)
              (Real.exp_nonneg _))
        have hK : (fun p => if 0 ≤ ξ - r ∧ 0 ≤ η - r then
            w p * probe2G2dC (shift1D (eu p) r) (shift1D (du p) r)
              (shift1D (ev p) r) (shift1D (dv p) r) (ξ - r) (η - r) else 0) =
            fun p => w p * (if 0 ≤ ξ - r ∧ 0 ≤ η - r then
              probe2G2dC (shift1D (eu p) r) (shift1D (du p) r)
                (shift1D (ev p) r) (shift1D (dv p) r) (ξ - r) (η - r) else 0) := by
          ext p; by_cases h : 0 ≤ ξ - r ∧ 0 ≤ η - r <;> simp [h]
        rwa [hK] at hc)
    have hpsi_val : (∫ r : ℝ in Ioi (0 : ℝ), (1 + ξ + η) ^ 2 * Real.exp (-r)) =
        (1 + ξ + η) ^ 2 := by
      rw [integral_const_mul, integral_Ioi_real_exp_neg_one, mul_one]
    rwa [hpsi_val] at hi
  have hB4 : (1 + ξ + η) ^ 2 + (1 + ξ + η) ^ 2 ≤ 2 * (1 + ξ + η) ^ 3 := by
    apply le_of_sub_nonneg
    have hpoly : 2 * (1 + ξ + η) ^ 3 - ((1 + ξ + η) ^ 2 + (1 + ξ + η) ^ 2) =
        2 * (ξ + η) * (1 + ξ + η) ^ 2 := by ring
    rw [hpoly]; positivity
  have hcomb := (ht1.sub ht2 hΦ).mono_bound (B₂ := 2 * (1 + ξ + η) ^ 3) hΦ_nn hB4
  have hK_eq : (fun p =>
      w p * (∫ r : ℝ in Ioi (0 : ℝ),
          probe2G2dC (shift1D (eu p) r) (shift1D (du p) r) (shift1D (ev p) r) (shift1D (dv p) r) ξ η) -
        w p * (∫ r : ℝ in Ioi (0 : ℝ), if 0 ≤ ξ - r ∧ 0 ≤ η - r then
          probe2G2dC (shift1D (eu p) r) (shift1D (du p) r) (shift1D (ev p) r) (shift1D (dv p) r) (ξ - r) (η - r) else 0)) =
      fun p => w p * ((∫ r : ℝ in Ioi (0 : ℝ),
          probe2G2dC (shift1D (eu p) r) (shift1D (du p) r) (shift1D (ev p) r) (shift1D (dv p) r) ξ η) -
        (∫ r : ℝ in Ioi (0 : ℝ), if 0 ≤ ξ - r ∧ 0 ≤ η - r then
          probe2G2dC (shift1D (eu p) r) (shift1D (du p) r) (shift1D (ev p) r) (shift1D (dv p) r) (ξ - r) (η - r) else 0)) := by
    ext p; ring
  rwa [hK_eq] at hcomb

/-- **Master Double-Bromwich Certificate for `probe2Density`**:
On `[0, ∞)²` and for any vertical line `σ ≥ 1`, `probe2BromwichWeight * probe2ExpKernel` is
dominated by `8 * (1 + ξ + η)^3 * probe2BromwichDom` and integrates to `probe2Density`. -/
theorem hasBromwich2_probe2KernelC (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
    HasBromwich2 (probe2BromwichDom P1 P2 σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p : ℝ × ℝ => probe2BromwichWeight P1 P2 σ p * probe2ExpKernel σ p ξ η)
      ((probe2Density P1 P2 ξ η : ℝ) : ℂ)
      (8 * (1 + ξ + η) ^ 3) := by
  have hΦ := integrable_probe2BromwichDom P1 P2 hσ1
  have hΦ_nn := probe2BromwichDom_nonneg P1 P2 σ
  have hL1 := hasBromwich2_probe2Line1C P1 P2 hσ1 hξ hη
  have hL2 := hasBromwich2_probe2Line2C P1 P2 hσ1 hξ hη
  have hL3 := hasBromwich2_probe2Line3C P1 P2 hσ1 hξ hη
  have hL4 := hasBromwich2_probe2Line4C P1 P2 hσ1 hξ hη
  have hBK : (1 + ξ + η) ^ 3 + 2 * (1 + ξ + η) ^ 3 + 2 * (1 + ξ + η) ^ 3 +
      2 * (1 + ξ + η) ^ 3 ≤ 8 * (1 + ξ + η) ^ 3 := by
    apply le_of_sub_nonneg
    have hpoly : 8 * (1 + ξ + η) ^ 3 -
        ((1 + ξ + η) ^ 3 + 2 * (1 + ξ + η) ^ 3 + 2 * (1 + ξ + η) ^ 3 + 2 * (1 + ξ + η) ^ 3) =
        (1 + ξ + η) ^ 3 := by ring
    rw [hpoly]; positivity
  have hall := (((hL1.add hL2 hΦ).add hL3 hΦ).add hL4 hΦ).mono_bound
    (B₂ := 8 * (1 + ξ + η) ^ 3) hΦ_nn hBK
  rw [probe2Density_ofReal P1 P2 hξ hη]
  unfold probe2ExpKernel probe2KernelC
  have hK_all : (fun p : ℝ × ℝ =>
      probe2BromwichWeight P1 P2 σ p *
          probe2Line1C
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            ξ η +
        probe2BromwichWeight P1 P2 σ p *
          probe2Line2C
            (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            ξ η +
        probe2BromwichWeight P1 P2 σ p *
          probe2Line3C
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            ξ η +
        probe2BromwichWeight P1 P2 σ p *
          probe2Line4C
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            ξ η) =
      fun p => probe2BromwichWeight P1 P2 σ p *
        (probe2Line1C
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            ξ η +
          probe2Line2C
            (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            ξ η +
          probe2Line3C
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            ξ η +
          probe2Line4C
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
            (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            (fun l => -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
            ξ η) := by ext p; ring
  rwa [hK_all] at hall

/-- Exact double Bromwich superposition of `probe2Density P1 P2 ξ η` on `[0, ∞)²`. -/
theorem probe2Density_bromwich (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
    ((probe2Density P1 P2 ξ η : ℝ) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ p : ℝ × ℝ,
          probe2BromwichWeight P1 P2 σ p * probe2ExpKernel σ p ξ η ∂(volume.prod volume) :=
  (hasBromwich2_probe2KernelC P1 P2 hσ1 hξ hη).integral_eq.symm

lemma SmoothTruncProbe.continuous_eval (P : SmoothTruncProbe) : Continuous P.eval := by
  unfold SmoothTruncProbe.eval
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul
      (((continuous_const.max (continuous_const.sub continuous_id)).pow j).div_const _)

lemma SmoothTruncProbe.continuous_band (P : SmoothTruncProbe) : Continuous P.band := by
  unfold SmoothTruncProbe.band
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul
      (((continuous_const.max (continuous_const.sub continuous_id)).pow (j - 1)).div_const _)

lemma SmoothTruncProbe.continuous_bandDeriv (P : SmoothTruncProbe) : Continuous P.bandDeriv := by
  unfold SmoothTruncProbe.bandDeriv
  exact (continuous_finsetSum _ fun j _ =>
    continuous_const.mul
      (((continuous_const.max (continuous_const.sub continuous_id)).pow (j - 2)).div_const _)).neg

lemma isPolyBounded2D_probe1Density (P : SmoothTruncProbe) :
    IsPolyBounded2D (fun x y => ((probe1Density P x y : ℝ) : ℂ)) := by
  have hb_cont : Continuous P.band := P.continuous_band
  have hm : Measurable (Function.uncurry fun x y : ℝ => ((probe1Density P x y : ℝ) : ℂ)) := by
    unfold probe1Density
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.mul (hb_cont.comp (continuous_fst.sub continuous_snd).abs)).add
        (continuous_const.mul (hb_cont.comp (continuous_fst.add continuous_snd))))).measurable
  let C1 : ℝ := (1 / (2 * Real.pi)) *
    ∫ τ : ℝ, ‖P.bandLaplace ((1 : ℂ) + (τ : ℂ) * I)‖
  have hC1_nn : 0 ≤ C1 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨hm, C1, 0, hC1_nn, fun x y hx hy => ?_⟩
  dsimp only
  rw [pow_zero, mul_one, probe1Density_bromwich P le_rfl x y, norm_mul]
  have h2pi_pos : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg h2pi_pos]
  refine mul_le_mul_of_nonneg_left ?_ h2pi_pos
  have hint_dom := P.integrable_norm_bandLaplace (σ := 1) le_rfl
  have hpt : ∀ τ : ℝ,
      ‖P.bandLaplace ((1 : ℂ) + (τ : ℂ) * I) *
        probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((1 : ℂ) + (τ : ℂ) * I))) x y‖ ≤
      ‖P.bandLaplace ((1 : ℂ) + (τ : ℂ) * I)‖ := by
    intro τ
    rw [norm_mul]
    have hk_le : ‖probe1KernelC
        (fun l => Complex.exp (-(l : ℂ) * ((1 : ℂ) + (τ : ℂ) * I))) x y‖ ≤ 1 := by
      unfold probe1KernelC
      have h1 : ‖Complex.exp (-((|x - y| : ℝ) : ℂ) * ((1 : ℂ) + (τ : ℂ) * I))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : (-((|x - y| : ℝ) : ℂ) * ((1 : ℂ) + (τ : ℂ) * I)).re = -|x - y| := by
          simp [mul_re]
        rw [hre]; exact Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (x - y)])
      have h2 : ‖Complex.exp (-((x + y : ℝ) : ℂ) * ((1 : ℂ) + (τ : ℂ) * I))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : (-((x + y : ℝ) : ℂ) * ((1 : ℂ) + (τ : ℂ) * I)).re = -(x + y) := by
          simp [mul_re]
        rw [hre]; exact Real.exp_le_one_iff.mpr (by linarith [hx, hy])
      have hnh : ‖((1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hnh]
      linarith only [h1, h2]
    exact mul_le_of_le_one_right (norm_nonneg _) hk_le
  have hcont_ig : Continuous (fun τ : ℝ =>
      P.bandLaplace ((1 : ℂ) + (τ : ℂ) * I) *
        probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((1 : ℂ) + (τ : ℂ) * I))) x y) := by
    unfold probe1KernelC SmoothTruncProbe.bandLaplace SmoothTruncProbe.laplaceWeight
    refine Continuous.mul (Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) ?_))
      (by fun_prop)
    refine continuous_finsetSum _ (fun j _ => Continuous.div continuous_const (by fun_prop) ?_)
    intro τ; exact pow_ne_zero (j + 1) (norm_vertical_ne_zero zero_lt_one τ)
  have hint_ig := hint_dom.mono' hcont_ig.aestronglyMeasurable (Eventually.of_forall hpt)
  exact (norm_integral_le_integral_norm _).trans (integral_mono hint_ig.norm hint_dom hpt)

lemma isPolyBounded2D_probe2Density (P1 P2 : SmoothTruncProbe) :
    IsPolyBounded2D (fun x y => ((probe2Density P1 P2 x y : ℝ) : ℂ)) := by
  have hm_ker : Measurable (fun xy : ℝ × ℝ =>
      probe2KernelC
        (fun l => ((P1.band l : ℝ) : ℂ))
        (fun l => ((P1.bandDeriv l : ℝ) : ℂ))
        (fun l => ((P2.band l : ℝ) : ℂ))
        (fun l => ((P2.bandDeriv l : ℝ) : ℂ)) xy.1 xy.2) := by
    have h1 : Continuous (fun pl : (ℝ × ℝ) × ℝ => ((P1.band pl.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (P1.continuous_band.comp continuous_snd)
    have h2 : Continuous (fun pl : (ℝ × ℝ) × ℝ => ((P1.bandDeriv pl.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (P1.continuous_bandDeriv.comp continuous_snd)
    have h3 : Continuous (fun pl : (ℝ × ℝ) × ℝ => ((P2.band pl.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (P2.continuous_band.comp continuous_snd)
    have h4 : Continuous (fun pl : (ℝ × ℝ) × ℝ => ((P2.bandDeriv pl.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (P2.continuous_bandDeriv.comp continuous_snd)
    have hp := measurable_param_probe2KernelC
      (b := fun _ : ℝ × ℝ => fun l => ((P1.band l : ℝ) : ℂ))
      (bp := fun _ : ℝ × ℝ => fun l => ((P1.bandDeriv l : ℝ) : ℂ))
      (e := fun _ : ℝ × ℝ => fun l => ((P2.band l : ℝ) : ℂ))
      (ep := fun _ : ℝ × ℝ => fun l => ((P2.bandDeriv l : ℝ) : ℂ))
      h1.measurable h2.measurable h3.measurable h4.measurable
    exact measurable_comp_eq hp
      (by fun_prop : Continuous fun xy : ℝ × ℝ => (((0 : ℝ), (0 : ℝ)), xy)).measurable
      (fun _ => rfl)
  have hm : Measurable (Function.uncurry fun x y : ℝ => ((probe2Density P1 P2 x y : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.measurable.comp ?_
    unfold probe2Density
    exact Measurable.ite (measurableSet_Ici.prod measurableSet_Ici)
      (Complex.continuous_re.measurable.comp hm_ker) measurable_const
  let Φ1 := probe2BromwichDom P1 P2 1
  have hΦ1 := integrable_probe2BromwichDom P1 P2 (σ := 1) le_rfl
  let C2 : ℝ := 8 * ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)‖ *
    ∫ p : ℝ × ℝ, Φ1 p ∂(volume.prod volume)
  have hC2_nn : 0 ≤ C2 :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
      (integral_nonneg fun p => probe2BromwichDom_nonneg P1 P2 1 p)
  refine ⟨hm, C2, 3, hC2_nn, fun x y hx hy => ?_⟩
  have hcert := hasBromwich2_probe2KernelC P1 P2 (σ := 1) le_rfl hx hy
  dsimp only
  rw [← hcert.integral_eq, norm_mul]
  calc ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)‖ *
          ‖∫ p : ℝ × ℝ, probe2BromwichWeight P1 P2 1 p * probe2ExpKernel 1 p x y
            ∂(volume.prod volume)‖
      ≤ ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)‖ *
          ∫ p : ℝ × ℝ, ‖probe2BromwichWeight P1 P2 1 p * probe2ExpKernel 1 p x y‖
            ∂(volume.prod volume) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
    _ ≤ ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)‖ *
          ∫ p : ℝ × ℝ, (8 * (1 + x + y) ^ 3) * Φ1 p ∂(volume.prod volume) :=
        mul_le_mul_of_nonneg_left
          (integral_mono (hcert.integrable hΦ1).norm (hΦ1.const_mul _) hcert.norm_le)
          (norm_nonneg _)
    _ = C2 * (1 + x + y) ^ 3 := by
        rw [integral_const_mul]; dsimp [C2]; ring

/-- **Exact 2D Laplace Transform of `probe1Density P`**:
For `0 < s.re`, `0 < t.re`, and `1 ≤ σ`, `laplace2D (probe1Density P) s t` equals the 1D vertical
Bromwich integral of `P.bandLaplace (σ + i τ) * (s + t + w) / ((s + t)(s + w)(t + w))`. -/
theorem laplace2D_probe1Density (P : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    laplace2D (fun x y => ((probe1Density P x y : ℝ) : ℂ)) s t =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ τ : ℝ, P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) *
          ((s + t + ((σ : ℂ) + (τ : ℂ) * I)) /
            ((s + t) * (s + ((σ : ℂ) + (τ : ℂ) * I)) * (t + ((σ : ℂ) + (τ : ℂ) * I)))) := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  have hP_pb := isPolyBounded2D_probe1Density P
  have hP_prod := integrable_prod_laplace2D_integrand hP_pb hs ht
  unfold laplace2D
  refine ((integral_prod _ hP_prod).symm).trans ?_
  let G : (ℝ × ℝ) → ℝ → ℂ := fun xy τ =>
    if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then
      Complex.exp (-(xy.1 : ℂ) * s - (xy.2 : ℂ) * t) *
        (P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) *
          probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I))) xy.1 xy.2)
    else 0
  have hpt_xy : ∀ xy : ℝ × ℝ,
      (if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then
        Complex.exp (-(xy.1 : ℂ) * s - (xy.2 : ℂ) * t) * ((probe1Density P xy.1 xy.2 : ℝ) : ℂ)
      else 0) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ : ℝ, G xy τ := by
    intro ⟨x, y⟩
    dsimp [G]
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, probe1Density_bromwich P hσ1 x y, ← mul_assoc,
        mul_comm (Complex.exp _) (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc,
        ← integral_const_mul]
      refine congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
        (integral_congr_ae (Eventually.of_forall fun τ => ?_))
      dsimp only
      rw [ite_eq_left hxy]
    · simp only [hxy, ↓reduceIte, integral_zero, mul_zero]
  simp_rw [hpt_xy]
  rw [integral_const_mul]
  congr 1
  have hG_m : Measurable (Function.uncurry G) := by
    have hs_set : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.1 ∧ 0 ≤ q.1.2} :=
      (measurableSet_Ici.preimage (measurable_fst.comp measurable_fst)).inter
        (measurableSet_Ici.preimage (measurable_snd.comp measurable_fst))
    refine Measurable.ite hs_set ?_ measurable_const
    have hcont : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        Complex.exp (-(q.1.1 : ℂ) * s - (q.1.2 : ℂ) * t) *
          (P.bandLaplace ((σ : ℂ) + (q.2 : ℂ) * I) *
            probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (q.2 : ℂ) * I)))
              q.1.1 q.1.2)) := by
      unfold probe1KernelC SmoothTruncProbe.bandLaplace SmoothTruncProbe.laplaceWeight
      refine Continuous.mul (by fun_prop)
        (Continuous.mul (Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) ?_))
          (by fun_prop))
      refine continuous_finsetSum _ (fun j _ => Continuous.div continuous_const (by fun_prop) ?_)
      intro q; exact pow_ne_zero (j + 1) (norm_vertical_ne_zero hσ_pos q.2)
    exact hcont.measurable
  let dom_xy : ℝ × ℝ → ℝ := fun xy =>
    if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then
      ‖Complex.exp (-(xy.1 : ℂ) * s - (xy.2 : ℂ) * t) * (1 : ℂ)‖
    else 0
  have hdom_xy : Integrable dom_xy (volume.prod volume) := by
    have h1 := (integrable_prod_laplace2D_integrand (isPolyBounded2D_const_mul 1
      (isPolyBounded2D_tensor2D (isPolyBounded1D_const 1) (isPolyBounded1D_const 1))) hs ht).norm
    refine h1.congr (Eventually.of_forall fun xy => ?_)
    dsimp [dom_xy, tensor2D]
    by_cases hxy : 0 ≤ xy.1 ∧ 0 ≤ xy.2 <;> simp [hxy]
  have hG_int : Integrable (Function.uncurry G) ((volume.prod volume).prod volume) := by
    refine (hdom_xy.mul_prod (P.integrable_norm_bandLaplace hσ1)).mono'
      hG_m.aestronglyMeasurable (Eventually.of_forall fun ⟨xy, τ⟩ => ?_)
    dsimp [Function.uncurry, G, dom_xy]
    by_cases hxy : 0 ≤ xy.1 ∧ 0 ≤ xy.2
    · rw [ite_eq_left hxy, ite_eq_left hxy, mul_one, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) ?_) (norm_nonneg _)
      unfold probe1KernelC
      have h1 : ‖Complex.exp (-((|xy.1 - xy.2| : ℝ) : ℂ) * ((σ : ℂ) + (τ : ℂ) * I))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : (-((|xy.1 - xy.2| : ℝ) : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)).re =
            -|xy.1 - xy.2| * σ := by simp [mul_re]
        rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (xy.1 - xy.2), hσ1])
      have h2 : ‖Complex.exp (-((xy.1 + xy.2 : ℝ) : ℂ) * ((σ : ℂ) + (τ : ℂ) * I))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : (-((xy.1 + xy.2 : ℝ) : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)).re =
            -(xy.1 + xy.2) * σ := by simp [mul_re]
        rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith [hxy.1, hxy.2, hσ1])
      have hnh : ‖((1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hnh]; linarith only [h1, h2]
    · simp only [hxy, ↓reduceIte, zero_mul, norm_zero, le_rfl]
  rw [integral_integral_swap (μ := volume.prod volume) (ν := volume) hG_int]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  dsimp only
  have hker_pb : IsPolyBounded2D
      (probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)))) :=
    isPolyBounded2D_probe1KernelC_exp (by simp; linarith only [hσ1])
  have hker_prod := integrable_prod_laplace2D_integrand hker_pb hs ht
  have hpull : (fun xy : ℝ × ℝ => G xy τ) =
      fun xy : ℝ × ℝ => P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) *
        (if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then
          Complex.exp (-(xy.1 : ℂ) * s - (xy.2 : ℂ) * t) *
            probe1KernelC (fun l => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (τ : ℂ) * I))) xy.1 xy.2
        else 0) := by
    ext xy; dsimp [G]
    by_cases hxy : 0 ≤ xy.1 ∧ 0 ≤ xy.2
    · rw [ite_eq_left hxy, ite_eq_left hxy]; ring
    · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]
  rw [hpull, integral_const_mul, integral_prod _ hker_prod]
  exact congrArg (P.bandLaplace ((σ : ℂ) + (τ : ℂ) * I) * ·)
    (laplace2D_probe1_exp hs ht (by simp; linarith only [hσ1]))

/-- **Exact 2D Laplace Transform of `probe2Density P1 P2`**:
For `0 < s.re`, `0 < t.re`, and `1 ≤ σ`, `laplace2D (probe2Density P1 P2) s t` equals the double
vertical Bromwich integral of `P1.bandLaplace u * P2.bandLaplace v` against the rational response
`(T_u * T_v / (s + t)) * (1 + s * t / ((u + v)(u + v + s + t)))`. -/
theorem laplace2D_probe2Density (P1 P2 : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    laplace2D (fun x y => ((probe2Density P1 P2 x y : ℝ) : ℂ)) s t =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ p : ℝ × ℝ,
          let u : ℂ := (σ : ℂ) + (p.1 : ℂ) * I
          let v : ℂ := (σ : ℂ) + (p.2 : ℂ) * I
          probe2BromwichWeight P1 P2 σ p *
            ((((s + t + u) / ((s + u) * (t + u))) * ((s + t + v) / ((s + v) * (t + v))) / (s + t)) *
              (1 + s * t / ((u + v) * ((u + v) + (s + t))))) ∂(volume.prod volume) := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  have hP2_pb := isPolyBounded2D_probe2Density P1 P2
  have hP2_prod := integrable_prod_laplace2D_integrand hP2_pb hs ht
  unfold laplace2D
  refine ((integral_prod _ hP2_prod).symm).trans ?_
  let G : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun xy p =>
    if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then
      Complex.exp (-(xy.1 : ℂ) * s - (xy.2 : ℂ) * t) *
        (probe2BromwichWeight P1 P2 σ p * probe2ExpKernel σ p xy.1 xy.2)
    else 0
  have hpt_xy : ∀ xy : ℝ × ℝ,
      (if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then
        Complex.exp (-(xy.1 : ℂ) * s - (xy.2 : ℂ) * t) * ((probe2Density P1 P2 xy.1 xy.2 : ℝ) : ℂ)
      else 0) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) * ∫ p : ℝ × ℝ, G xy p ∂(volume.prod volume) := by
    intro ⟨x, y⟩
    dsimp [G]
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, probe2Density_bromwich P1 P2 hσ1 hxy.1 hxy.2, ← mul_assoc,
        mul_comm (Complex.exp _) ((((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)), mul_assoc,
        ← integral_const_mul]
      refine congrArg ((((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) * ·)
        (integral_congr_ae (Eventually.of_forall fun p => ?_))
      dsimp only
      rw [ite_eq_left hxy]
    · simp only [hxy, ↓reduceIte, integral_zero, mul_zero]
  simp_rw [hpt_xy]
  rw [integral_const_mul]
  congr 1
  have hG_m : Measurable (Function.uncurry G) := by
    have hs_set : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ q.1.1 ∧ 0 ≤ q.1.2} :=
      (measurableSet_Ici.preimage (measurable_fst.comp measurable_fst)).inter
        (measurableSet_Ici.preimage (measurable_snd.comp measurable_fst))
    refine Measurable.ite hs_set ?_ measurable_const
    have hw_m : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => probe2BromwichWeight P1 P2 σ q.2) :=
      ((continuous_probe2BromwichWeight P1 P2 hσ1).comp continuous_snd).measurable
    have hker_m : Measurable (fun qp : (ℝ × ℝ) × (ℝ × ℝ) =>
        probe2ExpKernel σ qp.1 qp.2.1 qp.2.2) := by
      unfold probe2ExpKernel
      exact measurable_param_probe2KernelC
        (b := fun (p : ℝ × ℝ) (l : ℝ) => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
        (bp := fun (p : ℝ × ℝ) (l : ℝ) =>
          -((σ : ℂ) + (p.1 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.1 : ℂ) * I)))
        (e := fun (p : ℝ × ℝ) (l : ℝ) => Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
        (ep := fun (p : ℝ × ℝ) (l : ℝ) =>
          -((σ : ℂ) + (p.2 : ℂ) * I) * Complex.exp (-(l : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
        (by fun_prop : Continuous fun pl : (ℝ × ℝ) × ℝ =>
          Complex.exp (-(pl.2 : ℂ) * ((σ : ℂ) + (pl.1.1 : ℂ) * I))).measurable
        (by fun_prop : Continuous fun pl : (ℝ × ℝ) × ℝ =>
          -((σ : ℂ) + (pl.1.1 : ℂ) * I) *
            Complex.exp (-(pl.2 : ℂ) * ((σ : ℂ) + (pl.1.1 : ℂ) * I))).measurable
        (by fun_prop : Continuous fun pl : (ℝ × ℝ) × ℝ =>
          Complex.exp (-(pl.2 : ℂ) * ((σ : ℂ) + (pl.1.2 : ℂ) * I))).measurable
        (by fun_prop : Continuous fun pl : (ℝ × ℝ) × ℝ =>
          -((σ : ℂ) + (pl.1.2 : ℂ) * I) *
            Complex.exp (-(pl.2 : ℂ) * ((σ : ℂ) + (pl.1.2 : ℂ) * I))).measurable
    have hker_sw : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        probe2ExpKernel σ q.2 q.1.1 q.1.2) :=
      measurable_comp_eq hker_m measurable_swap (fun ⟨_, _⟩ => rfl)
    have hexp_xy : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        Complex.exp (-(q.1.1 : ℂ) * s - (q.1.2 : ℂ) * t)) :=
      (by fun_prop : Continuous _).measurable
    have hprod := hexp_xy.mul (hw_m.mul hker_sw)
    exact measurable_comp_eq hprod measurable_id (fun ⟨_, _⟩ => rfl)
  let F_poly : ℝ → ℝ → ℂ := fun x y => (((8 * (1 + max 0 x + max 0 y) ^ 3 : ℝ)) : ℂ)
  have hF_poly : IsPolyBounded2D F_poly := by
    refine ⟨(by dsimp [F_poly]; fun_prop : Continuous (Function.uncurry F_poly)).measurable,
      8, 3, by norm_num, fun x y hx hy => ?_⟩
    dsimp [F_poly]
    rw [Complex.norm_real, max_eq_right hx, max_eq_right hy,
      Real.norm_of_nonneg (by positivity)]
  let dom_xy : ℝ × ℝ → ℝ := fun xy =>
    ‖if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then
      Complex.exp (-(xy.1 : ℂ) * s - (xy.2 : ℂ) * t) * F_poly xy.1 xy.2 else 0‖
  have hdom_xy : Integrable dom_xy (volume.prod volume) :=
    (integrable_prod_laplace2D_integrand hF_poly hs ht).norm
  have hΦ_int := integrable_probe2BromwichDom P1 P2 hσ1
  have hG_int : Integrable (Function.uncurry G)
      ((volume.prod volume).prod (volume.prod volume)) := by
    refine (hdom_xy.mul_prod hΦ_int).mono' hG_m.aestronglyMeasurable
      (Eventually.of_forall fun ⟨xy, p⟩ => ?_)
    dsimp [Function.uncurry, G, dom_xy, F_poly]
    by_cases hxy : 0 ≤ xy.1 ∧ 0 ≤ xy.2
    · rw [ite_eq_left hxy, ite_eq_left hxy, norm_mul (Complex.exp _), norm_mul (Complex.exp _),
        Complex.norm_real, max_eq_right hxy.1, max_eq_right hxy.2,
        Real.norm_of_nonneg (by linarith [pow_nonneg (by linarith [hxy.1, hxy.2] : 0 ≤ 1 + xy.1 + xy.2) 3]),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hasBromwich2_probe2KernelC P1 P2 hσ1 hxy.1 hxy.2).norm_le p)
        (norm_nonneg _)
    · simp only [hxy, ↓reduceIte, norm_zero, zero_mul, le_rfl]
  rw [integral_integral_swap (μ := volume.prod volume) (ν := volume.prod volume) hG_int]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  let u : ℂ := (σ : ℂ) + (p.1 : ℂ) * I
  let v : ℂ := (σ : ℂ) + (p.2 : ℂ) * I
  have hu_re : 0 < u.re := by dsimp [u]; simp [hσ_pos]
  have hv_re : 0 < v.re := by dsimp [v]; simp [hσ_pos]
  rcases laplace2D_probe2_exp_full hs ht hu_re hv_re with ⟨hpb_exp, hlap_exp⟩
  have hker_int := integrable_prod_laplace2D_integrand hpb_exp hs ht
  have hpull : (fun xy : ℝ × ℝ => G xy p) =
      fun xy : ℝ × ℝ => probe2BromwichWeight P1 P2 σ p *
        (if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then
          Complex.exp (-(xy.1 : ℂ) * s - (xy.2 : ℂ) * t) *
            probe2KernelC
              (fun l => Complex.exp (-(l : ℂ) * u))
              (fun l => -u * Complex.exp (-(l : ℂ) * u))
              (fun l => Complex.exp (-(l : ℂ) * v))
              (fun l => -v * Complex.exp (-(l : ℂ) * v)) xy.1 xy.2
        else 0) := by
    ext xy; dsimp [G, probe2ExpKernel, u, v]
    by_cases hxy : 0 ≤ xy.1 ∧ 0 ≤ xy.2
    · rw [ite_eq_left hxy, ite_eq_left hxy]; ring
    · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]
  rw [hpull, integral_const_mul, integral_prod _ hker_int]
  exact congrArg (probe2BromwichWeight P1 P2 σ p * ·) hlap_exp

end TruthMines.UnconditionalPrimeGaps

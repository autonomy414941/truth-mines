/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth

/-!
# Complex Second-Order Euler–Maclaurin Representation and Vertical Bounds for $\zeta(s)$

Establishes:
1. The entire pole-cleared Riemann zeta function `zetaMulSubOne s = (s - 1) ζ(s)` (`= 1` at `s = 1`)
   together with uniform local boundedness and Lipschitz bounds near `s = 1`.
2. The exact complex second-order trapezoid Euler–Maclaurin representation of `riemannZeta s` on
   the half-plane `{s : ℂ | -1 < s.re ∧ s ≠ 1}` for every cutoff `N ≥ 1`.
3. Exact value and termwise derivative of `∑' n, trapezoidTerm n s` at `s = 1` (`γ - 1/2` and
   `-∑' n, ∫ (x - (n+1))(n+2 - x) log x / x^3 dx`).
4. Uniform vertical logarithmic growth on `{1 ≤ s.re}` and polynomial strip growth on
   `{0 < s.re ≤ 1}`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Analytic

open Filter MeasureTheory Set Complex DirichletCharacter
open scoped BigOperators Topology Real

noncomputable section

/-! ## 1. Entire Pole-Cleared Riemann Zeta Function `(s - 1) ζ(s)` -/

/-- Pole-cleared Riemann zeta, the conductor-one trivial instance of the native
pole-free Dirichlet L-function. -/
abbrev zetaMulSubOne : ℂ → ℂ :=
  poleFreeLFunction (1 : DirichletCharacter ℂ 1)

/-- The native conductor-one regularization agrees with the point-updated
residue formula for Riemann zeta at every complex argument. -/
theorem zetaMulSubOne_eq_update :
    zetaMulSubOne = Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 := by
  funext s
  rcases eq_or_ne s 1 with rfl | hs
  · simp [zetaMulSubOne, poleFreeLFunction, LFunctionTrivChar₁]
  · rw [Function.update_of_ne hs]
    rw [zetaMulSubOne, poleFreeLFunction, ite_eq_left rfl, LFunctionTrivChar₁,
      Function.update_of_ne hs, LFunctionTrivChar, LFunction_modOne_eq]

@[simp]
lemma zetaMulSubOne_one : zetaMulSubOne 1 = 1 := by
  rw [zetaMulSubOne_eq_update, Function.update_self]

lemma zetaMulSubOne_eq_of_ne {s : ℂ} (hs : s ≠ 1) :
    zetaMulSubOne s = (s - 1) * riemannZeta s := by
  rw [zetaMulSubOne_eq_update, Function.update_of_ne hs]

lemma riemannZeta_eq_zetaMulSubOne_div {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s = zetaMulSubOne s / (s - 1) := by
  rw [zetaMulSubOne_eq_of_ne hs, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)]

theorem differentiable_zetaMulSubOne : Differentiable ℂ zetaMulSubOne :=
  differentiable_poleFreeLFunction (1 : DirichletCharacter ℂ 1)

theorem continuous_zetaMulSubOne : Continuous zetaMulSubOne :=
  differentiable_zetaMulSubOne.continuous

/-- On any closed ball `‖z‖ ≤ R` around `0` (`s = 1 + z`), `zetaMulSubOne (1 + z)` is uniformly
bounded and Lipschitz at `z = 0`. -/
theorem exists_zetaMulSubOne_ball_bounds (R : ℝ) (hR : 0 < R) :
    ∃ M L : ℝ, 1 ≤ M ∧ 0 < L ∧
      ∀ z : ℂ, ‖z‖ ≤ R →
        ‖zetaMulSubOne (1 + z)‖ ≤ M ∧ ‖zetaMulSubOne (1 + z) - 1‖ ≤ L * ‖z‖ := by
  let B : Set ℂ := Metric.closedBall (1 : ℂ) R
  have hB_comp : IsCompact B := isCompact_closedBall (1 : ℂ) R
  have hB_conv : Convex ℝ B := convex_closedBall (1 : ℂ) R
  have hB_nonempty : B.Nonempty := ⟨1, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨w₀, _, hw₀⟩ := hB_comp.exists_isMaxOn hB_nonempty
    (continuous_norm.comp continuous_zetaMulSubOne).continuousOn
  have h_an : AnalyticOnNhd ℂ zetaMulSubOne Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr differentiable_zetaMulSubOne
  have hderiv_cont : Continuous (deriv zetaMulSubOne) :=
    continuousOn_univ.mp h_an.deriv.continuousOn
  obtain ⟨w₁, _, hw₁⟩ := hB_comp.exists_isMaxOn hB_nonempty
    (continuous_norm.comp hderiv_cont).continuousOn
  refine ⟨max 1 ‖zetaMulSubOne w₀‖, max 1 ‖deriv zetaMulSubOne w₁‖,
    le_max_left _ _, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hz
  have hmem : 1 + z ∈ B := by
    simp only [B, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hz
  have hmem1 : (1 : ℂ) ∈ B := Metric.mem_closedBall_self hR.le
  refine ⟨le_trans (hw₀ hmem) (le_max_right _ _), ?_⟩
  have hmvt := hB_conv.norm_image_sub_le_of_norm_deriv_le
    (fun w _ => differentiable_zetaMulSubOne w)
    (fun w hw => le_trans (hw₁ hw) (le_max_right 1 ‖deriv zetaMulSubOne w₁‖))
    hmem1 hmem
  simpa [zetaMulSubOne_one] using hmvt

/-! ## 2. Complex Second-Order Trapezoid Euler–Maclaurin Representation of $\zeta(s)$ -/

/-- The $n$-th second-order Euler–Maclaurin trapezoid integral on $[n + 1, n + 2]$. -/
def trapezoidTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
    ((((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))

/-- Holomorphic antiderivative on `slitPlane` for the trapezoid integration-by-parts identity. -/
private def trapezoidAntiderivComplex (a s z : ℂ) : ℂ :=
  (z ^ (1 - s)) / (s - 1) +
    ((z - a - (1 : ℂ) / 2) * z ^ (-s)) -
    (s / 2) * (((z - a) * (a + 1 - z)) * z ^ (-s - 1))

private lemma hasDerivAt_trapezoidAntideriv (a : ℝ) {s : ℂ} (hs : s ≠ 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => trapezoidAntiderivComplex (a : ℂ) s (t : ℂ))
      ((s * (s + 1) / 2) *
        ((((x - a) * (a + 1 - x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))) x := by
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hc1 := ((hasDerivAt_id (x : ℂ)).cpow_const (c := 1 - s) hslit).div_const (s - 1)
  have hc2p : HasDerivAt (fun z : ℂ => z - (a : ℂ) - (1 : ℂ) / 2) 1 (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).sub_const (a : ℂ)).sub_const ((1 : ℂ) / 2)
  have hc2 := hc2p.mul ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s) hslit)
  have hc3p : HasDerivAt (fun z : ℂ => (z - (a : ℂ)) * ((a : ℂ) + 1 - z))
      (1 * ((a : ℂ) + 1 - (x : ℂ)) + ((x : ℂ) - (a : ℂ)) * (0 - 1)) (x : ℂ) :=
    ((hasDerivAt_id (x : ℂ)).sub_const (a : ℂ)).mul
      ((hasDerivAt_const (x : ℂ) ((a : ℂ) + 1)).sub (hasDerivAt_id (x : ℂ)))
  have hc3 := (hc3p.mul ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s - 1) hslit)).const_mul (s / 2)
  have htot := ((hc1.add hc2).sub hc3).comp_ofReal
  refine htot.congr_deriv ?_
  dsimp only [id]
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have he1 : (1 - s) - 1 = -s := by ring
  have he2 : (-s) - 1 = -s - 1 := by ring
  have he3 : (-s - 1) - 1 = -s - 2 := by ring
  rw [he1, he2, he3]
  push_cast
  field_simp [hne]
  ring

/-- Exact single-interval trapezoid Euler–Maclaurin identity on $[n + 1, n + 2]$ for all $s \neq 1$. -/
lemma trapezoidStep_eq (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    (s * (s + 1) / 2) * trapezoidTerm n s =
      (((n + 2 : ℝ) : ℂ) ^ (1 - s) - ((n + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        ((1 : ℂ) / 2) * (((n + 1 : ℝ) : ℂ) ^ (-s) + ((n + 2 : ℝ) : ℂ) ^ (-s)) := by
  let a : ℝ := (n : ℝ) + 1
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun t : ℝ => trapezoidAntiderivComplex (a : ℂ) s (t : ℂ))
        ((s * (s + 1) / 2) *
          ((((x - a) * (a + 1 - x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact hasDerivAt_trapezoidAntideriv a hs (lt_of_lt_of_le ha_pos hx.1)
  have hint : IntervalIntegrable
      (fun x : ℝ => (s * (s + 1) / 2) *
        ((((x - a) * (a + 1 - x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))) volume a (a + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    refine (continuousOn_of_forall_continuousAt (fun x hx => ?_)).integrableOn_Icc
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    refine continuousAt_const.mul (ContinuousAt.mul ?_ ?_)
    · have hc : Continuous (fun x : ℝ => (((x - a) * (a + 1 - x) : ℝ) : ℂ)) := by fun_prop
      exact hc.continuousAt
    · exact (Complex.continuousAt_ofReal_cpow_const x (-s - 2) (Or.inr hx_pos.ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hmul :
      ∫ x : ℝ in a..(a + 1),
        (s * (s + 1) / 2) * ((((x - a) * (a + 1 - x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) =
      (s * (s + 1) / 2) * trapezoidTerm n s := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    dsimp [trapezoidTerm, a]
    have ha1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [ha1]
  rw [← hmul, hftc]
  dsimp [trapezoidAntiderivComplex, a]
  have ha1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [ha1]
  push_cast
  ring

lemma trapezoid_weight_integral (a : ℝ) :
    ∫ x : ℝ in a..(a + 1), (x - a) * (a + 1 - x) = (1 : ℝ) / 6 := by
  have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun t : ℝ => (t - a) ^ 2 / 2 - (t - a) ^ 3 / 3)
        ((x - a) * (a + 1 - x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 := ((h1.pow 2).div_const 2).sub ((h1.pow 3).div_const 3)
    refine h2.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun x : ℝ => (x - a) * (a + 1 - x)) volume a (a + 1) :=
    (by fun_prop : Continuous (fun x : ℝ => (x - a) * (a + 1 - x))).intervalIntegrable a (a + 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Uniform norm bound on `trapezoidTerm n s` for `s.re ≥ -2` (and in particular `s.re > -1`). -/
lemma norm_trapezoidTerm_le (n : ℕ) {s : ℂ} (hs : -2 ≤ s.re) :
    ‖trapezoidTerm n s‖ ≤ ((1 : ℝ) / 6) * ((n + 1 : ℝ) ^ (-s.re - 2)) := by
  unfold trapezoidTerm
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hbound : ∀ x ∈ Set.Ioc (n + 1 : ℝ) (n + 2 : ℝ),
      ‖((((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))‖ ≤
        ((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x)) * ((n + 1 : ℝ) ^ (-s.re - 2)) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_le_of_lt (by positivity) hx.1
    have hw_nonneg : 0 ≤ (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) :=
      mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nonneg,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hexp : (-s - 2).re = -s.re - 2 := by simp
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le (by linarith)
  have hint : IntervalIntegrable
      (fun x : ℝ => ((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x)) * ((n + 1 : ℝ) ^ (-s.re - 2)))
      volume (n + 1 : ℝ) (n + 2 : ℝ) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hle
    (Eventually.of_forall hbound) hint
  refine hnorm.trans ?_
  have ha1 : (n + 2 : ℝ) = (n + 1 : ℝ) + 1 := by ring
  rw [intervalIntegral.integral_mul_const, ha1, trapezoid_weight_integral (n + 1 : ℝ)]

lemma summable_trapezoidTerm {s : ℂ} (hs : -1 < s.re) :
    Summable (fun n : ℕ => trapezoidTerm n s) := by
  have hsum_real : Summable (fun n : ℕ => ((1 : ℝ) / 6) * (((n : ℝ) + 1) ^ (-s.re - 2))) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (-s.re - 2))) :=
      (Real.summable_nat_rpow (p := -s.re - 2)).mpr (by linarith)
    have hp1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-s.re - 2))) :=
      (summable_nat_add_iff 1).mpr hp
    simpa [Nat.cast_add, Nat.cast_one] using hp1.mul_left ((1 : ℝ) / 6)
  exact Summable.of_norm_bounded hsum_real (fun n => norm_trapezoidTerm_le n (by linarith))

/-- Each `trapezoidTerm n` is entire on `ℂ`, with derivative given by multiplying the integrand
by `-log x`. -/
lemma hasDerivAt_trapezoidTerm (n : ℕ) (s₀ : ℂ) :
    HasDerivAt (trapezoidTerm n)
      (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        -((((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) * Real.log x : ℝ) : ℂ) *
          (x : ℂ) ^ (-s₀ - 2))) s₀ := by
  let a : ℝ := (n : ℝ) + 1
  let b : ℝ := (n : ℝ) + 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let F : ℂ → ℝ → ℂ := fun s x =>
    ((((x - a) * (b - x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))
  let F' : ℂ → ℝ → ℂ := fun s x =>
    -((((x - a) * (b - x) * Real.log x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))
  let Bnd : ℝ → ℝ := fun _ => (b - a) ^ 2 * Real.log b * (b ^ (|s₀.re| + 4) + 1)
  have hF_cont : ∀ s : ℂ, ContinuousOn (F s) (Set.Icc a b) := by
    intro s
    refine continuousOn_of_forall_continuousAt (fun x hx => ?_)
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    refine ContinuousAt.mul ?_ (Complex.continuousAt_ofReal_cpow_const x (-s - 2) (Or.inr hx_pos.ne'))
    have hc : Continuous (fun x : ℝ => (((x - a) * (b - x) : ℝ) : ℂ)) := by fun_prop
    exact hc.continuousAt
  have h1 : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.uIoc a b)) := by
    refine Eventually.of_forall (fun s => ?_)
    rw [Set.uIoc_of_le hab]
    exact ((hF_cont s).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h2 : IntervalIntegrable (F s₀) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hF_cont s₀).integrableOn_Icc
  have h3 : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab]
    have hcont : ContinuousOn (F' s₀) (Set.Icc a b) := by
      refine continuousOn_of_forall_continuousAt (fun x hx => ?_)
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      refine ContinuousAt.neg (ContinuousAt.mul ?_
        (Complex.continuousAt_ofReal_cpow_const x (-s₀ - 2) (Or.inr hx_pos.ne')))
      have hc1 : ContinuousAt (fun x : ℝ => (x - a) * (b - x)) x :=
        (by fun_prop : Continuous (fun x : ℝ => (x - a) * (b - x))).continuousAt
      have hc2 : ContinuousAt Real.log x := Real.continuousAt_log hx_pos.ne'
      exact Complex.continuous_ofReal.continuousAt.comp (hc1.mul hc2)
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h4 : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
      ∀ s ∈ Metric.ball s₀ 1, ‖F' s x‖ ≤ Bnd x := by
    refine Eventually.of_forall (fun x hx s hs => ?_)
    rw [Set.uIoc_of_le hab] at hx
    have hx_ge1 : 1 ≤ x := by dsimp [a] at hx; linarith [hx.1]
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
    have hb_ge1 : 1 ≤ b := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp [b]; linarith
    have hw_nonneg : 0 ≤ (x - a) * (b - x) :=
      mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    have hw_le : (x - a) * (b - x) ≤ (b - a) ^ 2 := by nlinarith [hx.1, hx.2]
    have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
    have hlog_le : Real.log x ≤ Real.log b := Real.log_le_log hx_pos hx.2
    dsimp [F', Bnd]
    rw [norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hw_nonneg hlog_nonneg),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hs_re : (-s - 2).re ≤ |s₀.re| + 4 := by
      have hdist : |s.re - s₀.re| < 1 :=
        lt_of_le_of_lt (Complex.abs_re_le_norm (s - s₀)) (by simpa [dist_eq_norm] using hs)
      have h2re : (-s - 2).re = -s.re - 2 := by simp
      rw [h2re]
      linarith [neg_le_abs s₀.re, (abs_lt.mp hdist).1, (abs_lt.mp hdist).2]
    have hrpow : x ^ (-s - 2).re ≤ b ^ (|s₀.re| + 4) + 1 := by
      calc
        x ^ (-s - 2).re ≤ x ^ (|s₀.re| + 4) := Real.rpow_le_rpow_of_exponent_le hx_ge1 hs_re
        _ ≤ b ^ (|s₀.re| + 4) := Real.rpow_le_rpow hx_pos.le hx.2 (by positivity)
        _ ≤ b ^ (|s₀.re| + 4) + 1 := by linarith
    refine mul_le_mul (mul_le_mul hw_le hlog_le hlog_nonneg (sq_nonneg _))
      hrpow (Real.rpow_nonneg hx_pos.le _)
      (mul_nonneg (sq_nonneg _) (Real.log_nonneg hb_ge1))
  have h5 : IntervalIntegrable Bnd volume a b := by
    dsimp [Bnd]; exact intervalIntegrable_const
  have h6 : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
      ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun w => F w x) (F' s x) s := by
    refine Eventually.of_forall (fun x hx s _ => ?_)
    rw [Set.uIoc_of_le hab] at hx
    have hx_pos : 0 < x := lt_trans ha_pos hx.1
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hexp : HasDerivAt (fun w : ℂ => -w - 2) (-1 : ℂ) s := by
      simpa using (hasDerivAt_id s).neg.sub_const (2 : ℂ)
    have hcpow : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 2))
        ((x : ℂ) ^ (-s - 2) * Complex.log (x : ℂ) * (-1)) s :=
      hexp.const_cpow (Or.inl hx_ne)
    have hmul := hcpow.const_mul ((((x - a) * (b - x) : ℝ) : ℂ))
    refine hmul.congr_deriv ?_
    dsimp [F']
    rw [← Complex.ofReal_log hx_pos.le]
    push_cast
    ring
  have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ zero_lt_one) h1 h2 h3 h4 h5 h6).2
  dsimp only [F, F', a, b] at hres
  exact hres

lemma differentiable_trapezoidTerm (n : ℕ) : Differentiable ℂ (trapezoidTerm n) :=
  fun s => (hasDerivAt_trapezoidTerm n s).differentiableAt

lemma differentiableOn_tsum_trapezoidTerm :
    DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, trapezoidTerm n s) {s : ℂ | -1 < s.re} := by
  intro s₀ hs₀
  have hs₀_re : -1 < s₀.re := hs₀
  let σ : ℝ := (s₀.re + (-1)) / 2
  have hσ_gt : -1 < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < s₀.re := by dsimp [σ]; linarith
  let U : Set ℂ := {s : ℂ | σ < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsum : Summable (fun n : ℕ => ((1 : ℝ) / 6) * (((n : ℝ) + 1) ^ (-σ - 2))) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (-σ - 2))) :=
      (Real.summable_nat_rpow (p := -σ - 2)).mpr (by linarith)
    have hp1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-σ - 2))) :=
      (summable_nat_add_iff 1).mpr hp
    simpa [Nat.cast_add, Nat.cast_one] using hp1.mul_left ((1 : ℝ) / 6)
  have hdiffU : DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, trapezoidTerm n s) U := by
    refine differentiableOn_tsum_of_summable_norm hsum
      (fun n => (differentiable_trapezoidTerm n).differentiableOn) hU_open ?_
    intro n w hw
    have hw_re : σ < w.re := hw
    refine (norm_trapezoidTerm_le n (by linarith)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hσ_lt)).differentiableWithinAt

/-! ## 3. Global Trapezoid Identity on `{-1 < s.re}`, Cutoff Formula, and Value at `s = 1` -/

/-- Partial-sum telescoping of `trapezoidStep_eq` over `0 ≤ n < M`. -/
lemma trapezoid_partial_sum_eq (M : ℕ) {s : ℂ} (hs : s ≠ 1) :
    (∑ n ∈ Finset.range M, (((n + 1 : ℝ) : ℂ) ^ (-s))) =
      ((1 : ℂ) / (s - 1) + (1 : ℂ) / 2) -
        ((((M + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
          ((1 : ℂ) / 2) * (((M + 1 : ℝ) : ℂ) ^ (-s))) +
        (s * (s + 1) / 2) * ∑ n ∈ Finset.range M, trapezoidTerm n s := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hstep := trapezoidStep_eq M hs
    have hM2 : ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 2 := by push_cast; ring
    rw [hM2]
    linear_combination -hstep

/-- Pole-cleared second-order Euler–Maclaurin identity on `{1 < s.re}`. -/
private lemma zetaMulSubOne_eq_trapezoid_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaMulSubOne s =
      1 + (s - 1) / 2 +
        (s * (s + 1) * (s - 1) / 2) * ∑' n : ℕ, trapezoidTerm n s := by
  have hs_ne : s ≠ 1 := by
    intro h; rw [h, one_re] at hs; exact lt_irrefl 1 hs
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne
  suffices hzeta :
      riemannZeta s =
        (1 : ℂ) / (s - 1) + (1 : ℂ) / 2 +
          (s * (s + 1) / 2) * ∑' n : ℕ, trapezoidTerm n s by
    rw [zetaMulSubOne_eq_of_ne hs_ne, hzeta]
    field_simp [hsub_ne]
  have htsum_zeta : HasSum (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
    have hsumm : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-s.re))) :=
        (Real.summable_nat_rpow (p := -s.re)).mpr (by linarith)
      have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-s.re))) :=
        (summable_nat_add_iff 1).mpr h1
      refine Summable.of_norm_bounded h2 (fun n => ?_)
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hc : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, one_div, norm_inv,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_neg hpos.le]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact hsumm.hasSum
  have hlhs_tendsto :
      Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, (((n + 1 : ℝ) : ℂ) ^ (-s)))
        atTop (𝓝 (riemannZeta s)) := by
    refine htsum_zeta.tendsto_sum_nat.congr (fun M => ?_)
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hc : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, one_div, Complex.cpow_neg]
  have hnat : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have htail1 : Tendsto (fun M : ℕ => (((M + 1 : ℝ) : ℂ) ^ (1 - s))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hq : 0 < s.re - 1 := by linarith
    have h1 : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (-(s.re - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hq).comp hnat
    refine h1.congr (fun M => ?_)
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos (1 - s)]
    congr 1
    simp
  have htail2 : Tendsto (fun M : ℕ => (((M + 1 : ℝ) : ℂ) ^ (-s))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hq : 0 < s.re := by linarith
    have h1 : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (-s.re)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hq).comp hnat
    refine h1.congr (fun M => ?_)
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos (-s)]
    simp
  have htrap_tendsto :
      Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, trapezoidTerm n s)
        atTop (𝓝 (∑' n : ℕ, trapezoidTerm n s)) :=
    (summable_trapezoidTerm (by linarith)).hasSum.tendsto_sum_nat
  have hrhs_tendsto :
      Tendsto (fun M : ℕ =>
        ((1 : ℂ) / (s - 1) + (1 : ℂ) / 2) -
          ((((M + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
            ((1 : ℂ) / 2) * (((M + 1 : ℝ) : ℂ) ^ (-s))) +
          (s * (s + 1) / 2) * ∑ n ∈ Finset.range M, trapezoidTerm n s)
        atTop
        (𝓝 (((1 : ℂ) / (s - 1) + (1 : ℂ) / 2) - (0 / (s - 1) + ((1 : ℂ) / 2) * 0) +
          (s * (s + 1) / 2) * ∑' n : ℕ, trapezoidTerm n s)) :=
    (tendsto_const_nhds.sub ((htail1.div_const (s - 1)).add (htail2.const_mul ((1 : ℂ) / 2)))).add
      (htrap_tendsto.const_mul (s * (s + 1) / 2))
  have hlim := tendsto_nhds_unique hlhs_tendsto
    (hrhs_tendsto.congr (fun M => (trapezoid_partial_sum_eq M hs_ne).symm))
  simpa using hlim

/-- Pole-cleared second-order Euler–Maclaurin identity on the entire half-plane `{-1 < s.re}`. -/
theorem zetaMulSubOne_eq_trapezoid {s : ℂ} (hs : -1 < s.re) :
    zetaMulSubOne s =
      1 + (s - 1) / 2 +
        (s * (s + 1) * (s - 1) / 2) * ∑' n : ℕ, trapezoidTerm n s := by
  let U : Set ℂ := {w : ℂ | -1 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hx' : -1 < x.re := hx
    have hy' : -1 < y.re := hy
    change -1 < (a • x + b • y).re
    simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · have h1 : -a < a * x.re := by nlinarith
      have h2 : -b ≤ b * y.re := by nlinarith
      linarith
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
  let R : ℂ → ℂ := fun w =>
    1 + (w - 1) / 2 + (w * (w + 1) * (w - 1) / 2) * ∑' n : ℕ, trapezoidTerm n w
  have hL_an : AnalyticOnNhd ℂ zetaMulSubOne U :=
    (differentiable_zetaMulSubOne.differentiableOn).analyticOnNhd hU_open
  have hR_diff : DifferentiableOn ℂ R U := by
    refine DifferentiableOn.add (by fun_prop) (DifferentiableOn.mul (by fun_prop) ?_)
    exact differentiableOn_tsum_trapezoidTerm
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by change (-1 : ℝ) < (2 : ℂ).re; norm_num
  have hev : zetaMulSubOne =ᶠ[𝓝 (2 : ℂ)] R := by
    have hopen1 : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact eventuallyEq_of_mem hopen1 (fun w hw => zetaMulSubOne_eq_trapezoid_of_one_lt_re hw)
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_conv.isPreconnected h2_mem hev hs

/-- Second-order Euler–Maclaurin representation of `riemannZeta s` for `-1 < s.re` and `s ≠ 1`. -/
theorem riemannZeta_eq_trapezoid_one {s : ℂ} (hs : -1 < s.re) (hne : s ≠ 1) :
    riemannZeta s =
      (1 : ℂ) / (s - 1) + (1 : ℂ) / 2 +
        (s * (s + 1) / 2) * ∑' n : ℕ, trapezoidTerm n s := by
  rw [riemannZeta_eq_zetaMulSubOne_div hne, zetaMulSubOne_eq_trapezoid hs]
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub]

/-- Arbitrary-$N$ (`1 ≤ N`) cutoff second-order Euler–Maclaurin representation of `riemannZeta s`
on `{-1 < s.re ∧ s ≠ 1}`. -/
theorem riemannZeta_eq_trapezoid_cutoff (N : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : -1 < s.re) (hne : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
        (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        ((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)) +
        (s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s := by
  rw [riemannZeta_eq_trapezoid_one hs hne]
  have hsplit := (summable_trapezoidTerm hs).sum_add_tsum_nat_add (N - 1)
  rw [← hsplit]
  have hpart := trapezoid_partial_sum_eq (N - 1) hne
  have hNcast : (((N - 1 : ℕ) : ℝ) + 1 : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hN
  have hNcastC : ((((N - 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) = ((N : ℝ) : ℂ) :=
    congrArg Complex.ofReal hNcast
  rw [hNcastC] at hpart
  linear_combination -hpart

/-- Exact evaluation of the Euler–Maclaurin integral series at `s = 1`:
$\sum_{n = 0}^\infty \int_{n+1}^{n+2} \frac{(x - (n+1))(n+2 - x)}{x^3} \, dx = \gamma - \frac{1}{2}$. -/
theorem tsum_trapezoidTerm_one :
    ∑' n : ℕ, trapezoidTerm n 1 =
      (((Real.eulerMascheroniConstant - (1 : ℝ) / 2 : ℝ)) : ℂ) := by
  have hdiff := differentiableOn_tsum_trapezoidTerm
  have hmem : (1 : ℂ) ∈ {s : ℂ | -1 < s.re} := by simp
  have hopen : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ContinuousAt (fun s : ℂ => ∑' n : ℕ, trapezoidTerm n s) 1 :=
    (hdiff.differentiableAt (hopen.mem_nhds hmem)).continuousAt
  have hrhs_lim :
      Tendsto (fun s : ℂ => (1 : ℂ) / 2 + (s * (s + 1) / 2) * ∑' n : ℕ, trapezoidTerm n s)
        (𝓝[≠] 1) (𝓝 ((1 : ℂ) / 2 + ∑' n : ℕ, trapezoidTerm n 1)) := by
    have hc : Tendsto (fun s : ℂ => (1 : ℂ) / 2 + (s * (s + 1) / 2) * ∑' n : ℕ, trapezoidTerm n s)
        (𝓝 1) (𝓝 ((1 : ℂ) / 2 + ((1 : ℂ) * (1 + 1) / 2) * ∑' n : ℕ, trapezoidTerm n 1)) :=
      tendsto_const_nhds.add (((continuous_id.mul (continuous_id.add continuous_const)).div_const 2).tendsto 1 |>.mul hcont.tendsto)
    simpa using hc.mono_left nhdsWithin_le_nhds
  have hlhs_lim :
      Tendsto (fun s : ℂ => (1 : ℂ) / 2 + (s * (s + 1) / 2) * ∑' n : ℕ, trapezoidTerm n s)
        (𝓝[≠] 1) (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
    refine tendsto_riemannZeta_sub_one_div.congr' ?_
    have hnhds : {s : ℂ | -1 < s.re} ∈ 𝓝 (1 : ℂ) := hopen.mem_nhds hmem
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnhds, self_mem_nhdsWithin]
      with s hs hne
    rw [riemannZeta_eq_trapezoid_one hs hne]
    ring
  have hEq := tendsto_nhds_unique hrhs_lim hlhs_lim
  push_cast
  linear_combination hEq

/-- Termwise derivative of `∑' n, trapezoidTerm n s` at `s = 1`. -/
theorem hasSum_deriv_trapezoidTerm_one :
    HasSum
      (fun n : ℕ =>
        ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
          -((((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) * Real.log x : ℝ) : ℂ) *
            (x : ℂ) ^ (-(3 : ℂ))))
      (deriv (fun s : ℂ => ∑' n : ℕ, trapezoidTerm n s) 1) := by
  let U : Set ℂ := {s : ℂ | (0 : ℝ) < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsum : Summable (fun n : ℕ => ((1 : ℝ) / 6) * (((n : ℝ) + 1) ^ (-(2 : ℝ)))) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (-(2 : ℝ)))) :=
      (Real.summable_nat_rpow (p := -2)).mpr (by norm_num)
    have hp1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)))) :=
      (summable_nat_add_iff 1).mpr hp
    simpa [Nat.cast_add, Nat.cast_one] using hp1.mul_left ((1 : ℝ) / 6)
  have hraw := hasSum_deriv_of_summable_norm (F := trapezoidTerm) hsum
    (fun n => (differentiable_trapezoidTerm n).differentiableOn) hU_open
    (fun n w hw => by
      have hw0 : 0 < w.re := hw
      refine (norm_trapezoidTerm_le n (by linarith)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    (by change (0 : ℝ) < (1 : ℂ).re; norm_num : (1 : ℂ) ∈ U)
  have hfun :
      (fun n : ℕ => deriv (trapezoidTerm n) 1) =
        (fun n : ℕ =>
          ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
            -((((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) * Real.log x : ℝ) : ℂ) *
              (x : ℂ) ^ (-(3 : ℂ)))) := by
    funext n
    rw [(hasDerivAt_trapezoidTerm n 1).deriv]
    congr 1
    funext x
    have h3 : -(1 : ℂ) - 2 = -(3 : ℂ) := by ring
    rw [h3]
  rwa [← hfun]

/-! ## 4. Quantitative Tail and Vertical Growth Bounds for $\zeta(s)$ -/

/-- Explicit telescoping upper bound on the cutoff-$N$ (`2 ≤ N`) Euler–Maclaurin tail on
`{0 ≤ s.re}` (and even `{-1 < s.re}` when `s.re ≥ 0`). -/
theorem norm_trapezoid_tail_le {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖ ≤
      ((N : ℝ) ^ (-s.re)) / (6 * ((N : ℝ) - 1)) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let tele : ℕ → ℝ := fun m =>
    (((1 : ℝ) / 6) * ((N : ℝ) ^ (-s.re))) *
      ((1 / (((N : ℝ) - 1) + (m : ℝ))) - (1 / (((N : ℝ) - 1) + ((m + 1 : ℕ) : ℝ))))
  have htele_hasSum :
      HasSum tele (((N : ℝ) ^ (-s.re)) / (6 * ((N : ℝ) - 1))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum_eq : ∀ M : ℕ,
          ∑ m ∈ Finset.range M, tele m =
            (((1 : ℝ) / 6) * ((N : ℝ) ^ (-s.re))) *
              ((1 / ((N : ℝ) - 1)) - (1 / (((N : ℝ) - 1) + (M : ℝ)))) := by
        intro M
        induction M with
        | zero => simp [tele]
        | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp [tele]
          ring
      have hinv0 : Tendsto (fun M : ℕ => 1 / (((N : ℝ) - 1) + (M : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun M : ℕ => ((N : ℝ) - 1) + (M : ℝ)) atTop atTop :=
          tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
        exact (tendsto_inv_atTop_zero.comp h1).congr (fun M => by simp [one_div])
      have hlim := ((tendsto_const_nhds.sub hinv0).const_mul
        (((1 : ℝ) / 6) * ((N : ℝ) ^ (-s.re)))).congr (fun M => (hsum_eq M).symm)
      refine hlim.congr' (Eventually.of_forall (fun _ => rfl)) |> fun h => ?_
      convert h using 2
      field_simp [hN1_pos.ne']
      ring
    · intro m
      dsimp [tele]
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      refine one_div_le_one_div_of_le (by linarith) ?_
      push_cast; linarith
  have hterm_le : ∀ m : ℕ, ‖trapezoidTerm (m + (N - 1)) s‖ ≤ tele m := by
    intro m
    have h1 := norm_trapezoidTerm_le (m + (N - 1)) (by linarith : -2 ≤ s.re)
    have hidx : (((m + (N - 1) : ℕ) : ℝ) + 1 : ℝ) = (N : ℝ) + (m : ℝ) := by
      have hsub : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
      push_cast; linarith
    rw [hidx] at h1
    refine h1.trans ?_
    dsimp [tele]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hNm_pos : 0 < (N : ℝ) + (m : ℝ) := by linarith
    have hsplit_exp :
        ((N : ℝ) + (m : ℝ)) ^ (-s.re - 2) =
          (((N : ℝ) + (m : ℝ)) ^ (-s.re)) * ((((N : ℝ) + (m : ℝ)) ^ (2 : ℕ))⁻¹) := by
      rw [sub_eq_add_neg, Real.rpow_add hNm_pos, Real.rpow_neg hNm_pos.le]
      congr 1
      norm_num
    rw [hsplit_exp]
    have hrpow_le : ((N : ℝ) + (m : ℝ)) ^ (-s.re) ≤ (N : ℝ) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos hN_pos (by linarith) (by linarith)
    have hfrac_eq :
        (1 / (((N : ℝ) - 1) + (m : ℝ))) - (1 / (((N : ℝ) - 1) + ((m + 1 : ℕ) : ℝ))) =
          ((((N : ℝ) - 1 + (m : ℝ)) * ((N : ℝ) + (m : ℝ)))⁻¹) := by
      have hd1 : ((N : ℝ) - 1) + (m : ℝ) ≠ 0 := by linarith
      have hd2 : (N : ℝ) + (m : ℝ) ≠ 0 := by linarith
      have hcast1 : ((N : ℝ) - 1) + ((m + 1 : ℕ) : ℝ) = (N : ℝ) + (m : ℝ) := by
        push_cast; ring
      rw [hcast1]
      field_simp [hd1, hd2]
      ring
    rw [hfrac_eq]
    have hsq_le :
        ((((N : ℝ) + (m : ℝ)) ^ (2 : ℕ))⁻¹) ≤
          ((((N : ℝ) - 1 + (m : ℝ)) * ((N : ℝ) + (m : ℝ)))⁻¹) := by
      refine inv_anti₀ (mul_pos (by linarith) hNm_pos) ?_
      nlinarith
    have hprod_le :
        (((N : ℝ) + (m : ℝ)) ^ (-s.re)) * ((((N : ℝ) + (m : ℝ)) ^ (2 : ℕ))⁻¹) ≤
          ((N : ℝ) ^ (-s.re)) * ((((N : ℝ) - 1 + (m : ℝ)) * ((N : ℝ) + (m : ℝ)))⁻¹) :=
      mul_le_mul hrpow_le hsq_le (by positivity) (by positivity)
    linarith
  have hsumm_norm : Summable (fun m : ℕ => ‖trapezoidTerm (m + (N - 1)) s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htele_hasSum.summable
  calc
    ‖∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖
        ≤ ∑' m : ℕ, ‖trapezoidTerm (m + (N - 1)) s‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' m : ℕ, tele m := Summable.tsum_le_tsum hterm_le hsumm_norm htele_hasSum.summable
    _ = ((N : ℝ) ^ (-s.re)) / (6 * ((N : ℝ) - 1)) := htele_hasSum.tsum_eq

/-- Uniform vertical logarithmic growth of `riemannZeta` on `{1 ≤ s.re}`:
for all `ε ∈ [0, 1]` and `|y| ≥ 1/2`, `‖ζ(1 + ε + i y)‖ ≤ 6 * (1 + log(1 + |y|))`. -/
theorem norm_riemannZeta_one_add_le_log {ε y : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hy : (1 : ℝ) / 2 ≤ |y|) :
    ‖riemannZeta (1 + (ε : ℂ) + Complex.I * (y : ℂ))‖ ≤
      6 * (1 + Real.log (1 + |y|)) := by
  let s : ℂ := 1 + (ε : ℂ) + Complex.I * (y : ℂ)
  have hs_re : s.re = 1 + ε := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hy_ne : y ≠ 0 := by intro h; rw [h, abs_zero] at hy; linarith
  have hs_ne : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [s] at him
    exact hy_ne him
  let N : ℕ := Nat.floor |y| + 2
  have hN2 : 2 ≤ N := by dsimp [N]; omega
  have hN1 : 1 ≤ N := by omega
  have hN_gt : |y| < (N : ℝ) - 1 := by
    dsimp [N]
    push_cast
    have hlt := Nat.lt_floor_add_one |y|
    linarith
  have hN_le : (N : ℝ) ≤ |y| + 2 := by
    dsimp [N]
    push_cast
    have hle := Nat.floor_le (abs_nonneg y)
    linarith
  have hcut := riemannZeta_eq_trapezoid_cutoff N hN1 (by rw [hs_re]; linarith) hs_ne
  change ‖riemannZeta s‖ ≤ _
  rw [hcut]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have h1 : ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖ ≤
      1 + Real.log (1 + |y|) := by
    calc
      ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖
          ≤ ∑ n ∈ Finset.range (N - 1), ‖(((n + 1 : ℝ) : ℂ) ^ (-s))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (N - 1), (1 / ((n : ℝ) + 1)) := by
        refine Finset.sum_le_sum (fun n _ => ?_)
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hexp : (-s).re ≤ -1 := by simp [hs_re]; linarith
        calc
          ((n : ℝ) + 1) ^ (-s).re ≤ ((n : ℝ) + 1) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
          _ = 1 / ((n : ℝ) + 1) := by rw [Real.rpow_neg_one, one_div]
      _ = (harmonic (N - 1) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        refine (Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_)
        · intro n hn
          simp only [Finset.mem_range] at hn
          simp only [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          refine ⟨m - 1, ?_, by omega⟩
          simp only [Finset.mem_range]; omega
        · intro n _; push_cast; ring
      _ ≤ 1 + Real.log ((N - 1 : ℕ) : ℝ) := harmonic_le_one_add_log (N - 1)
      _ ≤ 1 + Real.log (1 + |y|) := by
        have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
          have : 1 ≤ N - 1 := by omega
          exact_mod_cast this
        have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ 1 + |y| := by
          have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (R := ℝ) hN1
          rw [hc]; linarith
        linarith [Real.log_le_log hNm1_pos hNm1_le]
  have h2 : ‖(((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1)‖ ≤ 2 := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hexp : (1 - s).re = -ε := by simp [hs_re]
    rw [hexp]
    have hrpow : (N : ℝ) ^ (-ε) ≤ 1 := by
      calc
        (N : ℝ) ^ (-ε) ≤ (N : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hden : (1 : ℝ) / 2 ≤ ‖s - 1‖ := by
      have him : (s - 1).im = y := by simp [s]
      have habs : |y| ≤ ‖s - 1‖ := by rw [← him]; exact Complex.abs_im_le_norm (s - 1)
      linarith
    calc
      (N : ℝ) ^ (-ε) / ‖s - 1‖ ≤ 1 / ((1 : ℝ) / 2) :=
        div_le_div₀ zero_le_one hrpow (by positivity) hden
      _ = 2 := by norm_num
  have h3 : ‖((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s))‖ ≤ (1 : ℝ) / 2 := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hn12 : ‖(1 : ℂ) / 2‖ = (1 : ℝ) / 2 := by norm_num
    rw [hn12]
    have hrpow : (N : ℝ) ^ (-s).re ≤ 1 := by
      calc
        (N : ℝ) ^ (-s).re ≤ (N : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by simp [hs_re]; linarith)
        _ = 1 := Real.rpow_zero _
    linarith
  have h4 : ‖(s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖ ≤ (3 : ℝ) / 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    have htail := norm_trapezoid_tail_le hN2 (by rw [hs_re]; linarith)
    have hrpow_inv : (N : ℝ) ^ (-s.re) ≤ (N : ℝ)⁻¹ := by
      calc
        (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by rw [hs_re]; linarith)
        _ = (N : ℝ)⁻¹ := Real.rpow_neg_one (N : ℝ)
    have hNm1_ge1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hs_norm : ‖s‖ ≤ 3 * ((N : ℝ) - 1) := by
      have htri : ‖s‖ ≤ 1 + ε + |y| := by
        dsimp [s]
        calc
          ‖(1 : ℂ) + (ε : ℂ) + Complex.I * (y : ℂ)‖
              ≤ ‖(1 : ℂ) + (ε : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖(1 : ℂ)‖ + ‖(ε : ℂ)‖) + ‖Complex.I * (y : ℂ)‖ := by
            linarith [norm_add_le (1 : ℂ) (ε : ℂ)]
          _ = 1 + ε + |y| := by
            simp [Complex.norm_real, Real.norm_of_nonneg hε0]
      linarith
    have hs1_norm : ‖s + 1‖ ≤ 3 * (N : ℝ) := by
      have htri : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
      linarith
    have htail' : ‖∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖ ≤
        1 / (6 * (N : ℝ) * ((N : ℝ) - 1)) := by
      refine htail.trans ?_
      calc
        ((N : ℝ) ^ (-s.re)) / (6 * ((N : ℝ) - 1))
            ≤ (N : ℝ)⁻¹ / (6 * ((N : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hrpow_inv (by linarith)
        _ = 1 / (6 * (N : ℝ) * ((N : ℝ) - 1)) := by
          field_simp [hN_pos.ne', (by linarith : (N : ℝ) - 1 ≠ 0)]
    have hprod : ‖s‖ * ‖s + 1‖ / 2 ≤ (9 / 2 : ℝ) * (N : ℝ) * ((N : ℝ) - 1) := by
      have hmul := mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by linarith)
      linarith
    calc
      (‖s‖ * ‖s + 1‖ / 2) * ‖∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖
          ≤ ((9 / 2 : ℝ) * (N : ℝ) * ((N : ℝ) - 1)) * (1 / (6 * (N : ℝ) * ((N : ℝ) - 1))) :=
        mul_le_mul hprod htail' (norm_nonneg _) (by positivity)
      _ = (3 : ℝ) / 4 := by
        field_simp [hN_pos.ne', (by linarith : (N : ℝ) - 1 ≠ 0)]
        norm_num
      _ ≤ (3 : ℝ) / 2 := by norm_num
  have hlog0 : 0 ≤ Real.log (1 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  calc
    ‖(∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
        (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        ((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)) +
        (s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖
        ≤ ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖ +
            ‖(((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1)‖ +
            ‖((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s))‖ +
            ‖(s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖ := by
      have ha := norm_add_le
        ((∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
          (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1) + ((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)))
        ((s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s)
      have hb := norm_add_le
        ((∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
          (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
        (((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)))
      have hc := norm_add_le
        (∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s)))
        ((((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
      linarith
    _ ≤ (1 + Real.log (1 + |y|)) + 2 + (1 : ℝ) / 2 + (3 : ℝ) / 2 := by linarith
    _ ≤ 6 * (1 + Real.log (1 + |y|)) := by linarith

/-- Uniform polynomial vertical growth of `riemannZeta` in the strip `0 < σ < 1`:
for all `|y| ≥ 1`, `‖ζ(σ + i y)‖ ≤ (2 / (1 - σ) + 6) * (1 + |y|)^(1 - σ)`. -/
theorem norm_riemannZeta_strip_le_rpow {σ y : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hy : 1 ≤ |y|) :
    ‖riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ))‖ ≤
      (2 / (1 - σ) + 6) * ((1 + |y|) ^ (1 - σ)) := by
  let s : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  have hs_re : s.re = σ := by simp [s]
  have hy_ne : y ≠ 0 := by intro h; rw [h, abs_zero] at hy; linarith
  have hs_ne : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [s] at him
    exact hy_ne him
  let N : ℕ := Nat.floor |y| + 2
  have hN2 : 2 ≤ N := by dsimp [N]; omega
  have hN1 : 1 ≤ N := by omega
  have hN_gt : |y| < (N : ℝ) - 1 := by
    dsimp [N]; push_cast
    linarith [Nat.lt_floor_add_one |y|]
  have hN_le0 : (N : ℝ) ≤ |y| + 2 := by
    dsimp [N]; push_cast
    linarith [Nat.floor_le (abs_nonneg y)]
  have hN_le : (N : ℝ) ≤ 2 * (1 + |y|) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hcut := riemannZeta_eq_trapezoid_cutoff N hN1 (by rw [hs_re]; linarith) hs_ne
  change ‖riemannZeta s‖ ≤ _
  rw [hcut]
  have h1mσ_pos : 0 < 1 - σ := by linarith
  have hrpow_ge1 : 1 ≤ (1 + |y|) ^ (1 - σ) :=
    Real.one_le_rpow (by linarith) h1mσ_pos.le
  have h1 : ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖ ≤
      (2 / (1 - σ)) * ((1 + |y|) ^ (1 - σ)) := by
    have hstep_int : ∀ n : ℕ, 1 ≤ n →
        ((n + 1 : ℝ) ^ (-σ)) ≤
          (((n + 1 : ℝ) ^ (1 - σ)) / (1 - σ)) - (((n : ℝ) ^ (1 - σ)) / (1 - σ)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1),
          HasDerivAt (fun t : ℝ => (t ^ (1 - σ)) / (1 - σ)) (x ^ (-σ)) x := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
        have hd := (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx_pos.ne')).div_const (1 - σ)
        refine hd.congr_deriv ?_
        have hexp : 1 - σ - 1 = -σ := by ring
        rw [hexp, mul_comm, mul_div_cancel_right₀ _ h1mσ_pos.ne']
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume (n : ℝ) ((n : ℝ) + 1) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
        refine (continuousOn_of_forall_continuousAt (fun x hx => ?_)).integrableOn_Icc
        exact Real.continuousAt_rpow_const x (-σ) (Or.inl (lt_of_lt_of_le hn_pos hx.1).ne')
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hconst : ((n + 1 : ℝ) ^ (-σ)) =
          ∫ _x : ℝ in (n : ℝ)..((n : ℝ) + 1), ((n + 1 : ℝ) ^ (-σ)) := by simp
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const hint (fun x hx => ?_)
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn_pos hx.1) hx.2 (by linarith)
    have htele_sum : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, ((n + 1 : ℝ) ^ (-σ)) ≤
          1 + (((M : ℝ) ^ (1 - σ)) / (1 - σ)) := by
      intro M
      induction M with
      | zero =>
        simp only [Finset.sum_range_zero, Nat.cast_zero]
        have h0 : 0 ≤ ((0 : ℝ) ^ (1 - σ)) / (1 - σ) :=
          div_nonneg (Real.rpow_nonneg le_rfl _) h1mσ_pos.le
        linarith
      | succ M ih =>
        rcases Nat.eq_zero_or_pos M with rfl | hM_pos
        · simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Real.one_rpow, Nat.cast_one]
          have h1 : 0 ≤ (1 : ℝ) / (1 - σ) := by positivity
          linarith
        · rw [Finset.sum_range_succ]
          have hst := hstep_int M hM_pos
          have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
    calc
      ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖
          ≤ ∑ n ∈ Finset.range (N - 1), ((n + 1 : ℝ) ^ (-σ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [hs_re]
      _ ≤ 1 + ((((N - 1 : ℕ) : ℝ) ^ (1 - σ)) / (1 - σ)) := htele_sum (N - 1)
      _ ≤ (1 / (1 - σ)) * ((1 + |y|) ^ (1 - σ)) +
            (((1 + |y|) ^ (1 - σ)) / (1 - σ)) := by
        have h1_le : 1 ≤ (1 / (1 - σ)) * ((1 + |y|) ^ (1 - σ)) := by
          have hdiv : 1 ≤ 1 / (1 - σ) := by
            rw [le_div_iff₀ h1mσ_pos]; linarith
          nlinarith
        have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ 1 + |y| := by
          have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (R := ℝ) hN1
          rw [hc]; linarith [hN_le0]
        have hrpow_le : (((N - 1 : ℕ) : ℝ) ^ (1 - σ)) ≤ (1 + |y|) ^ (1 - σ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hNm1_le h1mσ_pos.le
        have hdiv2 := div_le_div_of_nonneg_right hrpow_le h1mσ_pos.le
        linarith
      _ = (2 / (1 - σ)) * ((1 + |y|) ^ (1 - σ)) := by ring
  have hN_rpow_le : (N : ℝ) ^ (1 - σ) ≤ 2 * ((1 + |y|) ^ (1 - σ)) := by
    calc
      (N : ℝ) ^ (1 - σ) ≤ (2 * (1 + |y|)) ^ (1 - σ) :=
        Real.rpow_le_rpow hN_pos.le hN_le h1mσ_pos.le
      _ = (2 ^ (1 - σ)) * ((1 + |y|) ^ (1 - σ)) :=
        Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (2 ^ (1 : ℝ)) * ((1 + |y|) ^ (1 - σ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * ((1 + |y|) ^ (1 - σ)) := by simp
  have h2 : ‖(((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1)‖ ≤ 2 * ((1 + |y|) ^ (1 - σ)) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hexp : (1 - s).re = 1 - σ := by simp [hs_re]
    rw [hexp]
    have hden : 1 ≤ ‖s - 1‖ := by
      have him : (s - 1).im = y := by simp [s]
      have habs : |y| ≤ ‖s - 1‖ := by rw [← him]; exact Complex.abs_im_le_norm (s - 1)
      linarith
    calc
      (N : ℝ) ^ (1 - σ) / ‖s - 1‖ ≤ (2 * ((1 + |y|) ^ (1 - σ))) / 1 :=
        div_le_div₀ (by positivity) hN_rpow_le zero_lt_one hden
      _ = 2 * ((1 + |y|) ^ (1 - σ)) := div_one _
  have h3 : ‖((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s))‖ ≤ (1 + |y|) ^ (1 - σ) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hn12 : ‖(1 : ℂ) / 2‖ = (1 : ℝ) / 2 := by norm_num
    rw [hn12]
    have hrpow : (N : ℝ) ^ (-s).re ≤ 1 := by
      calc
        (N : ℝ) ^ (-s).re ≤ (N : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by simp [hs_re]; linarith)
        _ = 1 := Real.rpow_zero _
    linarith
  have h4 : ‖(s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖ ≤
      3 * ((1 + |y|) ^ (1 - σ)) := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    have htail := norm_trapezoid_tail_le hN2 (by rw [hs_re]; linarith)
    rw [hs_re] at htail
    have hNm1_ge1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hs_norm : ‖s‖ ≤ 2 * ((N : ℝ) - 1) := by
      have htri : ‖s‖ ≤ σ + |y| := by
        dsimp [s]
        calc
          ‖(σ : ℂ) + Complex.I * (y : ℂ)‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ :=
            norm_add_le _ _
          _ = σ + |y| := by simp [Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      linarith
    have hs1_norm : ‖s + 1‖ ≤ 2 * (N : ℝ) := by
      have htri : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
      linarith
    have hprod : ‖s‖ * ‖s + 1‖ / 2 ≤ 2 * (N : ℝ) * ((N : ℝ) - 1) := by
      have hmul := mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by linarith)
      linarith
    calc
      (‖s‖ * ‖s + 1‖ / 2) * ‖∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖
          ≤ (2 * (N : ℝ) * ((N : ℝ) - 1)) * (((N : ℝ) ^ (-σ)) / (6 * ((N : ℝ) - 1))) :=
        mul_le_mul hprod htail (norm_nonneg _) (by positivity)
      _ = ((1 : ℝ) / 3) * ((N : ℝ) * ((N : ℝ) ^ (-σ))) := by
        field_simp [(by linarith : (N : ℝ) - 1 ≠ 0)]
        ring
      _ = ((1 : ℝ) / 3) * ((N : ℝ) ^ (1 - σ)) := by
        congr 1
        rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one]
      _ ≤ ((1 : ℝ) / 3) * (2 * ((1 + |y|) ^ (1 - σ))) :=
        mul_le_mul_of_nonneg_left hN_rpow_le (by positivity)
      _ ≤ 3 * ((1 + |y|) ^ (1 - σ)) := by nlinarith [hrpow_ge1]
  calc
    ‖(∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
        (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        ((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)) +
        (s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖
        ≤ ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖ +
            ‖(((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1)‖ +
            ‖((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s))‖ +
            ‖(s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖ := by
      have ha := norm_add_le
        ((∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
          (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1) + ((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)))
        ((s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s)
      have hb := norm_add_le
        ((∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
          (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
        (((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)))
      have hc := norm_add_le
        (∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s)))
        ((((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
      linarith
    _ ≤ (2 / (1 - σ)) * ((1 + |y|) ^ (1 - σ)) + 2 * ((1 + |y|) ^ (1 - σ)) +
          ((1 + |y|) ^ (1 - σ)) + 3 * ((1 + |y|) ^ (1 - σ)) := by linarith
    _ = (2 / (1 - σ) + 6) * ((1 + |y|) ^ (1 - σ)) := by ring

end

end TruthMines.Core.NumberTheory.Analytic

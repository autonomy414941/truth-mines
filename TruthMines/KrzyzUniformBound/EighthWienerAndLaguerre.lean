import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TruthMines.KrzyzUniformBound.BidiskSosChecker
import TruthMines.KrzyzUniformBound.LogRepresentation

/-!
# Wiener's Eighth-Root Bound, Cayley–Laguerre Truncation, and Quadratic Interpolation (`n = 8`)

Analytic and polynomial foundations for the eighth Taylor coefficient (`n = 8`) in Krzyż's
conjecture:

* Cauchy circle integral linear functional for `[z^8] g(z) = iteratedDeriv 8 g 0 / 8!`, vanishing
  of positive Fourier modes `d ≥ 1`, and `O(|z|^9)` remainder annihilation.
* **F. Wiener's inequality (`n = 8`)**: `‖iteratedDeriv 8 f 0 / 8!‖ ≤ 1 - ‖f 0‖ ^ 2` for every
  holomorphic `f : 𝔻 → ℂ` with `‖f z‖ ≤ 1`, yielding `< 147 / 200 < 2 / e` whenever
  `‖f 0‖ ≥ exp(-33 / 50)`.
* **Cayley–Schwarz reduction & degree-8 Cayley–Laguerre composition identity**:
  `[z^8] exp(-x (1 + ω(z)) / (1 - ω(z))) = e^{-x} ∑_{k=1}^8 p_k(x) C_k(ω)` for every holomorphic
  self-map `ω : 𝔻 → 𝔻` with `ω(0) = 0`.
* **Exact derivative, `L^2`-Laguerre monotonicity, and Rolle quadratic interpolation remainder**
  lemmas for `φ(x) = e^{-x} ∑_{k=1}^8 p_k(x) c_k`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KrzyzUniformBound

/-! ## 1. Cauchy Circle Integrals and `O(|z|^9)` Coefficient Annihilation -/

/-- Normalized `n`-th Taylor coefficient `iteratedDeriv n g 0 / n!` at the origin. -/
noncomputable def taylorCoeffAtZero (n : ℕ) (g : ℂ → ℂ) : ℂ :=
  iteratedDeriv n g 0 / (n.factorial : ℂ)

/-- Cauchy circle integral formula on `|z| = r` (`0 < r < 1`) for `taylorCoeffAtZero n g`. -/
theorem cauchy_circle_coeff_integral
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    (2 * Real.pi : ℂ) * ((r : ℂ) ^ n * taylorCoeffAtZero n g) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  have hdiff_r : DifferentiableOn ℂ g (Metric.closedBall 0 r) := hg.mono hsub
  have hci := hdiff_r.circleIntegral_one_div_sub_center_pow_smul hr0 n
  let F : ℝ → ℂ := fun θ =>
    g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      (((r : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I))
  have hrew :
      (∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • g z) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [circleMap]
    have hdcm :
        deriv (circleMap 0 r) θ =
          (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I := by
      simp [deriv_circleMap, circleMap]
    rw [hcm, hdcm]
    have hcm_ne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
    have hpow :
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1))⁻¹ =
          ((r : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hcm_ne, one_mul, mul_pow, mul_inv,
        ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 2
      ring
    simp only [sub_zero, smul_eq_mul, one_div, F]
    calc
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
          ((((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1))⁻¹ *
            g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          = Complex.I *
              (g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1))⁻¹)) := by ring
      _ = Complex.I *
            (g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (((r : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I))) := by
            rw [hpow]
  rw [hrew] at hci
  simp only [smul_eq_mul] at hci
  have hF_pull :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) =
        ((r : ℂ) ^ n)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp [F]
    ring
  rw [hF_pull] at hci
  have hrn_ne : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr0.ne')
  apply mul_left_cancel₀ Complex.I_ne_zero
  apply mul_left_cancel₀ (inv_ne_zero hrn_ne)
  calc
    ((r : ℂ) ^ n)⁻¹ * (Complex.I * ((2 * Real.pi : ℂ) * ((r : ℂ) ^ n * taylorCoeffAtZero n g)))
        = (2 * Real.pi * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n g 0 := by
          unfold taylorCoeffAtZero
          have hcancel : ((r : ℂ) ^ n)⁻¹ * (r : ℂ) ^ n = 1 := inv_mul_cancel₀ hrn_ne
          calc
            ((r : ℂ) ^ n)⁻¹ *
                (Complex.I * ((2 * Real.pi : ℂ) * ((r : ℂ) ^ n * (iteratedDeriv n g 0 / (n.factorial : ℂ)))))
                = (((r : ℂ) ^ n)⁻¹ * (r : ℂ) ^ n) *
                    ((2 * Real.pi * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n g 0) := by ring
            _ = (2 * Real.pi * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n g 0 := by
                  rw [hcancel, one_mul]
    _ = Complex.I * (((r : ℂ) ^ n)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) := hci.symm
    _ = ((r : ℂ) ^ n)⁻¹ * (Complex.I *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) := by ring

/-- Positive Fourier modes `d ≥ 1` of any holomorphic `g` on `Metric.ball 0 1` integrate to `0`
along `|z| = r` (`0 < r < 1`). -/
theorem cauchy_circle_pos_mode_zero
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {d : ℕ} (hd : 1 ≤ d) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
  let F : ℂ → ℂ := fun z => z ^ (d - 1) * g z
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (differentiableOn_id.pow (d - 1)).mul hg
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  have hci : (∮ z in C(0, r), F z) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le
      Set.countable_empty (hF_diff.mono hsub).continuousOn ?_
    intro z hz
    exact hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr1.le hz.1))
  have hrew :
      (∮ z in C(0, r), F z) =
        (Complex.I * (r : ℂ) ^ d) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [circleMap]
    have hdcm :
        deriv (circleMap 0 r) θ =
          (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I := by
      simp [deriv_circleMap, circleMap]
    rw [hcm, hdcm]
    dsimp [F]
    have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd
    have hpow :
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (d - 1) *
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          (r : ℂ) ^ d * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) := by
      calc
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (d - 1) *
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            = ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ ((d - 1) + 1) := (pow_succ _ _).symm
        _ = ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ d := by rw [hd_eq]
        _ = (r : ℂ) ^ d * Complex.exp ((θ : ℂ) * Complex.I) ^ d := mul_pow _ _ _
        _ = (r : ℂ) ^ d * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) := by
              rw [← Complex.exp_nat_mul]
              congr 2
              ring
    calc
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
          (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (d - 1) *
            g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          = Complex.I *
              ((((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (d - 1) *
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
                g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by ring
      _ = (Complex.I * (r : ℂ) ^ d) *
            (g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I)) := by
            rw [hpow]
            ring
  rw [hrew] at hci
  have hc_ne : Complex.I * (r : ℂ) ^ d ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hr0.ne'))
  exact (mul_eq_zero.mp hci).resolve_left hc_ne

/-- Continuity of the circle integrand `θ ↦ g (r * exp(θ * I)) * exp(c * θ * I)` for `0 < r < 1`. -/
lemma continuous_circle_mode
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (c : ℂ) :
    Continuous (fun θ : ℝ =>
      g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (c * (θ : ℂ) * Complex.I)) := by
  have hmap : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    fun_prop
  have hmem : ∀ θ : ℝ, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
    intro θ
    simp [Metric.mem_ball, dist_zero_right, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0, hr1]
  exact (hg.continuousOn.comp_continuous hmap hmem).mul (by fun_prop)

/-- Specialized Cauchy circle integral for `n = 8` with normalized `-8` exponent. -/
lemma cauchy_circle_eighth_coeff_integral
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 g) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I) := by
  have h := cauchy_circle_coeff_integral g hg hr0 hr1 8
  simpa using h

/-- Any holomorphic function `g` on `Metric.ball 0 1` satisfying `‖g z‖ ≤ C * ‖z‖ ^ 9` near `0`
has vanishing eighth Taylor coefficient `taylorCoeffAtZero 8 g = 0`. -/
theorem eighth_coeff_eq_zero_of_norm_le_pow_nine
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hbound : ∀ z : ℂ, ‖z‖ < δ → ‖g z‖ ≤ C * ‖z‖ ^ 9) :
    taylorCoeffAtZero 8 g = 0 := by
  by_contra hne
  have hpos : 0 < ‖taylorCoeffAtZero 8 g‖ := norm_pos_iff.mpr hne
  let r : ℝ := min (min (δ / 2) (1 / 2)) (‖taylorCoeffAtZero 8 g‖ / (2 * (C + 1)))
  have hr0 : 0 < r := by
    dsimp [r]
    refine lt_min (lt_min (by linarith) (by norm_num)) ?_
    exact div_pos hpos (by linarith)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hr1 : r < 1 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
  have hr_small : r ≤ ‖taylorCoeffAtZero 8 g‖ / (2 * (C + 1)) := min_le_right _ _
  have hci := cauchy_circle_eighth_coeff_integral g hg hr0 hr1
  have hnorm_lhs :
      ‖(2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 g)‖ =
        (2 * Real.pi) * r ^ 8 * ‖taylorCoeffAtZero 8 g‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    ring
  have hnorm_rhs :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        (C * r ^ 9) * |(2 * Real.pi) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    have hz_norm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp_norm : ‖Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have harg : -(8 : ℂ) * (θ : ℂ) * Complex.I = (((-8 * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp_norm, mul_one]
    have hgb := hbound ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (by rw [hz_norm]; exact hr_lt_δ)
    rwa [hz_norm] at hgb
  rw [hci] at hnorm_lhs
  have hpi_abs : |(2 * Real.pi) - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos (by positivity)]
  rw [hpi_abs] at hnorm_rhs
  have hle : (2 * Real.pi) * r ^ 8 * ‖taylorCoeffAtZero 8 g‖ ≤ (2 * Real.pi) * r ^ 8 * (C * r) := by
    linarith [show (C * r ^ 9) * (2 * Real.pi) = (2 * Real.pi) * r ^ 8 * (C * r) by ring]
  have hfac_pos : 0 < (2 * Real.pi) * r ^ 8 := by positivity
  have hcoeff_le : ‖taylorCoeffAtZero 8 g‖ ≤ C * r := le_of_mul_le_mul_left hle hfac_pos
  have hCr_lt : C * r < ‖taylorCoeffAtZero 8 g‖ := by
    have hC1 : C * r < (C + 1) * r := by nlinarith
    have hC2 : (C + 1) * r ≤ ‖taylorCoeffAtZero 8 g‖ / 2 := by
      have hposC1 : 0 < 2 * (C + 1) := by linarith
      have := (le_div_iff₀ hposC1).mp hr_small
      linarith
    linarith
  linarith

/-- Two holomorphic functions differing by `O(‖z‖^9)` near `0` share the same eighth Taylor
coefficient. -/
theorem eighth_coeff_eq_of_sub_norm_le_pow_nine
    (g₁ g₂ : ℂ → ℂ)
    (hg₁ : DifferentiableOn ℂ g₁ (Metric.ball 0 1))
    (hg₂ : DifferentiableOn ℂ g₂ (Metric.ball 0 1))
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hbound : ∀ z : ℂ, ‖z‖ < δ → ‖g₁ z - g₂ z‖ ≤ C * ‖z‖ ^ 9) :
    taylorCoeffAtZero 8 g₁ = taylorCoeffAtZero 8 g₂ := by
  let r : ℝ := 1 / 2
  have hr0 : 0 < r := by norm_num
  have hr1 : r < 1 := by norm_num
  have hzero : taylorCoeffAtZero 8 (fun z => g₁ z - g₂ z) = 0 :=
    eighth_coeff_eq_zero_of_norm_le_pow_nine (fun z => g₁ z - g₂ z) (hg₁.sub hg₂) hC hδ hbound
  have hci1 := cauchy_circle_eighth_coeff_integral g₁ hg₁ hr0 hr1
  have hci2 := cauchy_circle_eighth_coeff_integral g₂ hg₂ hr0 hr1
  have hci12 := cauchy_circle_eighth_coeff_integral (fun z => g₁ z - g₂ z) (hg₁.sub hg₂) hr0 hr1
  rw [hzero, mul_zero, mul_zero] at hci12
  have hint_sub :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (g₁ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          g₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        g₁ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        g₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) := by
    have h1 : IntervalIntegrable
        (fun θ : ℝ => g₁ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_circle_mode g₁ hg₁ hr0 hr1 (-8)).intervalIntegrable 0 (2 * Real.pi)
    have h2 : IntervalIntegrable
        (fun θ : ℝ => g₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_circle_mode g₂ hg₂ hr0 hr1 (-8)).intervalIntegrable 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [hint_sub, ← hci1, ← hci2] at hci12
  have heq_scaled :
      (2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 g₁) =
        (2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 g₂) :=
    sub_eq_zero.mp hci12.symm
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hr_ne : (r : ℂ) ^ 8 ≠ 0 := pow_ne_zero 8 (Complex.ofReal_ne_zero.mpr hr0.ne')
  exact mul_left_cancel₀ hr_ne (mul_left_cancel₀ hpi_ne heq_scaled)

/-- Linearity of `taylorCoeffAtZero 8` over constant-plus-finite-sum combinations. -/
theorem eighth_coeff_const_add_sum {ι : Type*} (s : Finset ι) (c₀ : ℂ)
    (α : ι → ℂ) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ s, DifferentiableOn ℂ (g i) (Metric.ball 0 1)) :
    taylorCoeffAtZero 8 (fun z => c₀ + ∑ i ∈ s, α i * g i z) =
      ∑ i ∈ s, α i * taylorCoeffAtZero 8 (g i) := by
  let r : ℝ := 1 / 2
  have hr0 : 0 < r := by norm_num
  have hr1 : r < 1 := by norm_num
  have hsum_diff : DifferentiableOn ℂ (fun z => c₀ + ∑ i ∈ s, α i * g i z) (Metric.ball 0 1) :=
    (differentiableOn_const c₀).add
      (DifferentiableOn.fun_sum fun i hi => (differentiableOn_const (α i)).mul (hg i hi))
  have hci := cauchy_circle_eighth_coeff_integral (fun z => c₀ + ∑ i ∈ s, α i * g i z) hsum_diff hr0 hr1
  have hconst_zero :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        c₀ * Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
    have hc0 := cauchy_circle_eighth_coeff_integral (fun _ : ℂ => c₀) (differentiableOn_const c₀) hr0 hr1
    have hit0 : taylorCoeffAtZero 8 (fun _ : ℂ => c₀) = 0 := by
      unfold taylorCoeffAtZero
      simp [iteratedDeriv_const]
    rw [hit0, mul_zero, mul_zero] at hc0
    exact hc0.symm
  have hint_expand :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (c₀ + ∑ i ∈ s, α i * g i ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) =
      ∑ i ∈ s, α i * ((2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 (g i))) := by
    have hrew :
        (fun θ : ℝ =>
          (c₀ + ∑ i ∈ s, α i * g i ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) =
        (fun θ : ℝ =>
          c₀ * Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I) +
            ∑ i ∈ s, α i * (g i ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))) := by
      ext θ
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    have hc_int : IntervalIntegrable
        (fun θ : ℝ => c₀ * Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_circle_mode (fun _ => c₀) (differentiableOn_const c₀) hr0 hr1 (-8)).intervalIntegrable _ _
    have hs_int : ∀ i ∈ s, IntervalIntegrable
        (fun θ : ℝ => α i * (g i ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)))
        MeasureTheory.volume 0 (2 * Real.pi) := fun i hi =>
      (continuous_const.mul (continuous_circle_mode (g i) (hg i hi) hr0 hr1 (-8))).intervalIntegrable _ _
    have hs_sum_int : IntervalIntegrable
        (fun θ : ℝ => ∑ i ∈ s, α i * (g i ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_finsetSum s fun i hi =>
        continuous_const.mul (continuous_circle_mode (g i) (hg i hi) hr0 hr1 (-8))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc_int hs_sum_int, hconst_zero, zero_add,
      intervalIntegral.integral_finsetSum hs_int]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [intervalIntegral.integral_const_mul, ← cauchy_circle_eighth_coeff_integral (g i) (hg i hi) hr0 hr1]
  rw [hint_expand] at hci
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hr_ne : (r : ℂ) ^ 8 ≠ 0 := pow_ne_zero 8 (Complex.ofReal_ne_zero.mpr hr0.ne')
  apply mul_left_cancel₀ hr_ne
  apply mul_left_cancel₀ hpi_ne
  rw [hci, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Cauchy bound `‖taylorCoeffAtZero 8 g‖ ≤ M` for any holomorphic `g` bounded by `M` on `𝔻`. -/
theorem norm_eighth_coeff_le_of_norm_le
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ M) :
    ‖taylorCoeffAtZero 8 g‖ ≤ M := by
  by_contra hgt
  push Not at hgt
  let a : ℝ := ‖taylorCoeffAtZero 8 g‖
  have hcont : Continuous (fun r : ℝ => r ^ 8 * a) := by fun_prop
  have hlim : Filter.Tendsto (fun r : ℝ => r ^ 8 * a) (nhds 1) (nhds a) := by
    simpa using hcont.tendsto 1
  have hev : ∀ᶠ r : ℝ in nhds 1, M < r ^ 8 * a :=
    hlim.eventually (lt_mem_nhds hgt)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
  let r : ℝ := 1 - min (ε / 2) (1 / 2)
  have hr0 : 0 < r := by
    have : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    dsimp [r]; linarith
  have hr1 : r < 1 := by
    have : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    dsimp [r]; linarith
  have hr_dist : dist r 1 < ε := by
    rw [Real.dist_eq]
    have h1 : 1 - r = min (ε / 2) (1 / 2) := by dsimp [r]; ring
    have h2 : |r - 1| = 1 - r := by rw [abs_sub_comm, abs_of_pos (by linarith)]
    have h3 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
    linarith
  have hMr_lt : M < r ^ 8 * a := hball hr_dist
  have hci := cauchy_circle_eighth_coeff_integral g hg hr0 hr1
  have hnorm_lhs :
      ‖(2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 g)‖ =
        (2 * Real.pi) * (r ^ 8 * a) := by
    dsimp [a]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hnorm_rhs :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        M * |(2 * Real.pi) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    have hz_mem : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
      simp [Metric.mem_ball, dist_zero_right, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0, hr1]
    have hexp_norm : ‖Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have harg : -(8 : ℂ) * (θ : ℂ) * Complex.I = (((-8 * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp_norm, mul_one]
    exact hM _ hz_mem
  rw [hci] at hnorm_lhs
  have hpi_abs : |(2 * Real.pi) - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos (by positivity)]
  rw [hpi_abs] at hnorm_rhs
  have _ := hM0
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  nlinarith

/-! ## 2. F. Wiener's Inequality (`‖a_8(f)‖ ≤ 1 - ‖f(0)‖^2`) -/

/-- Primitive eighth root of unity `η = exp(2π i / 8) = exp((π / 4) i)`. -/
noncomputable def eighthRootUnity : ℂ :=
  Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

private lemma norm_eighthRootUnity : ‖eighthRootUnity‖ = 1 := by
  unfold eighthRootUnity
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

private lemma eighthRootUnity_pow_eight : eighthRootUnity ^ 8 = 1 := by
  unfold eighthRootUnity
  rw [← Complex.exp_nat_mul]
  have harg : ((8 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      ((1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg]
  exact Complex.exp_nat_mul_two_pi_mul_I 1

private lemma eighthRootUnity_pow_ne_one {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    eighthRootUnity ^ m ≠ 1 := by
  unfold eighthRootUnity
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul :
      ((m : ℂ) / 8) * (2 * (Real.pi : ℂ) * Complex.I) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc
      ((m : ℂ) / 8) * (2 * (Real.pi : ℂ) * Complex.I)
          = (m : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
  have hdiv : (m : ℂ) / 8 = (n : ℂ) := mul_right_cancel₀ h2pi_ne hmul
  have hm_eq : ((m : ℤ) : ℂ) = ((8 * n : ℤ) : ℂ) := by
    push_cast
    calc
      (m : ℂ) = ((m : ℂ) / 8) * 8 := by ring
      _ = (n : ℂ) * 8 := by rw [hdiv]
      _ = 8 * (n : ℂ) := by ring
  have hint : (m : ℤ) = 8 * n := Int.cast_injective hm_eq
  omega

private lemma dslope_eighthRoot_equivariant
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ (eighthRootUnity * z) = eighthRootUnity ^ m * φ z) :
    DifferentiableOn ℂ (dslope φ 0) (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z * dslope φ 0 z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        dslope φ 0 (eighthRootUnity * z) = eighthRootUnity ^ (m - 1) * dslope φ 0 z) := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hφ0 : φ 0 = 0 := by
    have h0 := heq 0 h0_mem
    rw [mul_zero] at h0
    have hsub : (eighthRootUnity ^ m - 1) * φ 0 = 0 := by linear_combination -h0
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eighthRootUnity_pow_ne_one hm1 hm7))
  have hds_diff : DifferentiableOn ℂ (dslope φ 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr hφ
  have hfac : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z * dslope φ 0 z := by
    intro z _
    have h := sub_smul_dslope φ 0 z
    simpa [hφ0, smul_eq_mul] using h.symm
  have hη_ne : eighthRootUnity ≠ 0 := by
    intro h0; have := norm_eighthRootUnity; rw [h0, norm_zero] at this; norm_num at this
  have heq_nz :
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        dslope φ 0 (eighthRootUnity * z) = eighthRootUnity ^ (m - 1) * dslope φ 0 z := by
    intro z hz hzne
    have hηz_mem : eighthRootUnity * z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, norm_mul, norm_eighthRootUnity] using hz
    have h1 := hfac (eighthRootUnity * z) hηz_mem
    rw [heq z hz, hfac z hz] at h1
    have hpow_split : eighthRootUnity ^ m = eighthRootUnity ^ (m - 1) * eighthRootUnity := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    rw [hpow_split] at h1
    have hmul_eq :
        (eighthRootUnity * z) * dslope φ 0 (eighthRootUnity * z) =
          (eighthRootUnity * z) * (eighthRootUnity ^ (m - 1) * dslope φ 0 z) := by
      linear_combination -h1
    exact mul_left_cancel₀ (mul_ne_zero hη_ne hzne) hmul_eq
  refine ⟨hds_diff, hfac, fun z hz => ?_⟩
  by_cases hzne : z = 0
  · subst hzne
    let r : ℕ → ℂ := fun k => (1 : ℂ) / ((k : ℂ) + 2)
    have hr_mem : ∀ k : ℕ, r k ∈ Metric.ball (0 : ℂ) 1 ∧ r k ≠ 0 := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_gt : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hr_eq : r k = (((1 / ((k : ℝ) + 2)) : ℝ) : ℂ) := by dsimp [r]; push_cast; ring
      refine ⟨?_, ?_⟩
      · rw [hr_eq, Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact div_lt_one hk_pos |>.mpr hk_gt
      · rw [hr_eq]
        exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero hk_pos.ne')
    have hr_lim : Filter.Tendsto r Filter.atTop (nhds (0 : ℂ)) := by
      have hreal : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        refine h.congr fun k => ?_
        dsimp only [Function.comp_def]; push_cast; ring
      have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      refine hcomp.congr fun k => ?_
      dsimp only [Function.comp_def, r]; push_cast; ring
    have hcont0 : ContinuousAt (dslope φ 0) 0 :=
      (hds_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)).continuousAt
    have hlhs : Filter.Tendsto (fun k => dslope φ 0 (eighthRootUnity * r k))
        Filter.atTop (nhds (dslope φ 0 (eighthRootUnity * 0))) := by
      have hmul_lim : Filter.Tendsto (fun k => eighthRootUnity * r k) Filter.atTop (nhds (eighthRootUnity * 0)) :=
        tendsto_const_nhds.mul hr_lim
      rw [mul_zero] at hmul_lim ⊢
      exact hcont0.tendsto.comp hmul_lim
    have hrhs : Filter.Tendsto (fun k => eighthRootUnity ^ (m - 1) * dslope φ 0 (r k))
        Filter.atTop (nhds (eighthRootUnity ^ (m - 1) * dslope φ 0 0)) :=
      tendsto_const_nhds.mul (hcont0.tendsto.comp hr_lim)
    have hfun_eq :
        (fun k => dslope φ 0 (eighthRootUnity * r k)) =
          (fun k => eighthRootUnity ^ (m - 1) * dslope φ 0 (r k)) := by
      ext k
      exact heq_nz (r k) (hr_mem k).1 (hr_mem k).2
    rw [hfun_eq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  · exact heq_nz z hz hzne

private lemma exists_pow_eight_factor_of_eighthRoot_invariant
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    (hinv : ∀ z ∈ Metric.ball (0 : ℂ) 1, g (eighthRootUnity * z) = g z) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = z ^ 8 * ψ z := by
  have hη_ne : eighthRootUnity ≠ 0 := by
    intro h0; have := norm_eighthRootUnity; rw [h0, norm_zero] at this; norm_num at this
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  let g1 : ℂ → ℂ := dslope g 0
  have hg1_diff : DifferentiableOn ℂ g1 (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr hg
  have hg1_fac : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = z * g1 z := by
    intro z _
    have h := sub_smul_dslope g 0 z
    simpa [g1, hg0, smul_eq_mul] using h.symm
  have hg1_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, g1 (eighthRootUnity * z) = eighthRootUnity ^ 7 * g1 z := by
    have hnz : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        g1 (eighthRootUnity * z) = eighthRootUnity ^ 7 * g1 z := by
      intro z hz hzne
      have hηz_mem : eighthRootUnity * z ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball, dist_zero_right, norm_mul, norm_eighthRootUnity] using hz
      have h1 := hg1_fac (eighthRootUnity * z) hηz_mem
      rw [hinv z hz, hg1_fac z hz] at h1
      have h8 : eighthRootUnity * eighthRootUnity ^ 7 = 1 := by
        rw [← pow_succ', eighthRootUnity_pow_eight]
      have hmul :
          (eighthRootUnity * z) * g1 (eighthRootUnity * z) =
            (eighthRootUnity * z) * (eighthRootUnity ^ 7 * g1 z) := by
        calc
          (eighthRootUnity * z) * g1 (eighthRootUnity * z) = z * g1 z := h1.symm
          _ = (eighthRootUnity * eighthRootUnity ^ 7) * (z * g1 z) := by rw [h8, one_mul]
          _ = (eighthRootUnity * z) * (eighthRootUnity ^ 7 * g1 z) := by ring
      exact mul_left_cancel₀ (mul_ne_zero hη_ne hzne) hmul
    intro z hz
    by_cases hzne : z = 0
    · subst hzne
      let r : ℕ → ℂ := fun k => (1 : ℂ) / ((k : ℂ) + 2)
      have hr_mem : ∀ k : ℕ, r k ∈ Metric.ball (0 : ℂ) 1 ∧ r k ≠ 0 := by
        intro k
        have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hk_gt : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hr_eq : r k = (((1 / ((k : ℝ) + 2)) : ℝ) : ℂ) := by dsimp [r]; push_cast; ring
        refine ⟨?_, ?_⟩
        · rw [hr_eq, Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact div_lt_one hk_pos |>.mpr hk_gt
        · rw [hr_eq]; exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero hk_pos.ne')
      have hr_lim : Filter.Tendsto r Filter.atTop (nhds (0 : ℂ)) := by
        have hreal : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          refine h.congr fun k => ?_; dsimp only [Function.comp_def]; push_cast; ring
        have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
        refine hcomp.congr fun k => ?_; dsimp only [Function.comp_def, r]; push_cast; ring
      have hcont0 : ContinuousAt g1 0 :=
        (hg1_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)).continuousAt
      have hlhs : Filter.Tendsto (fun k => g1 (eighthRootUnity * r k)) Filter.atTop (nhds (g1 (eighthRootUnity * 0))) := by
        have hmul_lim : Filter.Tendsto (fun k => eighthRootUnity * r k) Filter.atTop (nhds (eighthRootUnity * 0)) :=
          tendsto_const_nhds.mul hr_lim
        rw [mul_zero] at hmul_lim ⊢
        exact hcont0.tendsto.comp hmul_lim
      have hrhs : Filter.Tendsto (fun k => eighthRootUnity ^ 7 * g1 (r k)) Filter.atTop (nhds (eighthRootUnity ^ 7 * g1 0)) :=
        tendsto_const_nhds.mul (hcont0.tendsto.comp hr_lim)
      have hfun_eq : (fun k => g1 (eighthRootUnity * r k)) = (fun k => eighthRootUnity ^ 7 * g1 (r k)) := by
        ext k; exact hnz (r k) (hr_mem k).1 (hr_mem k).2
      rw [hfun_eq] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
    · exact hnz z hz hzne
  have hloop :
      ∀ (m : ℕ), m ≤ 7 →
        ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) →
          (∀ z ∈ Metric.ball (0 : ℂ) 1, φ (eighthRootUnity * z) = eighthRootUnity ^ m * φ z) →
          ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
            ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z ^ m * ψ z := by
    intro m
    induction m with
    | zero =>
        intro _ φ hφ _
        exact ⟨φ, hφ, fun z _ => by simp⟩
    | succ k ih =>
        intro hk7 φ hφ heq
        obtain ⟨hds_diff, hfac, hds_eq⟩ := dslope_eighthRoot_equivariant hφ (by omega) hk7 heq
        simp only [Nat.add_sub_cancel] at hds_eq
        obtain ⟨ψ, hψ_diff, hψ_fac⟩ := ih (by omega) (dslope φ 0) hds_diff hds_eq
        refine ⟨ψ, hψ_diff, fun z hz => ?_⟩
        rw [hfac z hz, hψ_fac z hz]
        ring
  obtain ⟨ψ, hψ_diff, hψ_fac⟩ := hloop 7 (by decide) g1 hg1_diff hg1_eq
  refine ⟨ψ, hψ_diff, fun z hz => ?_⟩
  rw [hg1_fac z hz, hψ_fac z hz]
  ring

/-- **F. Wiener's Inequality (`n = 8`)**: For every holomorphic `f : 𝔻 → ℂ` satisfying
`‖f z‖ ≤ 1` on `Metric.ball 0 1`, `‖iteratedDeriv 8 f 0 / 8!‖ ≤ 1 - ‖f 0‖ ^ 2`. -/
theorem norm_eighth_coeff_le_one_sub_norm_zero_sq
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) :
    ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  change ‖taylorCoeffAtZero 8 f‖ ≤ 1 - ‖f 0‖ ^ 2
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  by_cases hf0_one : ‖f 0‖ = 1
  · have hisMax : IsMaxOn (norm ∘ f) (Metric.ball (0 : ℂ) 1) 0 := by
      intro z hz; change ‖f z‖ ≤ ‖f 0‖; rw [hf0_one]; exact hf_le z hz
    have hconst : Set.EqOn f (Function.const ℂ (f 0)) (Metric.ball (0 : ℂ) 1) :=
      Complex.eq_const_of_exists_max hf_diff h0_mem hisMax
    have hfeq : f =ᶠ[nhds (0 : ℂ)] fun _ => f 0 :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) hconst
    unfold taylorCoeffAtZero
    rw [hfeq.iteratedDeriv_eq 8]
    simp [iteratedDeriv_const, hf0_one]
  · have hf0_lt : ‖f 0‖ < 1 := lt_of_le_of_ne (hf_le 0 h0_mem) hf0_one
    let a₀ : ℂ := f 0
    let h : ℂ → ℂ := fun z =>
      (1 / 8 : ℂ) * ∑ j ∈ Finset.range 8, f (eighthRootUnity ^ j * z)
    have hη_pow_norm : ∀ j : ℕ, ‖eighthRootUnity ^ j‖ = 1 := by
      intro j; rw [norm_pow, norm_eighthRootUnity, one_pow]
    have hηz_mem : ∀ (j : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
        eighthRootUnity ^ j * z ∈ Metric.ball (0 : ℂ) 1 := by
      intro j z hz
      simpa [Metric.mem_ball, dist_zero_right, norm_mul, hη_pow_norm j] using hz
    have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
      refine (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun j _ => ?_)
      exact hf_diff.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz => hηz_mem j hz
    have hh0 : h 0 = a₀ := by
      dsimp [h, a₀]
      simp only [mul_zero, Finset.sum_const, Finset.card_range]
      ring
    have hh_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖h z‖ ≤ 1 := by
      intro z hz
      dsimp [h]
      rw [norm_mul, show ‖(1 / 8 : ℂ)‖ = (1 / 8 : ℝ) by norm_num]
      have hsum_le : ‖∑ j ∈ Finset.range 8, f (eighthRootUnity ^ j * z)‖ ≤ 8 := by
        calc
          ‖∑ j ∈ Finset.range 8, f (eighthRootUnity ^ j * z)‖
              ≤ ∑ j ∈ Finset.range 8, ‖f (eighthRootUnity ^ j * z)‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range 8, (1 : ℝ) := Finset.sum_le_sum fun j _ => hf_le _ (hηz_mem j hz)
          _ = 8 := by norm_num
      linarith
    have hh_inv : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (eighthRootUnity * z) = h z := by
      intro z _
      dsimp [h]
      congr 1
      have hsplit1 :
          (∑ j ∈ Finset.range 8, f (eighthRootUnity ^ j * (eighthRootUnity * z))) =
            (∑ j ∈ Finset.range 7, f (eighthRootUnity ^ (j + 1) * z)) +
              f (eighthRootUnity ^ 8 * z) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, ← pow_succ]
        · rw [← mul_assoc, ← pow_succ]
      have hsplit2 :
          (∑ j ∈ Finset.range 8, f (eighthRootUnity ^ j * z)) =
            (∑ j ∈ Finset.range 7, f (eighthRootUnity ^ (j + 1) * z)) +
              f (eighthRootUnity ^ 0 * z) :=
        Finset.sum_range_succ' (fun j => f (eighthRootUnity ^ j * z)) 7
      rw [hsplit1, hsplit2, eighthRootUnity_pow_eight, pow_zero]
    have hh_coeff : taylorCoeffAtZero 8 h = taylorCoeffAtZero 8 f := by
      let r : ℝ := 1 / 2
      have hr0 : 0 < r := by norm_num
      have hr1 : r < 1 := by norm_num
      have hci_h := cauchy_circle_eighth_coeff_integral h hh_diff hr0 hr1
      have hci_f := cauchy_circle_eighth_coeff_integral f hf_diff hr0 hr1
      have hterm_eq :
          ∀ j : ℕ,
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              f (eighthRootUnity ^ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
                Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) =
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) := by
        intro j
        let F_f : ℝ → ℂ := fun θ =>
          f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)
        have hper : Function.Periodic F_f (2 * Real.pi) := by
          intro θ
          dsimp [F_f]
          have he1 :
              Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                Complex.exp ((θ : ℂ) * Complex.I) := by
            have : ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
                (θ : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          have he8 :
              Complex.exp (-(8 : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I) := by
            have : -(8 : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
                -(8 : ℂ) * (θ : ℂ) * Complex.I + ((-8 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
              push_cast; ring
            rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [he1, he8]
        let δj : ℝ := (j : ℝ) * (Real.pi / 4)
        have hshift := hper.intervalIntegral_add_eq δj 0
        have hcomp :
            (∫ θ in (0 : ℝ)..(2 * Real.pi), F_f (θ + δj)) =
              ∫ θ in δj..(δj + 2 * Real.pi), F_f θ := by
          rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm]
        have hmatch :
            ∀ θ : ℝ,
              f (eighthRootUnity ^ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
                  Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I) =
                F_f (θ + δj) := by
          intro θ
          dsimp [F_f, δj, eighthRootUnity]
          have hexp1 :
              Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ^ j *
                  ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
                (r : ℂ) * Complex.exp (((θ + (j : ℝ) * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_nat_mul]
            calc
              Complex.exp ((j : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
                  ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
                  = (r : ℂ) * (Complex.exp ((j : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
                      Complex.exp ((θ : ℂ) * Complex.I)) := by ring
              _ = (r : ℂ) * Complex.exp (((θ + (j : ℝ) * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
                    rw [← Complex.exp_add]
                    congr 2; push_cast; ring
          have hexp8 :
              Complex.exp (-(8 : ℂ) * ((θ + (j : ℝ) * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) =
                Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I) := by
            let kj : ℤ := -(j : ℤ)
            have : -(8 : ℂ) * ((θ + (j : ℝ) * (Real.pi / 4) : ℝ) : ℂ) * Complex.I =
                -(8 : ℂ) * (θ : ℂ) * Complex.I + (kj : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
              dsimp [kj]; push_cast; ring
            rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I kj, mul_one]
          rw [hexp1, hexp8]
        calc
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
              f (eighthRootUnity ^ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
                Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))
              = ∫ θ in (0 : ℝ)..(2 * Real.pi), F_f (θ + δj) :=
                  intervalIntegral.integral_congr fun θ _ => hmatch θ
          _ = ∫ θ in δj..(δj + 2 * Real.pi), F_f θ := hcomp
          _ = ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), F_f θ := hshift
          _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), F_f θ := by rw [zero_add]
      have hh_int :
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) =
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) := by
        have hrew :
            (fun θ : ℝ =>
              h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) =
            (fun θ : ℝ =>
              (1 / 8 : ℂ) * ∑ j ∈ Finset.range 8,
                (f (eighthRootUnity ^ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
                  Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))) := by
          ext θ; dsimp [h]; rw [mul_assoc, Finset.sum_mul]
        rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        · simp only [hterm_eq, Finset.sum_const, Finset.card_range]
          ring
        · intro j _
          have hj_diff : DifferentiableOn ℂ (fun z => f (eighthRootUnity ^ j * z)) (Metric.ball 0 1) :=
            hf_diff.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz => hηz_mem j hz
          exact (continuous_circle_mode _ hj_diff hr0 hr1 (-8)).intervalIntegrable _ _
      rw [hh_int, ← hci_f] at hci_h
      have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have hr_ne : (r : ℂ) ^ 8 ≠ 0 := pow_ne_zero 8 (Complex.ofReal_ne_zero.mpr hr0.ne')
      exact mul_left_cancel₀ hr_ne (mul_left_cancel₀ hpi_ne hci_h)
    obtain ⟨ψ, hψ_diff, hψ_fac⟩ :=
      exists_pow_eight_factor_of_eighthRoot_invariant
        (g := fun z => h z - a₀)
        (hh_diff.sub (differentiableOn_const a₀))
        (by simp [hh0])
        (fun z hz => by simp [hh_inv z hz])
    let G : ℂ → ℂ := fun z => (h z - a₀) / (1 - starRingEnd ℂ a₀ * h z)
    have hden_gt : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ‖a₀‖ ≤ ‖1 - starRingEnd ℂ a₀ * h z‖ := by
      intro z hz
      have hprod : ‖starRingEnd ℂ a₀ * h z‖ ≤ ‖a₀‖ := by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_right (norm_nonneg a₀) (hh_le z hz)
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a₀ * h z)
      rw [norm_one] at htri
      linarith
    have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - starRingEnd ℂ a₀ * h z ≠ 0 := by
      intro z hz hzero
      have hgt : 0 < 1 - ‖a₀‖ := by linarith
      have := hden_gt z hz
      rw [hzero, norm_zero] at this
      linarith
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
      (hh_diff.sub (differentiableOn_const a₀)).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hh_diff)) hden_ne
    have hG_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := by
      intro z hz
      dsimp [G]
      rw [norm_div]
      have hden_pos : 0 < ‖1 - starRingEnd ℂ a₀ * h z‖ := norm_pos_iff.mpr (hden_ne z hz)
      rw [div_le_one hden_pos]
      have hsq :
          ‖1 - starRingEnd ℂ a₀ * h z‖ ^ 2 - ‖h z - a₀‖ ^ 2 =
            (1 - ‖a₀‖ ^ 2) * (1 - ‖h z‖ ^ 2) := by
        have hnormSq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        repeat rw [hnormSq]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hprod_nn : 0 ≤ (1 - ‖a₀‖ ^ 2) * (1 - ‖h z‖ ^ 2) := by
        refine mul_nonneg ?_ ?_
        · nlinarith [norm_nonneg a₀]
        · nlinarith [norm_nonneg (h z), hh_le z hz]
      have hsq_le : ‖h z - a₀‖ ^ 2 ≤ ‖1 - starRingEnd ℂ a₀ * h z‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (h z - a₀)]
    let s : ℝ := 1 - ‖a₀‖ ^ 2
    have hs_pos : 0 < s := by dsimp [s]; nlinarith [norm_nonneg a₀]
    have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hcb_compact : IsCompact (Metric.closedBall (0 : ℂ) (1 / 2)) := isCompact_closedBall 0 (1 / 2)
    have hψ_cont_cb : ContinuousOn (fun z => ‖ψ z‖) (Metric.closedBall 0 (1 / 2)) :=
      (hψ_diff.mono (Metric.closedBall_subset_ball (by norm_num))).continuousOn.norm
    obtain ⟨z_max, _, hz_max_le⟩ :=
      hcb_compact.exists_isMaxOn (Metric.nonempty_closedBall.mpr (by norm_num)) hψ_cont_cb
    let Mψ : ℝ := max 0 ‖ψ z_max‖
    have hψ_le_M : ∀ z : ℂ, ‖z‖ < 1 / 2 → ‖ψ z‖ ≤ Mψ := by
      intro z hz
      have hmem : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      exact le_trans (hz_max_le hmem) (le_max_right 0 _)
    have hG_coeff :
        taylorCoeffAtZero 8 G = taylorCoeffAtZero 8 (fun z => (h z - a₀) / (s : ℂ)) := by
      refine eighth_coeff_eq_of_sub_norm_le_pow_nine G (fun z => (h z - a₀) / (s : ℂ))
        hG_diff ((hh_diff.sub (differentiableOn_const a₀)).div_const _)
        (C := Mψ ^ 2 / (s * (1 - ‖a₀‖))) (δ := 1 / 2)
        (div_nonneg (sq_nonneg Mψ) (mul_nonneg hs_pos.le (by linarith)))
        (by norm_num) ?_
      intro z hz
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      have ha_conj : a₀ * starRingEnd ℂ a₀ = ((‖a₀‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj a₀
      have hsC_eq : (s : ℂ) = 1 - a₀ * starRingEnd ℂ a₀ := by
        rw [ha_conj]; dsimp [s]; push_cast; ring
      have halg :
          G z - (h z - a₀) / (s : ℂ) =
            starRingEnd ℂ a₀ * (h z - a₀) ^ 2 / ((1 - starRingEnd ℂ a₀ * h z) * (s : ℂ)) := by
        dsimp [G]
        have hden1 := hden_ne z hz_ball
        rw [div_sub_div _ _ hden1 hsC_ne]
        congr 1
        rw [hsC_eq]
        ring
      have hfac_z : h z - a₀ = z ^ 8 * ψ z := hψ_fac z hz_ball
      have hfac_sq : (h z - a₀) ^ 2 = z ^ (8 * 2) * (ψ z) ^ 2 := by rw [hfac_z, mul_pow, ← pow_mul]
      rw [halg, hfac_sq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg hs_pos.le, norm_pow, norm_pow]
      have hz7 : ‖z‖ ^ 16 ≤ ‖z‖ ^ 9 := by
        have hz_le1 : ‖z‖ ≤ 1 := by linarith
        calc
          ‖z‖ ^ 16 = ‖z‖ ^ 9 * ‖z‖ ^ 7 := by ring
          _ ≤ ‖z‖ ^ 9 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz_le1) (pow_nonneg (norm_nonneg z) 9)
          _ = ‖z‖ ^ 9 := mul_one _
      have ha_le1 : ‖a₀‖ ≤ 1 := hf0_lt.le
      have hψ_sq : ‖ψ z‖ ^ 2 ≤ Mψ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hψ_le_M z hz) 2
      have hnum_le : ‖a₀‖ * (‖z‖ ^ (8 * 2) * ‖ψ z‖ ^ 2) ≤ Mψ ^ 2 * ‖z‖ ^ 9 := by
        have h16 : 8 * 2 = 16 := by norm_num
        rw [h16]
        calc
          ‖a₀‖ * (‖z‖ ^ 16 * ‖ψ z‖ ^ 2) ≤ 1 * (‖z‖ ^ 9 * Mψ ^ 2) := by
            refine mul_le_mul ha_le1 (mul_le_mul hz7 hψ_sq (sq_nonneg _) (pow_nonneg (norm_nonneg z) 9))
              (by positivity) zero_le_one
          _ = Mψ ^ 2 * ‖z‖ ^ 9 := by ring
      have hden_ge : s * (1 - ‖a₀‖) ≤ ‖1 - starRingEnd ℂ a₀ * h z‖ * s := by
        linarith [mul_le_mul_of_nonneg_left (hden_gt z hz_ball) hs_pos.le]
      calc
        ‖a₀‖ * (‖z‖ ^ (8 * 2) * ‖ψ z‖ ^ 2) / (‖1 - starRingEnd ℂ a₀ * h z‖ * s)
            ≤ (Mψ ^ 2 * ‖z‖ ^ 9) / (s * (1 - ‖a₀‖)) :=
          div_le_div₀ (mul_nonneg (sq_nonneg Mψ) (pow_nonneg (norm_nonneg z) 9)) hnum_le
            (mul_pos hs_pos (by linarith)) hden_ge
        _ = (Mψ ^ 2 / (s * (1 - ‖a₀‖))) * ‖z‖ ^ 9 := by ring
    have hlin :
        taylorCoeffAtZero 8 (fun z => (h z - a₀) / (s : ℂ)) =
          ((s : ℂ)⁻¹) * taylorCoeffAtZero 8 h := by
      have hfun :
          (fun z => (h z - a₀) / (s : ℂ)) =
            (fun z => (-(a₀ / (s : ℂ))) + ∑ _i ∈ ({0} : Finset ℕ), ((s : ℂ)⁻¹) * h z) := by
        ext z; simp [div_eq_mul_inv]; ring
      rw [hfun, eighth_coeff_const_add_sum ({0} : Finset ℕ) (-(a₀ / (s : ℂ)))
        (fun _ => (s : ℂ)⁻¹) (fun _ => h) (fun _ _ => hh_diff)]
      simp
    rw [hlin, hh_coeff] at hG_coeff
    have hG_bound : ‖taylorCoeffAtZero 8 G‖ ≤ 1 :=
      norm_eighth_coeff_le_of_norm_le G hG_diff zero_le_one hG_le
    rw [hG_coeff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at hG_bound
    have := (inv_mul_le_iff₀ hs_pos).mp hG_bound
    simpa [s, a₀] using this

/-- Explicit rational comparison `147 / 200 < 2 / exp 1` (`0.735 < 2 / e ≈ 0.73575888`). -/
theorem rat_147_div_200_lt_two_div_exp_one : (147 : ℝ) / 200 < 2 / Real.exp 1 := by
  have h1 : (511 / 512 : ℝ) ≤ Real.exp (-(1 / 512 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 512 : ℝ))
    linarith
  have hpow1 : (511 / 512 : ℝ) ^ 256 ≤ (Real.exp (-(1 / 512 : ℝ))) ^ 256 :=
    pow_le_pow_left₀ (by norm_num) h1 256
  have hpow2 : ((511 / 512 : ℝ) ^ 256) ^ 2 ≤ ((Real.exp (-(1 / 512 : ℝ))) ^ 256) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hpow1 2
  have hexp : ((Real.exp (-(1 / 512 : ℝ))) ^ 256) ^ 2 = (Real.exp 1)⁻¹ := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    have : ((256 * 2 : ℕ) : ℝ) * -(1 / 512 : ℝ) = -1 := by norm_num
    rw [this, Real.exp_neg]
  have hnum : (147 / 400 : ℝ) < ((511 / 512 : ℝ) ^ 256) ^ 2 := by norm_num
  have hlt : (147 / 400 : ℝ) < (Real.exp 1)⁻¹ := lt_of_lt_of_le hnum (hpow2.trans_eq hexp)
  have hmul : (147 / 200 : ℝ) < 2 * (Real.exp 1)⁻¹ := by linarith
  simpa [div_eq_mul_inv] using hmul

/-- Corollary of F. Wiener's inequality: whenever `exp(-33 / 50) ≤ ‖f 0‖`,
`‖iteratedDeriv 8 f 0 / 8!‖ < 147 / 200`. -/
theorem wiener_eighth_lt_147_div_200
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (hf0_ge : Real.exp (-(33 / 50 : ℝ)) ≤ ‖f 0‖) :
    ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ < (147 : ℝ) / 200 := by
  have hw := norm_eighth_coeff_le_one_sub_norm_zero_sq f hf_diff hf_le
  have hsq : (Real.exp (-(33 / 50 : ℝ))) ^ 2 ≤ ‖f 0‖ ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hf0_ge 2
  have hexp_sq : (Real.exp (-(33 / 50 : ℝ))) ^ 2 = Real.exp (-(33 / 25 : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hbase : (6367 / 6400 : ℝ) ≤ Real.exp (-(33 / 6400 : ℝ)) := by
    have := Real.add_one_le_exp (-(33 / 6400 : ℝ)); linarith
  have hpow : (6367 / 6400 : ℝ) ^ 256 ≤ (Real.exp (-(33 / 6400 : ℝ))) ^ 256 :=
    pow_le_pow_left₀ (by norm_num) hbase 256
  have hexp256 : (Real.exp (-(33 / 6400 : ℝ))) ^ 256 = Real.exp (-(33 / 25 : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have h53 : (53 / 200 : ℝ) < (6367 / 6400 : ℝ) ^ 256 := by norm_num
  linarith

/-! ## 3. Cayley–Schwarz Map and Degree-8 Cayley–Laguerre Composition Formula -/

/-- Properties of the Cayley–Schwarz self-map `ω(z) = (p(z) - t) / (p(z) + t)` associated to a
positive-real-part holomorphic function `p` on `𝔻` with `(p 0).im = 0` and `t = (p 0).re > 0`. -/
theorem cayley_schwarz_reduction
    (p : ℂ → ℂ) (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0_im : (p 0).im = 0) (hp_re : ∀ z ∈ Metric.ball 0 1, 0 < (p z).re) :
    let t : ℝ := (p 0).re
    let ω : ℂ → ℂ := fun z => (p z - (t : ℂ)) / (p z + (t : ℂ))
    0 < t ∧
      DifferentiableOn ℂ ω (Metric.ball 0 1) ∧
      ω 0 = 0 ∧
      (∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1) ∧
      (∀ z ∈ Metric.ball 0 1, -p z = -(t : ℂ) * ((1 + ω z) / (1 - ω z))) := by
  intro t ω
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have ht_pos : 0 < t := hp_re 0 h0_mem
  have hden_ne : ∀ z ∈ Metric.ball 0 1, p z + (t : ℂ) ≠ 0 := by
    intro z hz hzero
    have hre : (p z + (t : ℂ)).re = (p z).re + t := by simp
    rw [hzero, Complex.zero_re] at hre
    linarith [hp_re z hz]
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (hp_diff.sub (differentiableOn_const _)).div (hp_diff.add (differentiableOn_const _)) hden_ne
  have hp0_eq : p 0 = (t : ℂ) := by
    apply Complex.ext
    · simp [t]
    · simp [hp0_im]
  have hω0 : ω 0 = 0 := by simp [ω, hp0_eq]
  have hω_lt : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1 := by
    intro z hz
    dsimp [ω]
    rw [norm_div]
    have hden_pos : 0 < ‖p z + (t : ℂ)‖ := norm_pos_iff.mpr (hden_ne z hz)
    rw [div_lt_one hden_pos]
    have hsq : ‖p z + (t : ℂ)‖ ^ 2 - ‖p z - (t : ℂ)‖ ^ 2 = 4 * t * (p z).re := by
      have hnormSq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnormSq, hnormSq]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hpos_diff : 0 < ‖p z + (t : ℂ)‖ ^ 2 - ‖p z - (t : ℂ)‖ ^ 2 := by
      rw [hsq]; positivity [hp_re z hz]
    nlinarith [norm_nonneg (p z - (t : ℂ))]
  have hrep : ∀ z ∈ Metric.ball 0 1, -p z = -(t : ℂ) * ((1 + ω z) / (1 - ω z)) := by
    intro z hz
    have hden := hden_ne z hz
    have htC_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have h1_sub : 1 - ω z = (2 * (t : ℂ)) / (p z + (t : ℂ)) := by
      dsimp [ω]
      rw [one_sub_div hden]
      congr 1; ring
    have h1_add : 1 + ω z = (2 * p z) / (p z + (t : ℂ)) := by
      dsimp [ω]
      rw [one_add_div hden]
      congr 1; ring
    rw [h1_add, h1_sub, div_div_div_cancel_right₀ hden]
    have h2t_ne : (2 : ℂ) * (t : ℂ) ≠ 0 := mul_ne_zero (by norm_num) htC_ne
    field_simp [h2t_ne]
  exact ⟨ht_pos, hω_diff, hω0, hω_lt, hrep⟩

/-- Real Cayley–Laguerre polynomials `p_k(x)` (`0 ≤ k ≤ 8`) where
`exp(-x (1 + w) / (1 - w)) = e^{-x} ∑_{k=0}^∞ p_k(x) w^k`. -/
noncomputable def laguerreP (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => -2 * x
  | 2 => 2 * x ^ 2 - 2 * x
  | 3 => -(4 / 3 : ℝ) * x ^ 3 + 4 * x ^ 2 - 2 * x
  | 4 => (2 / 3 : ℝ) * x ^ 4 - 4 * x ^ 3 + 6 * x ^ 2 - 2 * x
  | 5 => -(4 / 15 : ℝ) * x ^ 5 + (8 / 3 : ℝ) * x ^ 4 - 8 * x ^ 3 + 8 * x ^ 2 - 2 * x
  | 6 => (4 / 45 : ℝ) * x ^ 6 - (4 / 3 : ℝ) * x ^ 5 + (20 / 3 : ℝ) * x ^ 4 -
      (40 / 3 : ℝ) * x ^ 3 + 10 * x ^ 2 - 2 * x
  | 7 => -(8 / 315 : ℝ) * x ^ 7 + (8 / 15 : ℝ) * x ^ 6 - 4 * x ^ 5 + (40 / 3 : ℝ) * x ^ 4 -
      20 * x ^ 3 + 12 * x ^ 2 - 2 * x
  | 8 => (2 / 315 : ℝ) * x ^ 8 - (8 / 45 : ℝ) * x ^ 7 + (28 / 15 : ℝ) * x ^ 6 -
      (28 / 3 : ℝ) * x ^ 5 + (70 / 3 : ℝ) * x ^ 4 - 28 * x ^ 3 + 14 * x ^ 2 - 2 * x
  | _ => 0

/-- First differential-transfer polynomials `d_{k, 1}(x) = p_k'(x) - p_k(x)` (`0 ≤ k ≤ 8`). -/
noncomputable def laguerreD1 (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => -1
  | 1 => 2 * x - 2
  | 2 => -2 * x ^ 2 + 6 * x - 2
  | 3 => (4 / 3 : ℝ) * x ^ 3 - 8 * x ^ 2 + 10 * x - 2
  | 4 => -(2 / 3 : ℝ) * x ^ 4 + (20 / 3 : ℝ) * x ^ 3 - 18 * x ^ 2 + 14 * x - 2
  | 5 => (4 / 15 : ℝ) * x ^ 5 - 4 * x ^ 4 + (56 / 3 : ℝ) * x ^ 3 - 32 * x ^ 2 + 18 * x - 2
  | 6 => -(4 / 45 : ℝ) * x ^ 6 + (28 / 15 : ℝ) * x ^ 5 - (40 / 3 : ℝ) * x ^ 4 +
      40 * x ^ 3 - 50 * x ^ 2 + 22 * x - 2
  | 7 => (8 / 315 : ℝ) * x ^ 7 - (32 / 45 : ℝ) * x ^ 6 + (36 / 5 : ℝ) * x ^ 5 -
      (100 / 3 : ℝ) * x ^ 4 + (220 / 3 : ℝ) * x ^ 3 - 72 * x ^ 2 + 26 * x - 2
  | 8 => -(2 / 315 : ℝ) * x ^ 8 + (8 / 35 : ℝ) * x ^ 7 - (28 / 9 : ℝ) * x ^ 6 +
      (308 / 15 : ℝ) * x ^ 5 - 70 * x ^ 4 + (364 / 3 : ℝ) * x ^ 3 - 98 * x ^ 2 + 30 * x - 2
  | _ => 0

/-- Second differential-transfer polynomials `d_{k, 2}(x) = d_{k, 1}'(x) - d_{k, 1}(x)` (`0 ≤ k ≤ 8`). -/
noncomputable def laguerreD2 (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => -2 * x + 4
  | 2 => 2 * x ^ 2 - 10 * x + 8
  | 3 => -(4 / 3 : ℝ) * x ^ 3 + 12 * x ^ 2 - 26 * x + 12
  | 4 => (2 / 3 : ℝ) * x ^ 4 - (28 / 3 : ℝ) * x ^ 3 + 38 * x ^ 2 - 50 * x + 16
  | 5 => -(4 / 15 : ℝ) * x ^ 5 + (16 / 3 : ℝ) * x ^ 4 - (104 / 3 : ℝ) * x ^ 3 +
      88 * x ^ 2 - 82 * x + 20
  | 6 => (4 / 45 : ℝ) * x ^ 6 - (12 / 5 : ℝ) * x ^ 5 + (68 / 3 : ℝ) * x ^ 4 -
      (280 / 3 : ℝ) * x ^ 3 + 170 * x ^ 2 - 122 * x + 24
  | 7 => -(8 / 315 : ℝ) * x ^ 7 + (8 / 9 : ℝ) * x ^ 6 - (172 / 15 : ℝ) * x ^ 5 +
      (208 / 3 : ℝ) * x ^ 4 - (620 / 3 : ℝ) * x ^ 3 + 292 * x ^ 2 - 170 * x + 28
  | 8 => (2 / 315 : ℝ) * x ^ 8 - (88 / 315 : ℝ) * x ^ 7 + (212 / 45 : ℝ) * x ^ 6 -
      (196 / 5 : ℝ) * x ^ 5 + (518 / 3 : ℝ) * x ^ 4 - (1204 / 3 : ℝ) * x ^ 3 +
      462 * x ^ 2 - 226 * x + 32
  | _ => 0

/-- Third differential-transfer polynomials `d_{k, 3}(x) = d_{k, 2}'(x) - d_{k, 2}(x)` (`0 ≤ k ≤ 8`). -/
private noncomputable def laguerreD3 (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => -1
  | 1 => 2 * x - 6
  | 2 => -2 * x ^ 2 + 14 * x - 18
  | 3 => (4 / 3 : ℝ) * x ^ 3 - 16 * x ^ 2 + 50 * x - 38
  | 4 => -(2 / 3 : ℝ) * x ^ 4 + 12 * x ^ 3 - 66 * x ^ 2 + 126 * x - 66
  | 5 => (4 / 15 : ℝ) * x ^ 5 - (20 / 3 : ℝ) * x ^ 4 + 56 * x ^ 3 - 192 * x ^ 2 + 258 * x - 102
  | 6 => -(4 / 45 : ℝ) * x ^ 6 + (44 / 15 : ℝ) * x ^ 5 - (104 / 3 : ℝ) * x ^ 4 +
      184 * x ^ 3 - 450 * x ^ 2 + 462 * x - 146
  | 7 => (8 / 315 : ℝ) * x ^ 7 - (16 / 15 : ℝ) * x ^ 6 + (84 / 5 : ℝ) * x ^ 5 -
      (380 / 3 : ℝ) * x ^ 4 + 484 * x ^ 3 - 912 * x ^ 2 + 754 * x - 198
  | 8 => -(2 / 315 : ℝ) * x ^ 8 + (104 / 315 : ℝ) * x ^ 7 - (20 / 3 : ℝ) * x ^ 6 +
      (1012 / 15 : ℝ) * x ^ 5 - (1106 / 3 : ℝ) * x ^ 4 + 1092 * x ^ 3 - 1666 * x ^ 2 +
      1150 * x - 258
  | _ => 0

/-- Exact agreement between `laguerreIntP k u` (`BidiskSosChecker`) and `laguerreScaleW * p_k(u / 400)`. -/
theorem laguerreIntP_eq_real (k : ℕ) (hk : k ≤ 8) (u : ℤ) :
    ((laguerreIntP k u : ℤ) : ℝ) = (laguerreScaleW : ℝ) * laguerreP k ((u : ℝ) / 400) := by
  interval_cases k <;>
    simp only [laguerreIntP, laguerreP, laguerreScaleW, Int.cast_mul, Int.cast_add, Int.cast_sub,
      Int.cast_neg, Int.cast_ofNat] <;>
    ring

/-- Exact agreement between `laguerreIntD2 k u` (`BidiskSosChecker`) and `laguerreScaleW * d_{k,2}(u / 400)`. -/
theorem laguerreIntD2_eq_real (k : ℕ) (hk : k ≤ 8) (u : ℤ) :
    ((laguerreIntD2 k u : ℤ) : ℝ) = (laguerreScaleW : ℝ) * laguerreD2 k ((u : ℝ) / 400) := by
  interval_cases k <;>
    simp only [laguerreIntD2, laguerreD2, laguerreScaleW, Int.cast_mul, Int.cast_add, Int.cast_sub,
      Int.cast_neg, Int.cast_ofNat] <;>
    ring

private noncomputable def laguerrePC (k : ℕ) (x : ℂ) : ℂ :=
  match k with
  | 0 => 1
  | 1 => -2 * x
  | 2 => 2 * x ^ 2 - 2 * x
  | 3 => -(4 / 3 : ℂ) * x ^ 3 + 4 * x ^ 2 - 2 * x
  | 4 => (2 / 3 : ℂ) * x ^ 4 - 4 * x ^ 3 + 6 * x ^ 2 - 2 * x
  | 5 => -(4 / 15 : ℂ) * x ^ 5 + (8 / 3 : ℂ) * x ^ 4 - 8 * x ^ 3 + 8 * x ^ 2 - 2 * x
  | 6 => (4 / 45 : ℂ) * x ^ 6 - (4 / 3 : ℂ) * x ^ 5 + (20 / 3 : ℂ) * x ^ 4 -
      (40 / 3 : ℂ) * x ^ 3 + 10 * x ^ 2 - 2 * x
  | 7 => -(8 / 315 : ℂ) * x ^ 7 + (8 / 15 : ℂ) * x ^ 6 - 4 * x ^ 5 + (40 / 3 : ℂ) * x ^ 4 -
      20 * x ^ 3 + 12 * x ^ 2 - 2 * x
  | 8 => (2 / 315 : ℂ) * x ^ 8 - (8 / 45 : ℂ) * x ^ 7 + (28 / 15 : ℂ) * x ^ 6 -
      (28 / 3 : ℂ) * x ^ 5 + (70 / 3 : ℂ) * x ^ 4 - 28 * x ^ 3 + 14 * x ^ 2 - 2 * x
  | _ => 0

private lemma laguerrePC_ofReal (k : ℕ) (hk : k ≤ 8) (x : ℝ) :
    laguerrePC k (x : ℂ) = (laguerreP k x : ℂ) := by
  interval_cases k <;> simp [laguerrePC, laguerreP]

private def cayleyTruncPow (j : ℕ) (w : ℂ) : ℂ :=
  match j with
  | 0 => 1
  | 1 => w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 8
  | 2 => w ^ 2 + 2 * w ^ 3 + 3 * w ^ 4 + 4 * w ^ 5 + 5 * w ^ 6 + 6 * w ^ 7 + 7 * w ^ 8
  | 3 => w ^ 3 + 3 * w ^ 4 + 6 * w ^ 5 + 10 * w ^ 6 + 15 * w ^ 7 + 21 * w ^ 8
  | 4 => w ^ 4 + 4 * w ^ 5 + 10 * w ^ 6 + 20 * w ^ 7 + 35 * w ^ 8
  | 5 => w ^ 5 + 5 * w ^ 6 + 15 * w ^ 7 + 35 * w ^ 8
  | 6 => w ^ 6 + 6 * w ^ 7 + 21 * w ^ 8
  | 7 => w ^ 7 + 7 * w ^ 8
  | 8 => w ^ 8
  | _ => 0

private def cayleyStepRem (j : ℕ) (w : ℂ) : ℂ :=
  match j with
  | 0 => 0
  | 1 => 8 + 7 * w + 6 * w ^ 2 + 5 * w ^ 3 + 4 * w ^ 4 + 3 * w ^ 5 + 2 * w ^ 6 + w ^ 7
  | 2 => 28 + 28 * w + 27 * w ^ 2 + 25 * w ^ 3 + 22 * w ^ 4 + 18 * w ^ 5 + 13 * w ^ 6 + 7 * w ^ 7
  | 3 => 56 + 56 * w + 56 * w ^ 2 + 55 * w ^ 3 + 52 * w ^ 4 + 46 * w ^ 5 + 36 * w ^ 6 + 21 * w ^ 7
  | 4 => 70 + 70 * w + 70 * w ^ 2 + 70 * w ^ 3 + 69 * w ^ 4 + 65 * w ^ 5 + 55 * w ^ 6 + 35 * w ^ 7
  | 5 => 56 + 56 * w + 56 * w ^ 2 + 56 * w ^ 3 + 56 * w ^ 4 + 55 * w ^ 5 + 50 * w ^ 6 + 35 * w ^ 7
  | 6 => 28 + 28 * w + 28 * w ^ 2 + 28 * w ^ 3 + 28 * w ^ 4 + 28 * w ^ 5 + 27 * w ^ 6 + 21 * w ^ 7
  | 7 => 8 + 8 * w + 8 * w ^ 2 + 8 * w ^ 3 + 8 * w ^ 4 + 8 * w ^ 5 + 8 * w ^ 6 + 7 * w ^ 7
  | _ => 0

private lemma cayleyTruncPow_step (j : ℕ) (hj : j ≤ 7) (w : ℂ) :
    cayleyTruncPow j w * cayleyTruncPow 1 w =
      cayleyTruncPow (j + 1) w + w ^ 9 * cayleyStepRem j w := by
  interval_cases j <;> simp only [cayleyTruncPow, cayleyStepRem] <;> ring

private lemma cayley_poly_sum_eq (x w : ℂ) :
    (∑ j ∈ Finset.range 9, ((-2 * x) ^ j / (j.factorial : ℂ)) * cayleyTruncPow j w) =
      ∑ k ∈ Finset.range 9, laguerrePC k x * w ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    cayleyTruncPow, laguerrePC]
  ring

private lemma norm_poly8_le_of_norm_le_one
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6) (ha7 : 0 ≤ a7) (ha8 : 0 ≤ a8)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(a0 : ℂ) + (a1 : ℂ) * w + (a2 : ℂ) * w ^ 2 + (a3 : ℂ) * w ^ 3 + (a4 : ℂ) * w ^ 4 +
      (a5 : ℂ) * w ^ 5 + (a6 : ℂ) * w ^ 6 + (a7 : ℂ) * w ^ 7 + (a8 : ℂ) * w ^ 8‖ ≤
      a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 := by
  let c : ℕ → ℝ := fun k =>
    match k with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
    | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | _ => 0
  have hc_nn : ∀ k ∈ Finset.range 9, 0 ≤ c k := by
    intro k hk; simp only [Finset.mem_range] at hk
    interval_cases k <;> assumption
  have hlhs :
      (a0 : ℂ) + (a1 : ℂ) * w + (a2 : ℂ) * w ^ 2 + (a3 : ℂ) * w ^ 3 + (a4 : ℂ) * w ^ 4 +
          (a5 : ℂ) * w ^ 5 + (a6 : ℂ) * w ^ 6 + (a7 : ℂ) * w ^ 7 + (a8 : ℂ) * w ^ 8 =
        ∑ k ∈ Finset.range 9, (c k : ℂ) * w ^ k := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]; ring
  have hrhs : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 = ∑ k ∈ Finset.range 9, c k := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]; ring
  rw [hlhs, hrhs]
  calc
    ‖∑ k ∈ Finset.range 9, (c k : ℂ) * w ^ k‖
        ≤ ∑ k ∈ Finset.range 9, ‖(c k : ℂ) * w ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range 9, c k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc_nn k hk)]
          exact mul_le_of_le_one_right (hc_nn k hk) (pow_le_one₀ (norm_nonneg w) hw)

private lemma norm_cayleyTruncPow_le (m : ℕ) (hm : m ≤ 7) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖cayleyTruncPow m w‖ ≤ 256 := by
  have hb : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ),
      0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 → 0 ≤ a5 → 0 ≤ a6 → 0 ≤ a7 → 0 ≤ a8 →
      a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 ≤ 256 →
      ‖(a0 : ℂ) + (a1 : ℂ) * w + (a2 : ℂ) * w ^ 2 + (a3 : ℂ) * w ^ 3 + (a4 : ℂ) * w ^ 4 +
        (a5 : ℂ) * w ^ 5 + (a6 : ℂ) * w ^ 6 + (a7 : ℂ) * w ^ 7 + (a8 : ℂ) * w ^ 8‖ ≤ 256 :=
    fun a0 a1 a2 a3 a4 a5 a6 a7 a8 h0 h1 h2 h3 h4 h5 h6 h7 h8 hsum =>
      le_trans (norm_poly8_le_of_norm_le_one a0 a1 a2 a3 a4 a5 a6 a7 a8 h0 h1 h2 h3 h4 h5 h6 h7 h8 hw) hsum
  interval_cases m
  · simp [cayleyTruncPow]
  · simpa [cayleyTruncPow] using hb 0 1 1 1 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyTruncPow] using hb 0 0 1 2 3 4 5 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyTruncPow] using hb 0 0 0 1 3 6 10 15 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyTruncPow] using hb 0 0 0 0 1 4 10 20 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyTruncPow] using hb 0 0 0 0 0 1 5 15 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyTruncPow] using hb 0 0 0 0 0 0 1 6 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyTruncPow] using hb 0 0 0 0 0 0 0 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma norm_cayleyStepRem_le (m : ℕ) (hm : m ≤ 7) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖cayleyStepRem m w‖ ≤ 600 := by
  have hb : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ),
      0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 → 0 ≤ a5 → 0 ≤ a6 → 0 ≤ a7 → 0 ≤ a8 →
      a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 ≤ 600 →
      ‖(a0 : ℂ) + (a1 : ℂ) * w + (a2 : ℂ) * w ^ 2 + (a3 : ℂ) * w ^ 3 + (a4 : ℂ) * w ^ 4 +
        (a5 : ℂ) * w ^ 5 + (a6 : ℂ) * w ^ 6 + (a7 : ℂ) * w ^ 7 + (a8 : ℂ) * w ^ 8‖ ≤ 600 :=
    fun a0 a1 a2 a3 a4 a5 a6 a7 a8 h0 h1 h2 h3 h4 h5 h6 h7 h8 hsum =>
      le_trans (norm_poly8_le_of_norm_le_one a0 a1 a2 a3 a4 a5 a6 a7 a8 h0 h1 h2 h3 h4 h5 h6 h7 h8 hw) hsum
  interval_cases m
  · simp [cayleyStepRem]
  · simpa [cayleyStepRem] using hb 8 7 6 5 4 3 2 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyStepRem] using hb 28 28 27 25 22 18 13 7 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyStepRem] using hb 56 56 56 55 52 46 36 21 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyStepRem] using hb 70 70 70 70 69 65 55 35 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyStepRem] using hb 56 56 56 56 56 55 50 35 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyStepRem] using hb 28 28 28 28 28 28 27 21 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [cayleyStepRem] using hb 8 8 8 8 8 8 8 7 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma norm_cayley_pow_sub_trunc_le (j : ℕ) (hj : j ≤ 8) :
    ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ w' : ℂ, ‖w'‖ ≤ 1 / 2 →
      ‖(w' / (1 - w')) ^ j - cayleyTruncPow j w'‖ ≤ Cj * ‖w'‖ ^ 9 := by
  induction j with
  | zero =>
      exact ⟨0, le_rfl, fun w' _ => by simp [cayleyTruncPow]⟩
  | succ m ih =>
      obtain ⟨Cm, hCm_nn, hCm⟩ := ih (by omega)
      refine ⟨256 * Cm + 2 * 256 + 600, by positivity, fun w' hw' => ?_⟩
      have h1 : ‖w'‖ ≤ 1 := by linarith
      have h1w_ne : 1 - w' ≠ 0 := by
        intro h0; have hw1 : w' = 1 := (sub_eq_zero.mp h0).symm
        rw [hw1, norm_one] at hw'; norm_num at hw'
      have h1w_ge : (1 / 2 : ℝ) ≤ ‖1 - w'‖ := by
        have := norm_sub_norm_le (1 : ℂ) w'; rw [norm_one] at this; linarith
      have hgeom : w' / (1 - w') - cayleyTruncPow 1 w' = w' ^ 9 / (1 - w') := by
        apply mul_right_cancel₀ h1w_ne
        have h1d : (w' / (1 - w') - cayleyTruncPow 1 w') * (1 - w') = w' - cayleyTruncPow 1 w' * (1 - w') := by
          rw [sub_mul, div_mul_cancel₀ _ h1w_ne]
        have h2d : (w' ^ 9 / (1 - w')) * (1 - w') = w' ^ 9 := div_mul_cancel₀ _ h1w_ne
        rw [h1d, h2d]
        simp only [cayleyTruncPow]
        ring
      have hgeom_le : ‖w' / (1 - w') - cayleyTruncPow 1 w'‖ ≤ 2 * ‖w'‖ ^ 9 := by
        rw [hgeom, norm_div, norm_pow]
        have := div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg w') 9)
          (by norm_num : (0 : ℝ) < 1 / 2) h1w_ge
        linarith
      have hstep := cayleyTruncPow_step m (by omega) w'
      have hdecomp :
          (w' / (1 - w')) ^ (m + 1) - cayleyTruncPow (m + 1) w' =
            ((w' / (1 - w')) ^ m - cayleyTruncPow m w') * cayleyTruncPow 1 w' +
              (w' / (1 - w')) ^ m * (w' / (1 - w') - cayleyTruncPow 1 w') +
              w' ^ 9 * cayleyStepRem m w' := by
        rw [pow_succ]
        linear_combination hstep
      have hdiv_le1 : ‖(w' / (1 - w')) ^ m‖ ≤ 256 := by
        rw [norm_pow, norm_div]
        have hle1 : ‖w'‖ / ‖1 - w'‖ ≤ 1 := div_le_one (by linarith) |>.mpr (by linarith)
        exact le_trans (pow_le_one₀ (by positivity) hle1) (by norm_num)
      have hT1 : ‖cayleyTruncPow 1 w'‖ ≤ 256 := norm_cayleyTruncPow_le 1 (by decide) h1
      have hRm : ‖cayleyStepRem m w'‖ ≤ 600 := norm_cayleyStepRem_le m (by omega) h1
      rw [hdecomp]
      have htri :
          ‖((w' / (1 - w')) ^ m - cayleyTruncPow m w') * cayleyTruncPow 1 w' +
              (w' / (1 - w')) ^ m * (w' / (1 - w') - cayleyTruncPow 1 w') +
              w' ^ 9 * cayleyStepRem m w'‖ ≤
            ‖((w' / (1 - w')) ^ m - cayleyTruncPow m w') * cayleyTruncPow 1 w'‖ +
              ‖(w' / (1 - w')) ^ m * (w' / (1 - w') - cayleyTruncPow 1 w')‖ +
              ‖w' ^ 9 * cayleyStepRem m w'‖ := by
        calc
          ‖((w' / (1 - w')) ^ m - cayleyTruncPow m w') * cayleyTruncPow 1 w' +
              (w' / (1 - w')) ^ m * (w' / (1 - w') - cayleyTruncPow 1 w') +
              w' ^ 9 * cayleyStepRem m w'‖
              ≤ ‖((w' / (1 - w')) ^ m - cayleyTruncPow m w') * cayleyTruncPow 1 w' +
                  (w' / (1 - w')) ^ m * (w' / (1 - w') - cayleyTruncPow 1 w')‖ +
                  ‖w' ^ 9 * cayleyStepRem m w'‖ := norm_add_le _ _
          _ ≤ ‖((w' / (1 - w')) ^ m - cayleyTruncPow m w') * cayleyTruncPow 1 w'‖ +
                ‖(w' / (1 - w')) ^ m * (w' / (1 - w') - cayleyTruncPow 1 w')‖ +
                ‖w' ^ 9 * cayleyStepRem m w'‖ := add_le_add (norm_add_le _ _) le_rfl
      refine le_trans htri ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow w' 9]
      have hterm1 :
          ‖(w' / (1 - w')) ^ m - cayleyTruncPow m w'‖ * ‖cayleyTruncPow 1 w'‖ ≤
            (Cm * ‖w'‖ ^ 9) * 256 :=
        mul_le_mul (hCm w' hw') hT1 (norm_nonneg _) (by positivity)
      have hterm2 :
          ‖(w' / (1 - w')) ^ m‖ * ‖w' / (1 - w') - cayleyTruncPow 1 w'‖ ≤
            256 * (2 * ‖w'‖ ^ 9) :=
        mul_le_mul hdiv_le1 hgeom_le (norm_nonneg _) (by norm_num)
      have hterm3 :
          ‖w'‖ ^ 9 * ‖cayleyStepRem m w'‖ ≤ ‖w'‖ ^ 9 * 600 :=
        mul_le_mul_of_nonneg_left hRm (pow_nonneg (norm_nonneg w') 9)
      linarith

/-- **Degree-8 Cayley–Laguerre Composition Identity**: For any holomorphic `ω : 𝔻 → 𝔻` with
`ω 0 = 0` and any `x : ℝ`,
`[z^8] exp(-x (1 + ω z) / (1 - ω z)) = e^{-x} ∑_{k=1}^8 p_k(x) [z^8] (ω z)^k`. -/
theorem cayley_laguerre_eighth_coeff
    (ω : ℂ → ℂ) (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_lt : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1) (x : ℝ) :
    taylorCoeffAtZero 8 (fun z => Complex.exp (-(x : ℂ) * ((1 + ω z) / (1 - ω z)))) =
      (Real.exp (-x) : ℂ) *
        ∑ k ∈ Finset.Icc 1 8, (laguerreP k x : ℂ) * taylorCoeffAtZero 8 (fun z => (ω z) ^ k) := by
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr hω_diff
  have hω_fac : ∀ z : ℂ, ω z = z * ψ z := by
    intro z
    have h := sub_smul_dslope ω 0 z
    simpa [ψ, hω0, smul_eq_mul] using h.symm
  have hcb_compact : IsCompact (Metric.closedBall (0 : ℂ) (1 / 2)) := isCompact_closedBall 0 (1 / 2)
  have hψ_cont_cb : ContinuousOn (fun z => ‖ψ z‖) (Metric.closedBall 0 (1 / 2)) :=
    (hψ_diff.mono (Metric.closedBall_subset_ball (by norm_num))).continuousOn.norm
  obtain ⟨z_max, _, hz_max_le⟩ :=
    hcb_compact.exists_isMaxOn (Metric.nonempty_closedBall.mpr (by norm_num)) hψ_cont_cb
  let M : ℝ := max 1 ‖ψ z_max‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hω_lip : ∀ z : ℂ, ‖z‖ < 1 / 2 → ‖ω z‖ ≤ M * ‖z‖ := by
    intro z hz
    rw [hω_fac z, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
    have hmem : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    exact le_trans (hz_max_le hmem) (le_max_right 1 _)
  let F : ℂ → ℂ := fun z => Complex.exp (-(x : ℂ) * ((1 + ω z) / (1 - ω z)))
  let P : ℂ → ℂ := fun z =>
    (Real.exp (-x) : ℂ) * ∑ k ∈ Finset.range 9, (laguerreP k x : ℂ) * (ω z) ^ k
  have h1_sub_ω_ne : ∀ z ∈ Metric.ball 0 1, 1 - ω z ≠ 0 := by
    intro z hz h0
    have hw1 : ω z = 1 := (sub_eq_zero.mp h0).symm
    have hlt := hω_lt z hz
    rw [hw1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    refine DifferentiableOn.cexp ((differentiableOn_const _).mul ?_)
    exact ((differentiableOn_const 1).add hω_diff).div ((differentiableOn_const 1).sub hω_diff) h1_sub_ω_ne
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) := by
    refine (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun k _ => ?_)
    exact (differentiableOn_const _).mul (hω_diff.pow k)
  let δw : ℝ := min (1 / 2) (1 / (4 * (|x| + 1)))
  have hδw_pos : 0 < δw := lt_min (by norm_num) (div_pos zero_lt_one (by positivity))
  choose Cj hCj_nn hCj_bound using fun (j : Fin 9) =>
    norm_cayley_pow_sub_trunc_le j.1 (by omega)
  let C_poly : ℝ := ∑ j : Fin 9, ((2 * |x|) ^ j.1 / (j.1.factorial : ℝ)) * Cj j
  let C_exp : ℝ := (4 * (|x| + 1)) ^ 9
  let C_tot : ℝ := Real.exp (-x) * (C_exp + C_poly) * M ^ 9
  have hC_tot_nn : 0 ≤ C_tot := by
    dsimp [C_tot, C_exp, C_poly]
    refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) ?_)) (by positivity)
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hCj_nn j)
  let δz : ℝ := min (1 / 2) (δw / (2 * M))
  have hδz_pos : 0 < δz := lt_min (by norm_num) (div_pos hδw_pos (by positivity))
  have hFP_eq : taylorCoeffAtZero 8 F = taylorCoeffAtZero 8 P := by
    refine eighth_coeff_eq_of_sub_norm_le_pow_nine F P hF_diff hP_diff hC_tot_nn hδz_pos ?_
    intro z hz
    have hz_half : ‖z‖ < 1 / 2 := lt_of_lt_of_le hz (min_le_left _ _)
    have hz_δw : ‖z‖ < δw / (2 * M) := lt_of_lt_of_le hz (min_le_right _ _)
    let w : ℂ := ω z
    have hw_M : ‖w‖ ≤ M * ‖z‖ := hω_lip z hz_half
    have hw_lt_δw : ‖w‖ ≤ δw := by
      have h1 : M * ‖z‖ ≤ M * (δw / (2 * M)) := mul_le_mul_of_nonneg_left hz_δw.le hM_pos.le
      have h2 : M * (δw / (2 * M)) = δw / 2 := by field_simp [hM_pos.ne']
      linarith
    have hw_half : ‖w‖ ≤ 1 / 2 := le_trans hw_lt_δw (min_le_left _ _)
    have hw_small : ‖w‖ ≤ 1 / (4 * (|x| + 1)) := le_trans hw_lt_δw (min_le_right _ _)
    have h1w_ne : 1 - w ≠ 0 := by
      intro h0; have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
      rw [hw1, norm_one] at hw_half; norm_num at hw_half
    have h1w_ge : (1 / 2 : ℝ) ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this; linarith
    let u : ℂ := (-2 * (x : ℂ)) * (w / (1 - w))
    have hu_norm : ‖u‖ ≤ (4 * (|x| + 1)) * ‖w‖ := by
      dsimp [u]
      rw [norm_mul, norm_div]
      have hx_norm : ‖(-2 * (x : ℂ))‖ = 2 * |x| := by
        rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs]
      rw [hx_norm]
      have hdiv : ‖w‖ / ‖1 - w‖ ≤ 2 * ‖w‖ := by
        have := div_le_div_of_nonneg_left (norm_nonneg w) (by norm_num : (0 : ℝ) < 1 / 2) h1w_ge
        linarith
      calc
        2 * |x| * (‖w‖ / ‖1 - w‖) ≤ (2 * (|x| + 1)) * (2 * ‖w‖) :=
          mul_le_mul (by linarith) hdiv (by positivity) (by positivity)
        _ = (4 * (|x| + 1)) * ‖w‖ := by ring
    have hu_le1 : ‖u‖ ≤ 1 := by
      have hpos4 : 0 < 4 * (|x| + 1) := by positivity
      have := (le_div_iff₀ hpos4).mp hw_small
      linarith
    have hexp_split :
        F z = (Real.exp (-x) : ℂ) * Complex.exp u := by
      dsimp [F, u]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have : -(x : ℂ) * ((1 + w) / (1 - w)) = ((-x : ℝ) : ℂ) + (-2 * (x : ℂ)) * (w / (1 - w)) := by
        push_cast
        apply mul_right_cancel₀ h1w_ne
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ h1w_ne, mul_assoc, div_mul_cancel₀ _ h1w_ne]
        ring
      exact this
    have hP_eq_C :
        P z = (Real.exp (-x) : ℂ) *
          ∑ j ∈ Finset.range 9, ((-2 * (x : ℂ)) ^ j / (j.factorial : ℂ)) * cayleyTruncPow j w := by
      dsimp [P]
      rw [cayley_poly_sum_eq (x : ℂ) w]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [laguerrePC_ofReal k (by simp only [Finset.mem_range] at hk; omega) x]
    rw [hexp_split, hP_eq_C, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_rem :
        ‖Complex.exp u - ∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℂ)‖ ≤ C_exp * ‖w‖ ^ 9 := by
      have hb := Complex.exp_bound hu_le1 (n := 9) (by decide)
      have hfac_le1 : ((Nat.succ 9 : ℝ) * ((Nat.factorial 9 : ℝ) * (9 : ℝ))⁻¹) ≤ 1 := by
        norm_num [Nat.factorial]
      have hu9 : ‖u‖ ^ 9 ≤ C_exp * ‖w‖ ^ 9 := by
        dsimp [C_exp]; rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg u) hu_norm 9
      calc
        ‖Complex.exp u - ∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℂ)‖
            ≤ ‖u‖ ^ 9 * ((Nat.succ 9 : ℝ) * ((Nat.factorial 9 : ℝ) * (9 : ℝ))⁻¹) := by simpa using hb
        _ ≤ ‖u‖ ^ 9 * 1 := mul_le_mul_of_nonneg_left hfac_le1 (pow_nonneg (norm_nonneg u) 9)
        _ ≤ C_exp * ‖w‖ ^ 9 := by linarith
    have hpoly_rem :
        ‖(∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℂ)) -
            ∑ j ∈ Finset.range 9, ((-2 * (x : ℂ)) ^ j / (j.factorial : ℂ)) * cayleyTruncPow j w‖ ≤
          C_poly * ‖w‖ ^ 9 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_attach (Finset.range 9)]
      have hfin_eq :
          ‖∑ j ∈ (Finset.range 9).attach,
              (u ^ j.1 / (j.1.factorial : ℂ) -
                ((-2 * (x : ℂ)) ^ j.1 / (j.1.factorial : ℂ)) * cayleyTruncPow j.1 w)‖ ≤
            ∑ j : Fin 9, (((2 * |x|) ^ j.1 / (j.1.factorial : ℝ)) * (Cj j * ‖w‖ ^ 9)) := by
        calc
          ‖∑ j ∈ (Finset.range 9).attach,
              (u ^ j.1 / (j.1.factorial : ℂ) -
                ((-2 * (x : ℂ)) ^ j.1 / (j.1.factorial : ℂ)) * cayleyTruncPow j.1 w)‖
              ≤ ∑ j ∈ (Finset.range 9).attach,
                  ‖u ^ j.1 / (j.1.factorial : ℂ) -
                    ((-2 * (x : ℂ)) ^ j.1 / (j.1.factorial : ℂ)) * cayleyTruncPow j.1 w‖ :=
                norm_sum_le _ _
          _ ≤ ∑ j ∈ (Finset.range 9).attach,
                (((2 * |x|) ^ j.1 / (j.1.factorial : ℝ)) *
                  (Cj ⟨j.1, Finset.mem_range.mp j.2⟩ * ‖w‖ ^ 9)) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hfac :
                    u ^ j.1 / (j.1.factorial : ℂ) -
                        ((-2 * (x : ℂ)) ^ j.1 / (j.1.factorial : ℂ)) * cayleyTruncPow j.1 w =
                      ((-2 * (x : ℂ)) ^ j.1 / (j.1.factorial : ℂ)) *
                        ((w / (1 - w)) ^ j.1 - cayleyTruncPow j.1 w) := by
                  dsimp [u]; rw [mul_pow]; ring
                rw [hfac, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
                have hx_norm : ‖(-2 * (x : ℂ))‖ = 2 * |x| := by
                  rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs]
                rw [hx_norm]
                exact mul_le_mul_of_nonneg_left
                  (hCj_bound ⟨j.1, Finset.mem_range.mp j.2⟩ w hw_half) (by positivity)
          _ = ∑ j : Fin 9, (((2 * |x|) ^ j.1 / (j.1.factorial : ℝ)) * (Cj j * ‖w‖ ^ 9)) := by
                refine Finset.sum_bij (fun j _ => ⟨j.1, Finset.mem_range.mp j.2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a _ b _ hab => Subtype.ext (congrArg Fin.val hab))
                  (fun b _ => ⟨⟨b.1, Finset.mem_range.mpr b.2⟩, Finset.mem_attach _ _, rfl⟩)
                  (fun _ _ => rfl)
      refine le_trans hfin_eq ?_
      dsimp [C_poly]
      rw [Finset.sum_mul]
      exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)
    have hsum_rem :
        ‖Complex.exp u -
            ∑ j ∈ Finset.range 9, ((-2 * (x : ℂ)) ^ j / (j.factorial : ℂ)) * cayleyTruncPow j w‖ ≤
          (C_exp + C_poly) * ‖w‖ ^ 9 := by
      calc
        ‖Complex.exp u -
            ∑ j ∈ Finset.range 9, ((-2 * (x : ℂ)) ^ j / (j.factorial : ℂ)) * cayleyTruncPow j w‖
            = ‖(Complex.exp u - ∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℂ)) +
                ((∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℂ)) -
                  ∑ j ∈ Finset.range 9, ((-2 * (x : ℂ)) ^ j / (j.factorial : ℂ)) * cayleyTruncPow j w)‖ := by
              congr 1; ring
        _ ≤ ‖Complex.exp u - ∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℂ)‖ +
              ‖(∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℂ)) -
                ∑ j ∈ Finset.range 9, ((-2 * (x : ℂ)) ^ j / (j.factorial : ℂ)) * cayleyTruncPow j w‖ :=
            norm_add_le _ _
        _ ≤ C_exp * ‖w‖ ^ 9 + C_poly * ‖w‖ ^ 9 := add_le_add hexp_rem hpoly_rem
        _ = (C_exp + C_poly) * ‖w‖ ^ 9 := by ring
    have hw9_M : ‖w‖ ^ 9 ≤ M ^ 9 * ‖z‖ ^ 9 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hw_M 9
    have hC_ep_nn : 0 ≤ C_exp + C_poly := by
      dsimp [C_exp, C_poly]
      exact add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hCj_nn j))
    calc
      Real.exp (-x) *
          ‖Complex.exp u -
            ∑ j ∈ Finset.range 9, ((-2 * (x : ℂ)) ^ j / (j.factorial : ℂ)) * cayleyTruncPow j w‖
          ≤ Real.exp (-x) * ((C_exp + C_poly) * (M ^ 9 * ‖z‖ ^ 9)) :=
        mul_le_mul_of_nonneg_left
          (le_trans hsum_rem (mul_le_mul_of_nonneg_left hw9_M hC_ep_nn))
          (Real.exp_pos _).le
      _ = C_tot * ‖z‖ ^ 9 := by dsimp [C_tot]; ring
  rw [hFP_eq]
  have hP_split :
      P = fun z => ((Real.exp (-x) : ℂ) * (laguerreP 0 x : ℂ)) +
        ∑ k ∈ Finset.Icc 1 8, ((Real.exp (-x) : ℂ) * (laguerreP k x : ℂ)) * (ω z) ^ k := by
    ext z
    dsimp [P]
    have hrange : Finset.range 9 = insert 0 (Finset.Icc 1 8) := by decide
    rw [hrange, Finset.sum_insert (by simp), pow_zero, mul_one, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hP_split, eighth_coeff_const_add_sum (Finset.Icc 1 8)
    ((Real.exp (-x) : ℂ) * (laguerreP 0 x : ℂ))
    (fun k => (Real.exp (-x) : ℂ) * (laguerreP k x : ℂ))
    (fun k z => (ω z) ^ k)
    (fun k _ => hω_diff.pow k)]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## 4. Differential Transfer, `L^2` Monotonicity, and Rolle Quadratic Interpolation -/

/-- Real scalar response `φ_c(x) = e^{-x} ∑_{k=1}^8 p_k(x) c_k`. -/
noncomputable def phiLaguerre (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ k ∈ Finset.Icc 1 8, laguerreP k x * c k

/-- First derivative `φ_c'(x) = e^{-x} ∑_{k=1}^8 d_{k,1}(x) c_k`. -/
noncomputable def phiLaguerreDeriv1 (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ k ∈ Finset.Icc 1 8, laguerreD1 k x * c k

/-- Second derivative `φ_c''(x) = e^{-x} ∑_{k=1}^8 d_{k,2}(x) c_k`. -/
noncomputable def phiLaguerreDeriv2 (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ k ∈ Finset.Icc 1 8, laguerreD2 k x * c k

private lemma hasDerivAt_poly8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 x : ℝ) :
    HasDerivAt
      (fun y : ℝ => a0 + a1 * y + a2 * y ^ 2 + a3 * y ^ 3 + a4 * y ^ 4 +
        a5 * y ^ 5 + a6 * y ^ 6 + a7 * y ^ 7 + a8 * y ^ 8)
      (a1 + 2 * a2 * x + 3 * a3 * x ^ 2 + 4 * a4 * x ^ 3 + 5 * a5 * x ^ 4 +
        6 * a6 * x ^ 5 + 7 * a7 * x ^ 6 + 8 * a8 * x ^ 7) x := by
  have d0 : HasDerivAt (fun _ : ℝ => a0) 0 x := hasDerivAt_const x a0
  have d1 : HasDerivAt (fun y : ℝ => a1 * y) (a1 * 1) x := (hasDerivAt_id x).const_mul a1
  have d2 : HasDerivAt (fun y : ℝ => a2 * y ^ 2) (a2 * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul a2
  have d3 : HasDerivAt (fun y : ℝ => a3 * y ^ 3) (a3 * ((3 : ℕ) * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul a3
  have d4 : HasDerivAt (fun y : ℝ => a4 * y ^ 4) (a4 * ((4 : ℕ) * x ^ (4 - 1))) x :=
    (hasDerivAt_pow 4 x).const_mul a4
  have d5 : HasDerivAt (fun y : ℝ => a5 * y ^ 5) (a5 * ((5 : ℕ) * x ^ (5 - 1))) x :=
    (hasDerivAt_pow 5 x).const_mul a5
  have d6 : HasDerivAt (fun y : ℝ => a6 * y ^ 6) (a6 * ((6 : ℕ) * x ^ (6 - 1))) x :=
    (hasDerivAt_pow 6 x).const_mul a6
  have d7 : HasDerivAt (fun y : ℝ => a7 * y ^ 7) (a7 * ((7 : ℕ) * x ^ (7 - 1))) x :=
    (hasDerivAt_pow 7 x).const_mul a7
  have d8 : HasDerivAt (fun y : ℝ => a8 * y ^ 8) (a8 * ((8 : ℕ) * x ^ (8 - 1))) x :=
    (hasDerivAt_pow 8 x).const_mul a8
  refine ((((((((d0.add d1).add d2).add d3).add d4).add d5).add d6).add d7).add d8).congr_deriv ?_
  push_cast
  ring

private lemma hasDerivAt_laguerreP (k : ℕ) (hk : k ≤ 8) (x : ℝ) :
    HasDerivAt (laguerreP k) (laguerreD1 k x + laguerreP k x) x := by
  interval_cases k
  · have hfn : laguerreP 0 = fun _ : ℝ => (1 : ℝ) := by ext y; rfl
    rw [hfn]; simpa [laguerreP, laguerreD1] using hasDerivAt_const x (1 : ℝ)
  · have hfn : laguerreP 1 = fun y : ℝ => 0 + (-2) * y + 0 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreP]
    rw [hfn]; exact (hasDerivAt_poly8 0 (-2) 0 0 0 0 0 0 0 x).congr_deriv (by simp [laguerreD1]; ring)
  · have hfn : laguerreP 2 = fun y : ℝ => 0 + (-2) * y + 2 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreP]; ring
    rw [hfn]; exact (hasDerivAt_poly8 0 (-2) 2 0 0 0 0 0 0 x).congr_deriv (by simp [laguerreD1]; ring)
  · have hfn : laguerreP 3 = fun y : ℝ => 0 + (-2) * y + 4 * y ^ 2 + (-(4 / 3 : ℝ)) * y ^ 3 + 0 * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreP]; ring
    rw [hfn]; exact (hasDerivAt_poly8 0 (-2) 4 (-(4 / 3)) 0 0 0 0 0 x).congr_deriv (by simp [laguerreD1]; ring)
  · have hfn : laguerreP 4 = fun y : ℝ => 0 + (-2) * y + 6 * y ^ 2 + (-4) * y ^ 3 + (2 / 3 : ℝ) * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreP]; ring
    rw [hfn]; exact (hasDerivAt_poly8 0 (-2) 6 (-4) (2 / 3) 0 0 0 0 x).congr_deriv (by simp [laguerreD1]; ring)
  · have hfn : laguerreP 5 = fun y : ℝ => 0 + (-2) * y + 8 * y ^ 2 + (-8) * y ^ 3 + (8 / 3 : ℝ) * y ^ 4 +
        (-(4 / 15 : ℝ)) * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreP]; ring
    rw [hfn]; exact (hasDerivAt_poly8 0 (-2) 8 (-8) (8 / 3) (-(4 / 15)) 0 0 0 x).congr_deriv (by simp [laguerreD1]; ring)
  · have hfn : laguerreP 6 = fun y : ℝ => 0 + (-2) * y + 10 * y ^ 2 + (-(40 / 3 : ℝ)) * y ^ 3 + (20 / 3 : ℝ) * y ^ 4 +
        (-(4 / 3 : ℝ)) * y ^ 5 + (4 / 45 : ℝ) * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreP]; ring
    rw [hfn]; exact (hasDerivAt_poly8 0 (-2) 10 (-(40 / 3)) (20 / 3) (-(4 / 3)) (4 / 45) 0 0 x).congr_deriv (by simp [laguerreD1]; ring)
  · have hfn : laguerreP 7 = fun y : ℝ => 0 + (-2) * y + 12 * y ^ 2 + (-20) * y ^ 3 + (40 / 3 : ℝ) * y ^ 4 +
        (-4) * y ^ 5 + (8 / 15 : ℝ) * y ^ 6 + (-(8 / 315 : ℝ)) * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreP]; ring
    rw [hfn]; exact (hasDerivAt_poly8 0 (-2) 12 (-20) (40 / 3) (-4) (8 / 15) (-(8 / 315)) 0 x).congr_deriv (by simp [laguerreD1]; ring)
  · have hfn : laguerreP 8 = fun y : ℝ => 0 + (-2) * y + 14 * y ^ 2 + (-28) * y ^ 3 + (70 / 3 : ℝ) * y ^ 4 +
        (-(28 / 3 : ℝ)) * y ^ 5 + (28 / 15 : ℝ) * y ^ 6 + (-(8 / 45 : ℝ)) * y ^ 7 + (2 / 315 : ℝ) * y ^ 8 := by ext y; simp [laguerreP]; ring
    rw [hfn]; exact (hasDerivAt_poly8 0 (-2) 14 (-28) (70 / 3) (-(28 / 3)) (28 / 15) (-(8 / 45)) (2 / 315) x).congr_deriv (by simp [laguerreD1]; ring)

private lemma hasDerivAt_laguerreD1 (k : ℕ) (hk : k ≤ 8) (x : ℝ) :
    HasDerivAt (laguerreD1 k) (laguerreD2 k x + laguerreD1 k x) x := by
  interval_cases k
  · have hfn : laguerreD1 0 = fun _ : ℝ => (-1 : ℝ) := by ext y; rfl
    rw [hfn]; simpa [laguerreD1, laguerreD2] using hasDerivAt_const x (-1 : ℝ)
  · have hfn : laguerreD1 1 = fun y : ℝ => (-2) + 2 * y + 0 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD1]; ring
    rw [hfn]; exact (hasDerivAt_poly8 (-2) 2 0 0 0 0 0 0 0 x).congr_deriv (by simp [laguerreD2]; ring)
  · have hfn : laguerreD1 2 = fun y : ℝ => (-2) + 6 * y + (-2) * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD1]; ring
    rw [hfn]; exact (hasDerivAt_poly8 (-2) 6 (-2) 0 0 0 0 0 0 x).congr_deriv (by simp [laguerreD2]; ring)
  · have hfn : laguerreD1 3 = fun y : ℝ => (-2) + 10 * y + (-8) * y ^ 2 + (4 / 3 : ℝ) * y ^ 3 + 0 * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD1]; ring
    rw [hfn]; exact (hasDerivAt_poly8 (-2) 10 (-8) (4 / 3) 0 0 0 0 0 x).congr_deriv (by simp [laguerreD2]; ring)
  · have hfn : laguerreD1 4 = fun y : ℝ => (-2) + 14 * y + (-18) * y ^ 2 + (20 / 3 : ℝ) * y ^ 3 + (-(2 / 3 : ℝ)) * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD1]; ring
    rw [hfn]; exact (hasDerivAt_poly8 (-2) 14 (-18) (20 / 3) (-(2 / 3)) 0 0 0 0 x).congr_deriv (by simp [laguerreD2]; ring)
  · have hfn : laguerreD1 5 = fun y : ℝ => (-2) + 18 * y + (-32) * y ^ 2 + (56 / 3 : ℝ) * y ^ 3 + (-4) * y ^ 4 +
        (4 / 15 : ℝ) * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD1]; ring
    rw [hfn]; exact (hasDerivAt_poly8 (-2) 18 (-32) (56 / 3) (-4) (4 / 15) 0 0 0 x).congr_deriv (by simp [laguerreD2]; ring)
  · have hfn : laguerreD1 6 = fun y : ℝ => (-2) + 22 * y + (-50) * y ^ 2 + 40 * y ^ 3 + (-(40 / 3 : ℝ)) * y ^ 4 +
        (28 / 15 : ℝ) * y ^ 5 + (-(4 / 45 : ℝ)) * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD1]; ring
    rw [hfn]; exact (hasDerivAt_poly8 (-2) 22 (-50) 40 (-(40 / 3)) (28 / 15) (-(4 / 45)) 0 0 x).congr_deriv (by simp [laguerreD2]; ring)
  · have hfn : laguerreD1 7 = fun y : ℝ => (-2) + 26 * y + (-72) * y ^ 2 + (220 / 3 : ℝ) * y ^ 3 + (-(100 / 3 : ℝ)) * y ^ 4 +
        (36 / 5 : ℝ) * y ^ 5 + (-(32 / 45 : ℝ)) * y ^ 6 + (8 / 315 : ℝ) * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD1]; ring
    rw [hfn]; exact (hasDerivAt_poly8 (-2) 26 (-72) (220 / 3) (-(100 / 3)) (36 / 5) (-(32 / 45)) (8 / 315) 0 x).congr_deriv (by simp [laguerreD2]; ring)
  · have hfn : laguerreD1 8 = fun y : ℝ => (-2) + 30 * y + (-98) * y ^ 2 + (364 / 3 : ℝ) * y ^ 3 + (-70) * y ^ 4 +
        (308 / 15 : ℝ) * y ^ 5 + (-(28 / 9 : ℝ)) * y ^ 6 + (8 / 35 : ℝ) * y ^ 7 + (-(2 / 315 : ℝ)) * y ^ 8 := by ext y; simp [laguerreD1]; ring
    rw [hfn]; exact (hasDerivAt_poly8 (-2) 30 (-98) (364 / 3) (-70) (308 / 15) (-(28 / 9)) (8 / 35) (-(2 / 315)) x).congr_deriv (by simp [laguerreD2]; ring)

private lemma hasDerivAt_laguerreD2 (k : ℕ) (hk : k ≤ 8) (x : ℝ) :
    HasDerivAt (laguerreD2 k) (laguerreD3 k x + laguerreD2 k x) x := by
  interval_cases k
  · have hfn : laguerreD2 0 = fun _ : ℝ => (1 : ℝ) := by ext y; rfl
    rw [hfn]; simpa [laguerreD2, laguerreD3] using hasDerivAt_const x (1 : ℝ)
  · have hfn : laguerreD2 1 = fun y : ℝ => 4 + (-2) * y + 0 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD2]; ring
    rw [hfn]; exact (hasDerivAt_poly8 4 (-2) 0 0 0 0 0 0 0 x).congr_deriv (by simp [laguerreD3]; ring)
  · have hfn : laguerreD2 2 = fun y : ℝ => 8 + (-10) * y + 2 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD2]; ring
    rw [hfn]; exact (hasDerivAt_poly8 8 (-10) 2 0 0 0 0 0 0 x).congr_deriv (by simp [laguerreD3]; ring)
  · have hfn : laguerreD2 3 = fun y : ℝ => 12 + (-26) * y + 12 * y ^ 2 + (-(4 / 3 : ℝ)) * y ^ 3 + 0 * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD2]; ring
    rw [hfn]; exact (hasDerivAt_poly8 12 (-26) 12 (-(4 / 3)) 0 0 0 0 0 x).congr_deriv (by simp [laguerreD3]; ring)
  · have hfn : laguerreD2 4 = fun y : ℝ => 16 + (-50) * y + 38 * y ^ 2 + (-(28 / 3 : ℝ)) * y ^ 3 + (2 / 3 : ℝ) * y ^ 4 +
        0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD2]; ring
    rw [hfn]; exact (hasDerivAt_poly8 16 (-50) 38 (-(28 / 3)) (2 / 3) 0 0 0 0 x).congr_deriv (by simp [laguerreD3]; ring)
  · have hfn : laguerreD2 5 = fun y : ℝ => 20 + (-82) * y + 88 * y ^ 2 + (-(104 / 3 : ℝ)) * y ^ 3 + (16 / 3 : ℝ) * y ^ 4 +
        (-(4 / 15 : ℝ)) * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD2]; ring
    rw [hfn]; exact (hasDerivAt_poly8 20 (-82) 88 (-(104 / 3)) (16 / 3) (-(4 / 15)) 0 0 0 x).congr_deriv (by simp [laguerreD3]; ring)
  · have hfn : laguerreD2 6 = fun y : ℝ => 24 + (-122) * y + 170 * y ^ 2 + (-(280 / 3 : ℝ)) * y ^ 3 + (68 / 3 : ℝ) * y ^ 4 +
        (-(12 / 5 : ℝ)) * y ^ 5 + (4 / 45 : ℝ) * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD2]; ring
    rw [hfn]; exact (hasDerivAt_poly8 24 (-122) 170 (-(280 / 3)) (68 / 3) (-(12 / 5)) (4 / 45) 0 0 x).congr_deriv (by simp [laguerreD3]; ring)
  · have hfn : laguerreD2 7 = fun y : ℝ => 28 + (-170) * y + 292 * y ^ 2 + (-(620 / 3 : ℝ)) * y ^ 3 + (208 / 3 : ℝ) * y ^ 4 +
        (-(172 / 15 : ℝ)) * y ^ 5 + (8 / 9 : ℝ) * y ^ 6 + (-(8 / 315 : ℝ)) * y ^ 7 + 0 * y ^ 8 := by ext y; simp [laguerreD2]; ring
    rw [hfn]; exact (hasDerivAt_poly8 28 (-170) 292 (-(620 / 3)) (208 / 3) (-(172 / 15)) (8 / 9) (-(8 / 315)) 0 x).congr_deriv (by simp [laguerreD3]; ring)
  · have hfn : laguerreD2 8 = fun y : ℝ => 32 + (-226) * y + 462 * y ^ 2 + (-(1204 / 3 : ℝ)) * y ^ 3 + (518 / 3 : ℝ) * y ^ 4 +
        (-(196 / 5 : ℝ)) * y ^ 5 + (212 / 45 : ℝ) * y ^ 6 + (-(88 / 315 : ℝ)) * y ^ 7 + (2 / 315 : ℝ) * y ^ 8 := by ext y; simp [laguerreD2]; ring
    rw [hfn]; exact (hasDerivAt_poly8 32 (-226) 462 (-(1204 / 3)) (518 / 3) (-(196 / 5)) (212 / 45) (-(88 / 315)) (2 / 315) x).congr_deriv (by simp [laguerreD3]; ring)

/-- First derivative of `phiLaguerre c`. -/
theorem hasDerivAt_phiLaguerre (c : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (phiLaguerre c) (phiLaguerreDeriv1 c x) x := by
  unfold phiLaguerre phiLaguerreDeriv1
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hsum : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.Icc 1 8, laguerreP k y * c k)
      (∑ k ∈ Finset.Icc 1 8, (laguerreD1 k x + laguerreP k x) * c k) x := by
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hk8 : k ≤ 8 := (Finset.mem_Icc.mp hk).2
    exact (hasDerivAt_laguerreP k hk8 x).mul_const (c k)
  refine (hexp.mul hsum).congr_deriv ?_
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- Second derivative of `phiLaguerre c` (derivative of `phiLaguerreDeriv1 c`). -/
theorem hasDerivAt_phiLaguerreDeriv1 (c : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (phiLaguerreDeriv1 c) (phiLaguerreDeriv2 c x) x := by
  unfold phiLaguerreDeriv1 phiLaguerreDeriv2
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hsum : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.Icc 1 8, laguerreD1 k y * c k)
      (∑ k ∈ Finset.Icc 1 8, (laguerreD2 k x + laguerreD1 k x) * c k) x := by
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hk8 : k ≤ 8 := (Finset.mem_Icc.mp hk).2
    exact (hasDerivAt_laguerreD1 k hk8 x).mul_const (c k)
  refine (hexp.mul hsum).congr_deriv ?_
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- Exact monotonicity of `B_0(x)^2 = e^{-2x} ∑_{k=0}^8 p_k(x)^2` across `ℝ`:
its derivative equals `-2 e^{-2x} (∑_{k=0}^8 p_k(x))^2 ≤ 0`. -/
theorem antitone_B0Sq :
    Antitone (fun x : ℝ => Real.exp (-2 * x) * ∑ k ∈ Finset.range 9, laguerreP k x ^ 2) := by
  let f : ℝ → ℝ := fun x => Real.exp (-2 * x) * ∑ k ∈ Finset.range 9, laguerreP k x ^ 2
  have hderiv : ∀ x : ℝ,
      HasDerivAt f (Real.exp (-2 * x) * (-2 * (∑ k ∈ Finset.range 9, laguerreP k x) ^ 2)) x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-2 * y)) (-2 * Real.exp (-2 * x)) x := by
      have h1 : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
      simpa [mul_comm] using h1.exp
    have hsum : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range 9, laguerreP k y ^ 2)
        (∑ k ∈ Finset.range 9, 2 * laguerreP k x * (laguerreD1 k x + laguerreP k x)) x := by
      refine HasDerivAt.fun_sum fun k hk => ?_
      have hk8 : k ≤ 8 := by simp only [Finset.mem_range] at hk; omega
      have hp := hasDerivAt_laguerreP k hk8 x
      have hmul := (hp.mul hp).congr_deriv (by ring : (laguerreD1 k x + laguerreP k x) * laguerreP k x + laguerreP k x * (laguerreD1 k x + laguerreP k x) = 2 * laguerreP k x * (laguerreD1 k x + laguerreP k x))
      simpa only [sq, Pi.mul_def] using hmul
    refine (hexp.mul hsum).congr_deriv ?_
    have hpoly :
        (∑ k ∈ Finset.range 9, 2 * laguerreP k x * (laguerreD1 k x + laguerreP k x)) -
            2 * (∑ k ∈ Finset.range 9, laguerreP k x ^ 2) =
          -2 * (∑ k ∈ Finset.range 9, laguerreP k x) ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, laguerreP, laguerreD1]
      ring
    linear_combination Real.exp (-2 * x) * hpoly
  refine antitone_of_deriv_nonpos (fun x => (hderiv x).differentiableAt) fun x => ?_
  rw [(hderiv x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (by nlinarith [sq_nonneg (∑ k ∈ Finset.range 9, laguerreP k x)])

/-- Exact monotonicity of `B_2(x)^2 = e^{-2x} ∑_{k=0}^8 d_{k,2}(x)^2` across `ℝ`:
its derivative equals `-2 e^{-2x} (∑_{k=0}^8 d_{k,2}(x))^2 ≤ 0`. -/
theorem antitone_B2Sq :
    Antitone (fun x : ℝ => Real.exp (-2 * x) * ∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2) := by
  let f : ℝ → ℝ := fun x => Real.exp (-2 * x) * ∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2
  have hderiv : ∀ x : ℝ,
      HasDerivAt f (Real.exp (-2 * x) * (-2 * (∑ k ∈ Finset.range 9, laguerreD2 k x) ^ 2)) x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-2 * y)) (-2 * Real.exp (-2 * x)) x := by
      have h1 : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
      simpa [mul_comm] using h1.exp
    have hsum : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range 9, laguerreD2 k y ^ 2)
        (∑ k ∈ Finset.range 9, 2 * laguerreD2 k x * (laguerreD3 k x + laguerreD2 k x)) x := by
      refine HasDerivAt.fun_sum fun k hk => ?_
      have hk8 : k ≤ 8 := by simp only [Finset.mem_range] at hk; omega
      have hd := hasDerivAt_laguerreD2 k hk8 x
      have hmul := (hd.mul hd).congr_deriv (by ring : (laguerreD3 k x + laguerreD2 k x) * laguerreD2 k x + laguerreD2 k x * (laguerreD3 k x + laguerreD2 k x) = 2 * laguerreD2 k x * (laguerreD3 k x + laguerreD2 k x))
      simpa only [sq, Pi.mul_def] using hmul
    refine (hexp.mul hsum).congr_deriv ?_
    have hpoly :
        (∑ k ∈ Finset.range 9, 2 * laguerreD2 k x * (laguerreD3 k x + laguerreD2 k x)) -
            2 * (∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2) =
          -2 * (∑ k ∈ Finset.range 9, laguerreD2 k x) ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, laguerreD2, laguerreD3]
      ring
    linear_combination Real.exp (-2 * x) * hpoly
  refine antitone_of_deriv_nonpos (fun x => (hderiv x).differentiableAt) fun x => ?_
  rw [(hderiv x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (by nlinarith [sq_nonneg (∑ k ∈ Finset.range 9, laguerreD2 k x)])

/-- **Rolle Quadratic Linear-Interpolation Upper Bound**: If `g` has second derivative `g''`
everywhere on `ℝ` with `|g'' y| ≤ M₂` (`0 ≤ M₂`) on `[a, b]` (`a < b`), then for all `x ∈ [a, b]`,
`g x ≤ max (g a) (g b) + (M₂ / 8) * (b - a) ^ 2`. -/
theorem quad_interp_upper_bound
    (g g' g'' : ℝ → ℝ)
    (hg1 : ∀ y : ℝ, HasDerivAt g (g' y) y)
    (hg2 : ∀ y : ℝ, HasDerivAt g' (g'' y) y)
    {a b x M₂ : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) (hM2_nn : 0 ≤ M₂)
    (hM2 : ∀ y ∈ Set.Icc a b, |g'' y| ≤ M₂) :
    g x ≤ max (g a) (g b) + (M₂ / 8) * (b - a) ^ 2 := by
  have hrem_nn : 0 ≤ (M₂ / 8) * (b - a) ^ 2 :=
    mul_nonneg (div_nonneg hM2_nn (by norm_num : (0 : ℝ) ≤ 8)) (sq_nonneg _)
  rcases eq_or_lt_of_le hax with hax_eq | hax_lt
  · rw [← hax_eq]; linarith [le_max_left (g a) (g b)]
  rcases eq_or_lt_of_le hxb with hxb_eq | hxb_lt
  · rw [hxb_eq]; linarith [le_max_right (g a) (g b)]
  let slopeAB : ℝ := (g b - g a) / (b - a)
  let L : ℝ → ℝ := fun y => g a + slopeAB * (y - a)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hL_a : L a = g a := by simp [L]
  have hL_b : L b = g b := by
    dsimp [L, slopeAB]
    rw [div_mul_cancel₀ _ hba_pos.ne']
    ring
  have hL_le_max : L x ≤ max (g a) (g b) := by
    have hconv :
        L x = ((b - x) / (b - a)) * g a + ((x - a) / (b - a)) * g b := by
      dsimp [L, slopeAB]
      field_simp [hba_pos.ne']
      ring
    have hw1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith) hba_pos.le
    have hw2 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hba_pos.le
    have hw_sum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
      field_simp [hba_pos.ne']; ring
    rw [hconv]
    calc
      ((b - x) / (b - a)) * g a + ((x - a) / (b - a)) * g b
          ≤ ((b - x) / (b - a)) * max (g a) (g b) + ((x - a) / (b - a)) * max (g a) (g b) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hw1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hw2)
      _ = (((b - x) / (b - a)) + ((x - a) / (b - a))) * max (g a) (g b) := by ring
      _ = max (g a) (g b) := by rw [hw_sum, one_mul]
  have hden_pos : 0 < (x - a) * (b - x) := mul_pos (sub_pos.mpr hax_lt) (sub_pos.mpr hxb_lt)
  let K : ℝ := (g x - L x) / ((x - a) * (b - x))
  let q : ℝ → ℝ := fun y => g y - L y - K * ((y - a) * (b - y))
  let q' : ℝ → ℝ := fun y => g' y - slopeAB - K * (a + b - 2 * y)
  let q'' : ℝ → ℝ := fun y => g'' y + 2 * K
  have hq1 : ∀ y : ℝ, HasDerivAt q (q' y) y := by
    intro y
    have hL1 : HasDerivAt L slopeAB y := by
      dsimp [L]
      have := ((hasDerivAt_id y).sub_const a).const_mul slopeAB
      simpa using this.const_add (g a)
    have hp1 : HasDerivAt (fun z : ℝ => K * ((z - a) * (b - z))) (K * (a + b - 2 * y)) y := by
      have hquad : (fun z : ℝ => K * ((z - a) * (b - z))) =
          fun z : ℝ => (-K * a * b) + (K * (a + b)) * z + (-K) * z ^ 2 +
            0 * z ^ 3 + 0 * z ^ 4 + 0 * z ^ 5 + 0 * z ^ 6 + 0 * z ^ 7 + 0 * z ^ 8 := by
        ext z; ring
      rw [hquad]
      exact (hasDerivAt_poly8 (-K * a * b) (K * (a + b)) (-K) 0 0 0 0 0 0 y).congr_deriv (by ring)
    exact ((hg1 y).sub hL1).sub hp1
  have hq2 : ∀ y : ℝ, HasDerivAt q' (q'' y) y := by
    intro y
    have hp2 : HasDerivAt (fun z : ℝ => slopeAB + K * (a + b - 2 * z)) (-2 * K) y := by
      have hlin : (fun z : ℝ => slopeAB + K * (a + b - 2 * z)) =
          fun z : ℝ => (slopeAB + K * (a + b)) + (-2 * K) * z + 0 * z ^ 2 +
            0 * z ^ 3 + 0 * z ^ 4 + 0 * z ^ 5 + 0 * z ^ 6 + 0 * z ^ 7 + 0 * z ^ 8 := by
        ext z; ring
      rw [hlin]
      exact (hasDerivAt_poly8 (slopeAB + K * (a + b)) (-2 * K) 0 0 0 0 0 0 0 y).congr_deriv (by ring)
    have hrew : q' = fun z => g' z - (slopeAB + K * (a + b - 2 * z)) := by
      ext z; dsimp [q']; ring
    rw [hrew]
    refine ((hg2 y).sub hp2).congr_deriv ?_
    dsimp [q'']; ring
  have hqa : q a = 0 := by simp [q, hL_a]
  have hqb : q b = 0 := by simp [q, hL_b]
  have hqx : q x = 0 := by
    dsimp [q, K]
    rw [div_mul_cancel₀ _ hden_pos.ne']
    ring
  have hq_diff : Differentiable ℝ q := fun y => (hq1 y).differentiableAt
  have hq'_diff : Differentiable ℝ q' := fun y => (hq2 y).differentiableAt
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_zero⟩ :=
    exists_deriv_eq_zero hax_lt hq_diff.continuous.continuousOn (by rw [hqa, hqx])
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_zero⟩ :=
    exists_deriv_eq_zero hxb_lt hq_diff.continuous.continuousOn (by rw [hqx, hqb])
  rw [(hq1 ξ₁).deriv] at hξ₁_zero
  rw [(hq1 ξ₂).deriv] at hξ₂_zero
  have hξ_lt : ξ₁ < ξ₂ := lt_trans hξ₁_mem.2 hξ₂_mem.1
  obtain ⟨η, hη_mem, hη_zero⟩ :=
    exists_deriv_eq_zero hξ_lt hq'_diff.continuous.continuousOn (by rw [hξ₁_zero, hξ₂_zero])
  rw [(hq2 η).deriv] at hη_zero
  have hη_in : η ∈ Set.Icc a b :=
    ⟨le_of_lt (lt_trans hξ₁_mem.1 hη_mem.1), le_of_lt (lt_trans hη_mem.2 hξ₂_mem.2)⟩
  have hK_le : K ≤ M₂ / 2 := by
    have h2K : 2 * K = -g'' η := by dsimp [q''] at hη_zero; linarith
    have habs : -g'' η ≤ |g'' η| := neg_le_abs (g'' η)
    have hbound := hM2 η hη_in
    linarith
  have hgx_eq : g x = L x + K * ((x - a) * (b - x)) := by
    dsimp [K]
    rw [div_mul_cancel₀ _ hden_pos.ne']
    ring
  have hprod_le : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    have : 0 ≤ (2 * x - a - b) ^ 2 := sq_nonneg _
    linarith
  rw [hgx_eq]
  calc
    L x + K * ((x - a) * (b - x))
        ≤ max (g a) (g b) + (M₂ / 2) * ((x - a) * (b - x)) :=
          add_le_add hL_le_max (mul_le_mul_of_nonneg_right hK_le hden_pos.le)
    _ ≤ max (g a) (g b) + (M₂ / 2) * ((b - a) ^ 2 / 4) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod_le (div_nonneg hM2_nn (by norm_num : (0 : ℝ) ≤ 2)))
    _ = max (g a) (g b) + (M₂ / 8) * (b - a) ^ 2 := by ring

end TruthMines.KrzyzUniformBound

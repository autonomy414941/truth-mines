-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ComplexUniformization
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Symmetric Tate theta and normalized sigma

The adopted complex Tate analytic construction gives the symmetric product
and the derivative-normalized symmetric Tate theta (called sigmaE).
This normalization is not an identification with the unmodified classical
Weierstrass sigma function.
The product converges locally uniformly for |q| < 1, with the genuine
period-pair zero locus when q comes from the upper half-plane. The
logarithmic derivative, simple zero at the origin, doubling and two-variable
addition identities are reused by the existing regulator packages.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

open TruthMines.Core.AlgebraicGeometry.Hodge (pairPeriodLattice countable_pairPeriodLattice
  mem_pairPeriodLattice_iff_exp isClosed_pairPeriodLattice)

/-- Leading double-pole limit `z² · XE(z) → 1` as `z → 0` (`z ≠ 0`) for any `0 < ω₁` and
`‖q‖ < 1`. -/
theorem tendsto_sq_mul_XE_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) {q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun z : ℂ ↦ z ^ 2 * XE ω₁ q z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  obtain ⟨δ₀, M₀, hδ₀_pos, _, _, happrox_1⟩ :=
    complex_tateZeta_and_tateShortX_one_add_approx hq1
  let tFn : ℂ → ℂ := fun z ↦ uParam ω₁ z - 1
  have ht_deriv : HasDerivAt tFn (scaleLam ω₁) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ scaleLam ω₁ * z) (scaleLam ω₁ * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_mul (scaleLam ω₁)
    have h2 := h1.cexp
    simp only [mul_zero, Complex.exp_zero, one_mul, mul_one] at h2
    have h3 := h2.sub_const (1 : ℂ)
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      dsimp [tFn]; rw [uParam_eq_cexp_scaleLam])
  have ht_slope : Tendsto (fun z : ℂ ↦ tFn z / z) (𝓝[≠] (0 : ℂ)) (𝓝 (scaleLam ω₁)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp ht_deriv
    refine hs.congr fun z ↦ ?_
    simp [_root_.slope, tFn, uParam_zero, div_eq_inv_mul]
  have hratio_sq : Tendsto (fun z : ℂ ↦ (scaleLam ω₁ * z / tFn z) ^ 2)
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hinv : Tendsto (fun z : ℂ ↦ scaleLam ω₁ / (tFn z / z))
        (𝓝[≠] (0 : ℂ)) (𝓝 (scaleLam ω₁ / scaleLam ω₁)) :=
      tendsto_const_nhds.div ht_slope (scaleLam_ne_zero hω₁)
    rw [div_self (scaleLam_ne_zero hω₁)] at hinv
    have hp := hinv.pow 2
    rw [one_pow] at hp
    refine hp.congr fun z ↦ ?_
    congr 1; field_simp
  have ht_cont : ContinuousAt tFn 0 := ht_deriv.continuousAt
  have ht_zero : Tendsto tFn (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h0 : tFn 0 = 0 := by simp [tFn, uParam_zero]
    have ht0 : Tendsto tFn (𝓝 (0 : ℂ)) (𝓝 0) := by simpa [h0] using ht_cont.tendsto
    exact ht0.mono_left nhdsWithin_le_nhds
  have ht2X_lim : Tendsto (fun z : ℂ ↦ (tFn z) ^ 2 * tateShortX (uParam ω₁ z) q)
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hdiff0 : Tendsto
        (fun z : ℂ ↦ (tFn z) ^ 2 * tateShortX (uParam ω₁ z) q -
          (1 + tFn z + (tFn z) ^ 2 / 12 + tateS 3 q * (tFn z) ^ 4 -
            tateS 3 q * (tFn z) ^ 5 +
            (tateS 5 q / 12 + 11 * tateS 3 q / 12) * (tFn z) ^ 6))
        (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hev_δ : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ‖tFn z‖ ≤ δ₀ := by
        filter_upwards [ht_zero.eventually (Metric.ball_mem_nhds 0 hδ₀_pos)] with z hz
        simpa [Metric.mem_ball, dist_zero_right] using hz.le
      have hev_ne0 : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), tFn z ≠ 0 := by
        have hball : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) (ω₁ / 2) ∧ z ≠ 0 := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hω₁)] with z hz hne
          exact ⟨hz, hne⟩
        filter_upwards [hball] with z ⟨hz_b, hz_ne⟩ ht0
        rw [Metric.mem_ball, dist_zero_right] at hz_b
        have hexp1 : cexp (2 * Real.pi * I * z / (ω₁ : ℂ)) = 1 := sub_eq_zero.mp ht0
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
        have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
        have hzk : z = (k : ℂ) * (ω₁ : ℂ) := by
          apply mul_left_cancel₀ h2pi_ne
          have h1 : 2 * Real.pi * I * z = (k : ℂ) * (2 * Real.pi * I) * (ω₁ : ℂ) :=
            (div_eq_iff hω₁_ne).mp hk
          linear_combination h1
        have hnorm_z : ‖z‖ = |(k : ℝ)| * ω₁ := by
          rw [hzk, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hω₁]
        rcases eq_or_ne k 0 with rfl | hk_ne
        · simp at hzk; exact hz_ne hzk
        · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            have hk_abs : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
            have hcast : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by simp
            rw [← hcast]; exact_mod_cast hk_abs
          nlinarith
      have hM7 : Tendsto (fun z : ℂ ↦ M₀ * ‖tFn z‖ ^ 7) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have hn0 : Tendsto (fun z : ℂ ↦ ‖tFn z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
          simpa using ht_zero.norm
        simpa using (hn0.pow 7).const_mul M₀
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM7)
      filter_upwards [hev_ne0, hev_δ] with z hne hle
      have h1p : 1 + tFn z = uParam ω₁ z := by dsimp [tFn]; ring
      simpa only [h1p] using (happrox_1 hne hle).2
    have hpoly_lim : Tendsto
        (fun z : ℂ ↦ (1 : ℂ) + tFn z + (tFn z) ^ 2 / 12 + tateS 3 q * (tFn z) ^ 4 -
          tateS 3 q * (tFn z) ^ 5 +
          (tateS 5 q / 12 + 11 * tateS 3 q / 12) * (tFn z) ^ 6)
        (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have hc : Continuous (fun t : ℂ ↦ (1 : ℂ) + t + t ^ 2 / 12 +
          tateS 3 q * t ^ 4 - tateS 3 q * t ^ 5 +
          (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 6) := by fun_prop
      have hcomp := (hc.tendsto 0).comp ht_zero
      simpa [Function.comp_def] using hcomp
    simpa using hdiff0.add hpoly_lim
  have hprod := hratio_sq.mul ht2X_lim
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  have hev_ne : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), tFn z ≠ 0 := by
    filter_upwards [hratio_sq.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with z hz ht0
    have hz' : dist ((scaleLam ω₁ * z / tFn z) ^ 2) 1 < 1 / 2 := hz
    rw [ht0, div_zero, zero_pow (by norm_num), Complex.dist_eq] at hz'
    norm_num at hz'
  filter_upwards [hev_ne] with z hne
  unfold XE
  field_simp [hne]

/-- Punctured neighborhood of `0` disjoint from `pairPeriodLattice ω₁ (ω₁ * τ)`. -/
theorem eventually_not_mem_periodLattice_nhdsNE_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁)
    (τ : UpperHalfPlane) :
    ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∉ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ) := by
  let r₀ : ℝ := min (ω₁ / 2) (ω₁ * τ.im / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hω₁) (half_pos (mul_pos hω₁ τ.im_pos))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀_pos] with z hz hne ⟨m₁, m₂, hm⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  rcases eq_or_ne m₂ 0 with rfl | hm₂_ne
  · simp only [Int.cast_zero, zero_mul, add_zero] at hm
    rcases eq_or_ne m₁ 0 with rfl | hm₁_ne
    · simp at hm; exact hne hm
    · have hk1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
        have hk_abs : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr hm₁_ne
        have hcast : ((m₁.natAbs : ℕ) : ℝ) = |(m₁ : ℝ)| := by simp
        rw [← hcast]; exact_mod_cast hk_abs
      have hnorm : ‖z‖ = |(m₁ : ℝ)| * ω₁ := by
        rw [hm, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hω₁]
      have hlt : ‖z‖ < ω₁ / 2 := hz.trans_le (min_le_left _ _)
      nlinarith
  · have hk1 : (1 : ℝ) ≤ |(m₂ : ℝ)| := by
      have hk_abs : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr hm₂_ne
      have hcast : ((m₂.natAbs : ℕ) : ℝ) = |(m₂ : ℝ)| := by simp
      rw [← hcast]; exact_mod_cast hk_abs
    have him_eq : |z.im| = |(m₂ : ℝ)| * (ω₁ * τ.im) := by
      have him := congrArg Complex.im hm
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
        Complex.ofReal_im, Complex.ofReal_re, mul_zero, add_zero, zero_mul, zero_add] at him
      have hcast_im : (τ : ℂ).im = τ.im := rfl
      rw [him, hcast_im, abs_mul, abs_of_pos (mul_pos hω₁ τ.im_pos)]
    have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hlt : ‖z‖ < ω₁ * τ.im / 2 := hz.trans_le (min_le_right _ _)
    nlinarith [mul_pos hω₁ τ.im_pos]

/-- Leading triple-pole square limit `(z³ · YE(z))² → 1` as `z → 0` (`z ≠ 0`). -/
theorem tendsto_cube_mul_YE_sq_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) :
    Tendsto (fun z : ℂ ↦ (z ^ 3 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z) ^ 2)
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hX := tendsto_sq_mul_XE_zero hω₁ hq1
  have hz0 : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z : ℂ ↦ (z ^ 2 * XE ω₁ q z) ^ 3) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa using hX.pow 3
  have h2 : Tendsto (fun z : ℂ ↦ A * z ^ 4 * (z ^ 2 * XE ω₁ q z)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hz4 : Tendsto (fun z : ℂ ↦ A * z ^ 4) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa using (hz0.pow 4).const_mul A
    simpa using hz4.mul hX
  have h3 : Tendsto (fun z : ℂ ↦ B * z ^ 6) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (hz0.pow 6).const_mul B
  have hrhs : Tendsto
      (fun z : ℂ ↦ (z ^ 2 * XE ω₁ q z) ^ 3 + A * z ^ 4 * (z ^ 2 * XE ω₁ q z) + B * z ^ 6)
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa using (h1.add h2).add h3
  refine hrhs.congr' ?_
  filter_upwards [eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ] with z hz
  have hcub := YE_sq_eq_cubic hω₁ τ hA hB hz
  calc (z ^ 2 * XE ω₁ q z) ^ 3 + A * z ^ 4 * (z ^ 2 * XE ω₁ q z) + B * z ^ 6
      = z ^ 6 * (XE ω₁ q z ^ 3 + A * XE ω₁ q z + B) := by ring
    _ = z ^ 6 * YE ω₁ q z ^ 2 := by rw [← hcub]
    _ = (z ^ 3 * YE ω₁ q z) ^ 2 := by ring

/-- Half-exponential coordinate `uHalf(z) = exp(π i z / ω₁)` (`uHalf(z)² = uParam(z)`). -/
def uHalf (ω₁ : ℝ) (z : ℂ) : ℂ :=
  cexp (Real.pi * I * z / (ω₁ : ℂ))

theorem uHalf_eq_cexp (ω₁ : ℝ) (z : ℂ) :
    uHalf ω₁ z = cexp ((scaleLam ω₁ / 2) * z) := by
  unfold uHalf scaleLam
  congr 1; ring

theorem uHalf_ne_zero (ω₁ : ℝ) (z : ℂ) : uHalf ω₁ z ≠ 0 :=
  Complex.exp_ne_zero _

theorem uHalf_zero (ω₁ : ℝ) : uHalf ω₁ 0 = 1 := by
  simp [uHalf]

theorem uHalf_sq (ω₁ : ℝ) (z : ℂ) : uHalf ω₁ z ^ 2 = uParam ω₁ z := by
  rw [sq, uHalf_eq_cexp, uParam_eq_cexp_scaleLam, ← Complex.exp_add]
  congr 1; ring

theorem uHalf_add (ω₁ : ℝ) (z₁ z₂ : ℂ) :
    uHalf ω₁ (z₁ + z₂) = uHalf ω₁ z₁ * uHalf ω₁ z₂ := by
  simp only [uHalf_eq_cexp, mul_add, Complex.exp_add]

theorem uHalf_neg (ω₁ : ℝ) (z : ℂ) :
    uHalf ω₁ (-z) = (uHalf ω₁ z)⁻¹ := by
  simp only [uHalf_eq_cexp, mul_neg, Complex.exp_neg]

theorem uHalf_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (z : ℂ) :
    uHalf ω₁ (z + (ω₁ : ℂ)) = -uHalf ω₁ z := by
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  rw [uHalf_add]
  have h1 : uHalf ω₁ (ω₁ : ℂ) = -1 := by
    unfold uHalf
    rw [mul_div_cancel_right₀ _ hω₁_ne, Complex.exp_pi_mul_I]
  rw [h1, mul_neg_one]

theorem uHalf_sub_inv_eq_zero_iff (ω₁ : ℝ) (z : ℂ) :
    uHalf ω₁ z - (uHalf ω₁ z)⁻¹ = 0 ↔ uParam ω₁ z = 1 := by
  have hne := uHalf_ne_zero ω₁ z
  rw [← uHalf_sq]
  constructor
  · intro h
    have h1 : uHalf ω₁ z = (uHalf ω₁ z)⁻¹ := sub_eq_zero.mp h
    calc uHalf ω₁ z ^ 2 = uHalf ω₁ z * uHalf ω₁ z := sq _
      _ = uHalf ω₁ z * (uHalf ω₁ z)⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hne
  · intro h
    apply mul_left_cancel₀ hne
    rw [mul_sub, ← sq, h, mul_inv_cancel₀ hne, sub_self, mul_zero]

theorem hasDerivAt_uHalf (ω₁ : ℝ) (z : ℂ) :
    HasDerivAt (uHalf ω₁) ((scaleLam ω₁ / 2) * uHalf ω₁ z) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (scaleLam ω₁ / 2) * w) ((scaleLam ω₁ / 2) * 1) z :=
    (hasDerivAt_id z).const_mul (scaleLam ω₁ / 2)
  have hexp := hlin.cexp
  simp only [mul_one] at hexp
  have hmul : cexp ((scaleLam ω₁ / 2) * z) * (scaleLam ω₁ / 2) =
      (scaleLam ω₁ / 2) * uHalf ω₁ z := by
    rw [uHalf_eq_cexp, mul_comm]
  rw [hmul] at hexp
  exact hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ uHalf_eq_cexp ω₁ w)

theorem hasDerivAt_uParam (ω₁ : ℝ) (z : ℂ) :
    HasDerivAt (uParam ω₁) (scaleLam ω₁ * uParam ω₁ z) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ scaleLam ω₁ * w) (scaleLam ω₁ * 1) z :=
    (hasDerivAt_id z).const_mul (scaleLam ω₁)
  have hexp := hlin.cexp
  simp only [mul_one] at hexp
  have hmul : cexp (scaleLam ω₁ * z) * scaleLam ω₁ = scaleLam ω₁ * uParam ω₁ z := by
    rw [uParam_eq_cexp_scaleLam, mul_comm]
  rw [hmul] at hexp
  exact hexp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ uParam_eq_cexp_scaleLam ω₁ w)

/-- `n`-th bilateral theta factor `(1 - q^(n+1) u(z)) (1 - q^(n+1) u(z)⁻¹)`. -/
def thetaFactor (ω₁ : ℝ) (q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (1 - q ^ (n + 1) * uParam ω₁ z) * (1 - q ^ (n + 1) * (uParam ω₁ z)⁻¹)

/-- Remainder `a_n(z) = q^(2n+2) - q^(n+1)(u(z) + u(z)⁻¹)` satisfying `thetaFactor = 1 + thetaRem`. -/
def thetaRem (ω₁ : ℝ) (q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  q ^ (2 * n + 2) - q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹)

theorem thetaFactor_eq_one_add_thetaRem (ω₁ : ℝ) (q : ℂ) (n : ℕ) (z : ℂ) :
    thetaFactor ω₁ q n z = 1 + thetaRem ω₁ q n z := by
  unfold thetaFactor thetaRem
  have hu := uParam_ne_zero ω₁ z
  calc (1 - q ^ (n + 1) * uParam ω₁ z) * (1 - q ^ (n + 1) * (uParam ω₁ z)⁻¹)
      = 1 - q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹) +
          q ^ (n + 1) * q ^ (n + 1) * (uParam ω₁ z * (uParam ω₁ z)⁻¹) := by ring
    _ = 1 - q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹) +
          q ^ (2 * n + 2) := by
          rw [mul_inv_cancel₀ hu, mul_one, ← pow_add]
          congr 2; omega
    _ = 1 + (q ^ (2 * n + 2) - q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹)) := by ring

/-- Infinite bilateral theta product `∏_{n ≥ 0} (1 - q^(n+1) u(z)) (1 - q^(n+1) u(z)⁻¹)`. -/
def thetaProd (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  ∏' n : ℕ, thetaFactor ω₁ q n z

/-- Entire symmetric odd theta function `θ_sym(z) = (e^{π i z / ω₁} - e^{-π i z / ω₁}) · thetaProd(z)`. -/
def thetaSym (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  (uHalf ω₁ z - (uHalf ω₁ z)⁻¹) * thetaProd ω₁ q z

/-- Finite partial product `∏_{n < N} thetaFactor ω₁ q n z`. -/
def thetaProdPartial (N : ℕ) (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, thetaFactor ω₁ q n z

/-- Finite partial symmetric theta function. -/
def thetaSymPartial (N : ℕ) (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  (uHalf ω₁ z - (uHalf ω₁ z)⁻¹) * thetaProdPartial N ω₁ q z

theorem norm_thetaRem_le_on_ball (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z₀ : ℂ) :
    let R : ℝ := Real.exp (‖scaleLam ω₁‖ * (‖z₀‖ + 1))
    ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 →
      ‖thetaRem ω₁ q n z‖ ≤ (1 + 2 * R) * ‖q‖ ^ (n + 1) := by
  intro R n z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have htri := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel] at htri; linarith
  have hu_le : ‖uParam ω₁ z‖ ≤ R := by
    rw [uParam_eq_cexp_scaleLam, Complex.norm_exp]
    dsimp [R]
    refine Real.exp_le_exp.mpr ?_
    calc (scaleLam ω₁ * z).re ≤ ‖scaleLam ω₁ * z‖ := Complex.re_le_norm _
      _ = ‖scaleLam ω₁‖ * ‖z‖ := norm_mul _ _
      _ ≤ ‖scaleLam ω₁‖ * (‖z₀‖ + 1) :=
          mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
  have huinv_le : ‖(uParam ω₁ z)⁻¹‖ ≤ R := by
    rw [← uParam_neg, uParam_eq_cexp_scaleLam, Complex.norm_exp]
    dsimp [R]
    refine Real.exp_le_exp.mpr ?_
    calc (scaleLam ω₁ * (-z)).re ≤ ‖scaleLam ω₁ * (-z)‖ := Complex.re_le_norm _
      _ = ‖scaleLam ω₁‖ * ‖z‖ := by rw [norm_mul, norm_neg]
      _ ≤ ‖scaleLam ω₁‖ * (‖z₀‖ + 1) :=
          mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
  unfold thetaRem
  have hsub := norm_sub_le (q ^ (2 * n + 2)) (q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹))
  have hq2 : ‖q ^ (2 * n + 2)‖ ≤ ‖q‖ ^ (n + 1) := by
    rw [norm_pow, show 2 * n + 2 = (n + 1) + (n + 1) by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) _)
      (pow_le_one₀ (norm_nonneg q) hq1.le)
  have hqu : ‖q ^ (n + 1) * (uParam ω₁ z + (uParam ω₁ z)⁻¹)‖ ≤ (2 * R) * ‖q‖ ^ (n + 1) := by
    rw [norm_mul, norm_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) _)
    have hadd := norm_add_le (uParam ω₁ z) ((uParam ω₁ z)⁻¹)
    linarith
  linarith

theorem summable_norm_thetaRem (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖thetaRem ω₁ q n z‖) := by
  let R : ℝ := Real.exp (‖scaleLam ω₁‖ * (‖z‖ + 1))
  have hgeom : Summable (fun n : ℕ ↦ (1 + 2 * R) * ‖q‖ ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  exact norm_thetaRem_le_on_ball ω₁ hq1 z n (Metric.mem_ball_self zero_lt_one)

theorem multipliable_thetaFactor (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z : ℂ) :
    Multipliable (fun n : ℕ ↦ thetaFactor ω₁ q n z) := by
  simpa only [thetaFactor_eq_one_add_thetaRem] using
    multipliable_one_add_of_summable (summable_norm_thetaRem ω₁ hq1 z)

theorem tendsto_thetaProdPartial (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z : ℂ) :
    Tendsto (fun N : ℕ ↦ thetaProdPartial N ω₁ q z) atTop (𝓝 (thetaProd ω₁ q z)) :=
  (multipliable_thetaFactor ω₁ hq1 z).hasProd.tendsto_prod_nat

theorem tendstoUniformlyOn_thetaProdPartial (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z₀ : ℂ) :
    TendstoUniformlyOn (fun N z ↦ thetaProdPartial N ω₁ q z) (thetaProd ω₁ q)
      atTop (Metric.ball z₀ 1) := by
  let R : ℝ := Real.exp (‖scaleLam ω₁‖ * (‖z₀‖ + 1))
  let C : ℝ := 1 + 2 * R
  have hR_pos : 0 < R := Real.exp_pos _
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let c : ℕ → ℝ := fun n ↦ C * ‖q‖ ^ (n + 1)
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by dsimp [c]; positivity
  have hc_sum : Summable c :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left C
  have hrem_le : ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 → ‖thetaRem ω₁ q n z‖ ≤ c n :=
    fun n _ hz ↦ norm_thetaRem_le_on_ball ω₁ hq1 z₀ n hz
  -- Uniform upper bound `M_B = Real.exp (∑' n, c n)` on all finite partial products:
  let M_B : ℝ := Real.exp (∑' n : ℕ, c n)
  have hM_B_pos : 0 < M_B := Real.exp_pos _
  have hpartial_bound : ∀ (N : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 →
      ‖thetaProdPartial N ω₁ q z‖ ≤ M_B := by
    intro N z hz
    unfold thetaProdPartial
    calc ‖∏ n ∈ Finset.range N, thetaFactor ω₁ q n z‖
        ≤ ∏ n ∈ Finset.range N, ‖thetaFactor ω₁ q n z‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ n ∈ Finset.range N, Real.exp (c n) := by
          have hterm : ∀ n ∈ Finset.range N, ‖thetaFactor ω₁ q n z‖ ≤ Real.exp (c n) := by
            intro n _
            rw [thetaFactor_eq_one_add_thetaRem]
            calc ‖(1 : ℂ) + thetaRem ω₁ q n z‖
                ≤ 1 + ‖thetaRem ω₁ q n z‖ := by simpa using norm_add_le (1 : ℂ) (thetaRem ω₁ q n z)
              _ ≤ 1 + c n := by linarith [hrem_le n hz]
              _ ≤ Real.exp (c n) := by linarith [Real.add_one_le_exp (c n)]
          have hprod_le : ∀ K : Finset ℕ,
              (∀ n ∈ K, ‖thetaFactor ω₁ q n z‖ ≤ Real.exp (c n)) →
                ∏ n ∈ K, ‖thetaFactor ω₁ q n z‖ ≤ ∏ n ∈ K, Real.exp (c n) := by
            intro K
            induction K using Finset.cons_induction with
            | empty => intro _; simp
            | cons a K ha ih =>
              intro hK
              simp only [Finset.prod_cons]
              exact mul_le_mul (hK a (Finset.mem_cons_self a K))
                (ih fun n hn ↦ hK n (Finset.mem_cons_of_mem hn))
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (Real.exp_pos _).le
          exact hprod_le (Finset.range N) hterm
      _ = Real.exp (∑ n ∈ Finset.range N, c n) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' n : ℕ, c n) :=
          Real.exp_le_exp.mpr (hc_sum.sum_le_tsum (Finset.range N) (fun n _ ↦ hc_nn n))
  -- Cauchy tail bound for `M ≥ N`:
  have htail_diff : ∀ {N M : ℕ}, N ≤ M → ∀ {z : ℂ}, z ∈ Metric.ball z₀ 1 →
      ‖thetaProdPartial M ω₁ q z - thetaProdPartial N ω₁ q z‖ ≤
        M_B * (Real.exp (∑' k : ℕ, c (N + k)) - 1) := by
    intro N M hNM z hz
    have hsplit : thetaProdPartial M ω₁ q z - thetaProdPartial N ω₁ q z =
        thetaProdPartial N ω₁ q z *
          ((∏ n ∈ Finset.Ico N M, (1 + thetaRem ω₁ q n z)) - 1) := by
      unfold thetaProdPartial
      have hunion : Finset.range M = Finset.range N ∪ Finset.Ico N M := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range N) (Finset.Ico N M) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
      rw [hunion, Finset.prod_union hdisj]
      simp_rw [← thetaFactor_eq_one_add_thetaRem]
      ring
    rw [hsplit, norm_mul]
    have hIco : ‖(∏ n ∈ Finset.Ico N M, (1 + thetaRem ω₁ q n z)) - 1‖ ≤
        Real.exp (∑' k : ℕ, c (N + k)) - 1 := by
      refine (Finset.norm_prod_one_add_sub_one_le (Finset.Ico N M)
        (fun n ↦ thetaRem ω₁ q n z)).trans ?_
      have hsum_le : ∑ n ∈ Finset.Ico N M, ‖thetaRem ω₁ q n z‖ ≤ ∑' k : ℕ, c (N + k) := by
        calc ∑ n ∈ Finset.Ico N M, ‖thetaRem ω₁ q n z‖
            ≤ ∑ n ∈ Finset.Ico N M, c n := Finset.sum_le_sum fun n _ ↦ hrem_le n hz
          _ = ∑ k ∈ Finset.range (M - N), c (k + N) := by
              rw [Finset.sum_Ico_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]
          _ ≤ ∑' k : ℕ, c (k + N) :=
              ((summable_nat_add_iff N).mpr hc_sum).sum_le_tsum _ (fun k _ ↦ hc_nn (k + N))
          _ = ∑' k : ℕ, c (N + k) := tsum_congr fun k ↦ by rw [Nat.add_comm]
      linarith [Real.exp_le_exp.mpr hsum_le]
    have h1 : 0 ≤ Real.exp (∑' k : ℕ, c (N + k)) - 1 := by
      have hnn : 0 ≤ ∑' k : ℕ, c (N + k) := tsum_nonneg fun k ↦ hc_nn (N + k)
      linarith [Real.one_le_exp hnn]
    exact mul_le_mul (hpartial_bound N hz) hIco (norm_nonneg _) hM_B_pos.le
  -- Pass `M → ∞` to bound `‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖`:
  have hlim_bound : ∀ (N : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 →
      ‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖ ≤
        M_B * (Real.exp (∑' k : ℕ, c (N + k)) - 1) := by
    intro N z hz
    have htend : Tendsto (fun M : ℕ ↦ ‖thetaProdPartial M ω₁ q z - thetaProdPartial N ω₁ q z‖)
        atTop (𝓝 ‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖) :=
      ((tendsto_thetaProdPartial ω₁ hq1 z).sub_const _).norm
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop N] with M hNM
    exact htail_diff hNM hz
  -- Notice `∑' k, c (N + k) = ‖q‖ ^ N * ∑' k, c k → 0` as `N → ∞`:
  have htail_zero : Tendsto (fun N : ℕ ↦ M_B * (Real.exp (∑' k : ℕ, c (N + k)) - 1))
      atTop (𝓝 0) := by
    have hshift : ∀ N : ℕ, (∑' k : ℕ, c (N + k)) = (∑' k : ℕ, c k) * ‖q‖ ^ N := by
      intro N
      have hcongr : (fun k : ℕ ↦ c (N + k)) = fun k : ℕ ↦ c k * ‖q‖ ^ N := by
        ext k; dsimp [c]; rw [show N + k + 1 = (k + 1) + N by omega, pow_add]; ring
      rw [hcongr, tsum_mul_right]
    have hpow0 : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, c k) * ‖q‖ ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul
        (∑' k : ℕ, c k)
    have htsum0 : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, c (N + k)) atTop (𝓝 0) :=
      hpow0.congr fun N ↦ (hshift N).symm
    have hexp0 : Tendsto (fun N : ℕ ↦ Real.exp (∑' k : ℕ, c (N + k)) - 1) atTop (𝓝 0) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp htsum0).sub_const 1
    simpa using hexp0.const_mul M_B
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [htail_zero.eventually (Iio_mem_nhds hε)] with N hN z hz
  rw [dist_eq_norm]
  exact (hlim_bound N hz).trans_lt hN

theorem tendstoUniformlyOn_thetaSymPartial (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z₀ : ℂ) :
    TendstoUniformlyOn (fun N z ↦ thetaSymPartial N ω₁ q z) (thetaSym ω₁ q)
      atTop (Metric.ball z₀ 1) := by
  let L : ℂ → ℂ := fun z ↦ uHalf ω₁ z - (uHalf ω₁ z)⁻¹
  let B_L : ℝ := 2 * Real.exp (‖scaleLam ω₁ / 2‖ * (‖z₀‖ + 1))
  have hBL_pos : 0 < B_L := by dsimp [B_L]; positivity
  have hL_le : ∀ {z : ℂ}, z ∈ Metric.ball z₀ 1 → ‖L z‖ ≤ B_L := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have htri := norm_add_le (z - z₀) z₀
      rw [sub_add_cancel] at htri; linarith
    have h1 : ‖uHalf ω₁ z‖ ≤ Real.exp (‖scaleLam ω₁ / 2‖ * (‖z₀‖ + 1)) := by
      rw [uHalf_eq_cexp, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)))
    have h2 : ‖(uHalf ω₁ z)⁻¹‖ ≤ Real.exp (‖scaleLam ω₁ / 2‖ * (‖z₀‖ + 1)) := by
      rw [← uHalf_neg, uHalf_eq_cexp, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (by rw [norm_mul, norm_neg]; exact mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)))
    have hsub := norm_sub_le (uHalf ω₁ z) ((uHalf ω₁ z)⁻¹)
    dsimp [L, B_L]; linarith
  have hP := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_thetaProdPartial ω₁ hq1 z₀)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hP (ε / B_L) (div_pos hε hBL_pos)] with N hN z hz
  rw [dist_eq_norm]
  have heq : thetaSym ω₁ q z - thetaSymPartial N ω₁ q z =
      L z * (thetaProd ω₁ q z - thetaProdPartial N ω₁ q z) := by
    dsimp [thetaSym, thetaSymPartial, L]; ring
  rw [heq, norm_mul]
  have hd : ‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖ < ε / B_L := by
    simpa [dist_eq_norm] using hN z hz
  calc ‖L z‖ * ‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖
      ≤ B_L * ‖thetaProd ω₁ q z - thetaProdPartial N ω₁ q z‖ :=
        mul_le_mul_of_nonneg_right (hL_le hz) (norm_nonneg _)
    _ < B_L * (ε / B_L) := mul_lt_mul_of_pos_left hd hBL_pos
    _ = ε := mul_div_cancel₀ ε hBL_pos.ne'

theorem differentiable_thetaProd (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) :
    Differentiable ℂ (thetaProd ω₁ q) := by
  intro z₀
  have hdiff_factor : ∀ n : ℕ, Differentiable ℂ (thetaFactor ω₁ q n) := by
    intro n
    have hdu : Differentiable ℂ (uParam ω₁) := fun z ↦ (hasDerivAt_uParam ω₁ z).differentiableAt
    have hdu_inv : Differentiable ℂ (fun z ↦ (uParam ω₁ z)⁻¹) :=
      fun z ↦ (hdu z).inv (uParam_ne_zero ω₁ z)
    exact ((differentiable_const (1 : ℂ)).sub (hdu.const_mul (q ^ (n + 1)))).mul
      ((differentiable_const (1 : ℂ)).sub (hdu_inv.const_mul (q ^ (n + 1))))
  have hdiff_partial : ∀ N : ℕ, DifferentiableOn ℂ (thetaProdPartial N ω₁ q) (Metric.ball z₀ 1) := by
    intro N
    unfold thetaProdPartial
    refine Differentiable.differentiableOn ?_
    have hprod_d : ∀ s : Finset ℕ, Differentiable ℂ (fun z ↦ ∏ n ∈ s, thetaFactor ω₁ q n z) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.prod_cons]
        exact (hdiff_factor a).mul ih
    exact hprod_d (Finset.range N)
  have hloc := (tendstoUniformlyOn_thetaProdPartial ω₁ hq1 z₀).tendstoLocallyUniformlyOn
  exact (hloc.differentiableOn (Filter.Eventually.of_forall hdiff_partial)
    Metric.isOpen_ball).differentiableAt (Metric.ball_mem_nhds z₀ zero_lt_one)

theorem differentiable_thetaSym (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) :
    Differentiable ℂ (thetaSym ω₁ q) := by
  have hd_half : Differentiable ℂ (uHalf ω₁) := fun z ↦ (hasDerivAt_uHalf ω₁ z).differentiableAt
  have hd_inv : Differentiable ℂ (fun z ↦ (uHalf ω₁ z)⁻¹) :=
    fun z ↦ (hd_half z).inv (uHalf_ne_zero ω₁ z)
  exact (hd_half.sub hd_inv).mul (differentiable_thetaProd ω₁ hq1)

theorem thetaProd_neg (ω₁ : ℝ) (q z : ℂ) :
    thetaProd ω₁ q (-z) = thetaProd ω₁ q z := by
  unfold thetaProd
  refine tprod_congr fun n ↦ ?_
  unfold thetaFactor
  rw [uParam_neg, inv_inv, mul_comm]

theorem thetaSym_neg (ω₁ : ℝ) (q z : ℂ) :
    thetaSym ω₁ q (-z) = -thetaSym ω₁ q z := by
  unfold thetaSym
  rw [uHalf_neg, inv_inv, thetaProd_neg]
  ring

theorem thetaProd_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (q z : ℂ) :
    thetaProd ω₁ q (z + (ω₁ : ℂ)) = thetaProd ω₁ q z := by
  unfold thetaProd
  refine tprod_congr fun n ↦ ?_
  unfold thetaFactor
  rw [uParam_add_omega1 hω₁]

theorem thetaSym_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (q z : ℂ) :
    thetaSym ω₁ q (z + (ω₁ : ℂ)) = -thetaSym ω₁ q z := by
  unfold thetaSym
  rw [uHalf_add_omega1 hω₁, inv_neg, thetaProd_add_omega1 hω₁]
  ring

/-- Quasi-periodicity along `ω₂ = ω₁ * τ`:
`θ_sym(z + ω₁ τ) = -exp(-π i τ) · u(z)⁻¹ · θ_sym(z)`. -/
theorem thetaSym_add_omega2 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    thetaSym ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)) =
      -cexp (-Real.pi * I * (τ : ℂ)) * (uParam ω₁ z)⁻¹ * thetaSym ω₁ q z := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set qh := cexp (Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  have hqh_ne : qh ≠ 0 := Complex.exp_ne_zero _
  have hqh_inv : cexp (-Real.pi * I * (τ : ℂ)) = qh⁻¹ := by
    dsimp [qh]; rw [← Complex.exp_neg]; congr 1; ring
  have hqh_sq : qh ^ 2 = q := by
    dsimp [qh, q]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have huH_shift : uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)) = qh * uHalf ω₁ z := by
    rw [uHalf_add, mul_comm]
    congr 1
    unfold uHalf
    dsimp [qh]
    congr 1
    field_simp [hω₁_ne]
  have hu_shift : uParam ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)) = q * uParam ω₁ z := by
    rw [← uHalf_sq, huH_shift, mul_pow, hqh_sq, uHalf_sq]
  set uh := uHalf ω₁ z
  set u := uParam ω₁ z
  have huh_ne : uh ≠ 0 := uHalf_ne_zero ω₁ z
  have huh_sq : uh ^ 2 = u := uHalf_sq ω₁ z
  have hu_ne : u ≠ 0 := uParam_ne_zero ω₁ z
  -- Algebraic identity at finite truncation `N + 1`:
  have hpartial : ∀ N : ℕ,
      thetaSymPartial (N + 1) ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)) =
        -qh⁻¹ * u⁻¹ * thetaSymPartial N ω₁ q z *
          (1 - q ^ (N + 1) * (q * u)) * (1 - q ^ (N + 1) * u) := by
    intro N
    unfold thetaSymPartial thetaProdPartial
    have hprod_split :
        (∏ n ∈ Finset.range (N + 1), thetaFactor ω₁ q n (z + (ω₁ : ℂ) * (τ : ℂ))) =
          (∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u)) *
            (∏ n ∈ Finset.range (N + 1), (1 - q ^ n * u⁻¹)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      unfold thetaFactor
      rw [hu_shift, mul_inv]
      have h1 : q ^ (n + 1) * (q * u) = q ^ (n + 2) * u := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
      have h2 : q ^ (n + 1) * (q⁻¹ * u⁻¹) = q ^ n * u⁻¹ := by
        have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
        calc q ^ (n + 1) * (q⁻¹ * u⁻¹) = q ^ n * (q * q⁻¹) * u⁻¹ := by rw [pow_succ]; ring
          _ = q ^ n * u⁻¹ := by rw [mul_inv_cancel₀ hq_ne]; ring
      rw [h1, h2]
    have hleft_prod :
        (1 - q * u) * (∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u)) =
          (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u)) *
            (1 - q ^ (N + 1) * u) * (1 - q ^ (N + 1) * (q * u)) := by
      have h1 := Finset.prod_range_succ' (fun k ↦ 1 - q ^ (k + 1) * u) (N + 1)
      simp only [zero_add, pow_one] at h1
      have hcomm : (1 - q * u) * (∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u)) =
          (∏ k ∈ Finset.range (N + 1), (1 - q ^ (k + 1 + 1) * u)) * (1 - q * u) := mul_comm _ _
      rw [hcomm, ← h1, Finset.prod_range_succ, Finset.prod_range_succ]
      have hrw : q ^ (N + 1 + 1) * u = q ^ (N + 1) * (q * u) := by rw [pow_succ]; ring
      rw [hrw]
    have hright_prod :
        (∏ n ∈ Finset.range (N + 1), (1 - q ^ n * u⁻¹)) =
          (1 - u⁻¹) * (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u⁻¹)) := by
      rw [Finset.prod_range_succ' (fun k ↦ 1 - q ^ k * u⁻¹) N]
      simp only [pow_zero, one_mul]
      ring
    have hlead :
        (uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)) - (uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)))⁻¹) *
          (1 - u⁻¹) =
          -qh⁻¹ * u⁻¹ * (uh - uh⁻¹) * (1 - q * u) := by
      rw [huH_shift]
      dsimp only [uh]
      rw [← hqh_sq, ← huh_sq]
      field_simp [hqh_ne, huh_ne]
      ring
    rw [hprod_split, hright_prod]
    calc (uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)) - (uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)))⁻¹) *
          ((∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u)) *
            ((1 - u⁻¹) * (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u⁻¹))))
        = ((uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)) - (uHalf ω₁ (z + (ω₁ : ℂ) * (τ : ℂ)))⁻¹) *
            (1 - u⁻¹)) *
          (∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u)) *
          (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u⁻¹)) := by ring
      _ = (-qh⁻¹ * u⁻¹ * (uh - uh⁻¹)) *
          ((1 - q * u) * (∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 2) * u))) *
          (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u⁻¹)) := by rw [hlead]; ring
      _ = -qh⁻¹ * u⁻¹ * (uh - uh⁻¹) *
          ((∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u)) *
            (∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * u⁻¹))) *
          (1 - q ^ (N + 1) * (q * u)) * (1 - q ^ (N + 1) * u) := by rw [hleft_prod]; ring
      _ = -qh⁻¹ * u⁻¹ * ((uh - uh⁻¹) * (∏ n ∈ Finset.range N, thetaFactor ω₁ q n z)) *
          (1 - q ^ (N + 1) * (q * u)) * (1 - q ^ (N + 1) * u) := by
          rw [← Finset.prod_mul_distrib]; dsimp only [thetaFactor]; ring
  -- Pass `N → ∞`:
  have ht_lhs : Tendsto (fun N : ℕ ↦ thetaSymPartial (N + 1) ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)))
      atTop (𝓝 (thetaSym ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)))) := by
    have h0 : Tendsto (fun N : ℕ ↦ thetaSymPartial N ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)))
        atTop (𝓝 (thetaSym ω₁ q (z + (ω₁ : ℂ) * (τ : ℂ)))) :=
      tendsto_const_nhds.mul (tendsto_thetaProdPartial ω₁ hq1 _)
    exact h0.comp (tendsto_add_atTop_nat 1)
  have hqpow0 : ∀ w : ℂ, Tendsto (fun N : ℕ ↦ (1 : ℂ) - q ^ (N + 1) * w) atTop (𝓝 1) := by
    intro w
    have hq0_lim : Tendsto (fun N : ℕ ↦ q ^ N) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa only [norm_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1)
    have hp : Tendsto (fun N : ℕ ↦ q ^ (N + 1)) atTop (𝓝 0) :=
      hq0_lim.comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub (hp.mul_const w)
  have ht_rhs : Tendsto
      (fun N : ℕ ↦ -qh⁻¹ * u⁻¹ * thetaSymPartial N ω₁ q z *
        (1 - q ^ (N + 1) * (q * u)) * (1 - q ^ (N + 1) * u))
      atTop (𝓝 (-qh⁻¹ * u⁻¹ * thetaSym ω₁ q z)) := by
    have h0 : Tendsto (fun N : ℕ ↦ thetaSymPartial N ω₁ q z) atTop (𝓝 (thetaSym ω₁ q z)) :=
      tendsto_const_nhds.mul (tendsto_thetaProdPartial ω₁ hq1 z)
    simpa using (((h0.const_mul (-qh⁻¹ * u⁻¹)).mul (hqpow0 (q * u))).mul (hqpow0 u))
  rw [hqh_inv]
  exact tendsto_nhds_unique (ht_lhs.congr hpartial) ht_rhs

theorem thetaProd_zero_ne_zero (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) :
    thetaProd ω₁ q 0 ≠ 0 := by
  unfold thetaProd
  simp_rw [thetaFactor_eq_one_add_thetaRem]
  refine tprod_one_add_ne_zero_of_summable (fun n ↦ ?_) (summable_norm_thetaRem ω₁ hq1 0)
  rw [← thetaFactor_eq_one_add_thetaRem]
  unfold thetaFactor
  rw [uParam_zero, inv_one, mul_one]
  have h1 : 1 - q ^ (n + 1) ≠ 0 := by
    intro h0
    have heq : q ^ (n + 1) = 1 := (sub_eq_zero.mp h0).symm
    have hn : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero n)
    rw [heq, norm_one] at hn; exact lt_irrefl 1 hn
  exact mul_ne_zero h1 h1

theorem hasDerivAt_thetaSym_zero (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) :
    HasDerivAt (thetaSym ω₁ q) (scaleLam ω₁ * thetaProd ω₁ q 0) 0 := by
  have hd_half := hasDerivAt_uHalf ω₁ 0
  have hd_inv : HasDerivAt (fun z ↦ (uHalf ω₁ z)⁻¹)
      (-(scaleLam ω₁ / 2 * uHalf ω₁ 0) / uHalf ω₁ 0 ^ 2) 0 :=
    hd_half.inv (uHalf_ne_zero ω₁ 0)
  have hd_diff : HasDerivAt (fun z ↦ uHalf ω₁ z - (uHalf ω₁ z)⁻¹)
      (scaleLam ω₁ / 2 * uHalf ω₁ 0 - -(scaleLam ω₁ / 2 * uHalf ω₁ 0) / uHalf ω₁ 0 ^ 2) 0 :=
    hd_half.sub hd_inv
  rw [uHalf_zero] at hd_diff
  have hd_P := (differentiable_thetaProd ω₁ hq1 0).hasDerivAt
  have hd_mul : HasDerivAt (thetaSym ω₁ q)
      ((scaleLam ω₁ / 2 * 1 - -(scaleLam ω₁ / 2 * 1) / 1 ^ 2) * thetaProd ω₁ q 0 +
        (uHalf ω₁ 0 - (uHalf ω₁ 0)⁻¹) * deriv (thetaProd ω₁ q) 0) 0 :=
    hd_diff.mul hd_P
  have hzero : uHalf ω₁ 0 - (uHalf ω₁ 0)⁻¹ = 0 := by simp [uHalf_zero]
  rw [hzero, zero_mul, add_zero] at hd_mul
  convert hd_mul using 1
  ring

theorem deriv_thetaSym_zero_ne_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) {q : ℂ} (hq1 : ‖q‖ < 1) :
    deriv (thetaSym ω₁ q) 0 ≠ 0 := by
  rw [(hasDerivAt_thetaSym_zero ω₁ hq1).deriv]
  exact mul_ne_zero (scaleLam_ne_zero hω₁) (thetaProd_zero_ne_zero ω₁ hq1)

/-- Exact zero-locus theorem: `thetaSym ω₁ q z = 0 ↔ z ∈ pairPeriodLattice ω₁ (ω₁ * τ)`. -/
theorem thetaSym_eq_zero_iff {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ) :
    thetaSym ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z = 0 ↔
      z ∈ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ) := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  change thetaSym ω₁ q z = 0 ↔
    z ∈ pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ))
  rw [mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) z]
  change thetaSym ω₁ q z = 0 ↔ ∃ m : ℤ, q ^ m * uParam ω₁ z = 1
  constructor
  · intro h0
    unfold thetaSym at h0
    rcases mul_eq_zero.mp h0 with hlead | hprod
    · exact ⟨0, by simp [(uHalf_sub_inv_eq_zero_iff ω₁ z).mp hlead]⟩
    · by_contra hnot
      have hfac_ne : ∀ n : ℕ, 1 + thetaRem ω₁ q n z ≠ 0 := by
        intro n hn0
        rw [← thetaFactor_eq_one_add_thetaRem] at hn0
        unfold thetaFactor at hn0
        rcases mul_eq_zero.mp hn0 with h1 | h2
        · apply hnot
          refine ⟨((n + 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast]
          exact (sub_eq_zero.mp h1).symm
        · apply hnot
          refine ⟨-((n + 1 : ℕ) : ℤ), ?_⟩
          have heq : q ^ (n + 1) * (uParam ω₁ z)⁻¹ = 1 := (sub_eq_zero.mp h2).symm
          have hu_eq : q ^ (n + 1) = uParam ω₁ z := (mul_inv_eq_one₀ (uParam_ne_zero ω₁ z)).mp heq
          rw [_root_.zpow_neg, zpow_natCast, ← hu_eq,
            inv_mul_cancel₀ (pow_ne_zero (n + 1) hq0)]
      have hne0 : thetaProd ω₁ q z ≠ 0 := by
        unfold thetaProd
        simp_rw [thetaFactor_eq_one_add_thetaRem]
        exact tprod_one_add_ne_zero_of_summable hfac_ne (summable_norm_thetaRem ω₁ hq1 z)
      exact hne0 hprod
  · rintro ⟨m, hm⟩
    unfold thetaSym
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = -((n + 1 : ℕ) : ℤ) :=
        ⟨(-m - 1).toNat, by omega⟩
      rw [hn, _root_.zpow_neg, zpow_natCast] at hm
      have hinv : q ^ (n + 1) * (uParam ω₁ z)⁻¹ = 1 := by
        have h1 : uParam ω₁ z = q ^ (n + 1) := by
          have hm' : uParam ω₁ z * (q ^ (n + 1))⁻¹ = 1 := by rw [mul_comm]; exact hm
          exact (mul_inv_eq_one₀ (pow_ne_zero (n + 1) hq0)).mp hm'
        rw [h1, mul_inv_cancel₀ (pow_ne_zero (n + 1) hq0)]
      have hfac0 : thetaFactor ω₁ q n z = 0 := by
        unfold thetaFactor; rw [hinv, sub_self, mul_zero]
      have hprod0 : thetaProd ω₁ q z = 0 := by
        have ht := tendsto_thetaProdPartial ω₁ hq1 z
        have hev0 : Tendsto (fun N : ℕ ↦ thetaProdPartial N ω₁ q z) atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
          exact (Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hfac0).symm
        exact tendsto_nhds_unique ht hev0
      rw [hprod0, mul_zero]
    · simp only [zpow_zero, one_mul] at hm
      rw [(uHalf_sub_inv_eq_zero_iff ω₁ z).mpr hm, zero_mul]
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = ((n + 1 : ℕ) : ℤ) :=
        ⟨(m - 1).toNat, by omega⟩
      rw [hn, zpow_natCast] at hm
      have hfac0 : thetaFactor ω₁ q n z = 0 := by
        unfold thetaFactor; rw [hm, sub_self, zero_mul]
      have hprod0 : thetaProd ω₁ q z = 0 := by
        have ht := tendsto_thetaProdPartial ω₁ hq1 z
        have hev0 : Tendsto (fun N : ℕ ↦ thetaProdPartial N ω₁ q z) atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
          exact (Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hfac0).symm
        exact tendsto_nhds_unique ht hev0
      rw [hprod0, mul_zero]

/-- Logarithmic derivative of `thetaSym`:
for every `z ∉ pairPeriodLattice ω₁ (ω₁ * τ)`, `logDeriv (thetaSym ω₁ q) z = -ZE ω₁ q z`. -/
theorem logDeriv_thetaSym_eq_neg_ZE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z : ℂ} (hz : z ∉ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ)) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    logDeriv (thetaSym ω₁ q) z = -ZE ω₁ q z := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  set u := uParam ω₁ z
  have hu_ne : u ≠ 0 := uParam_ne_zero ω₁ z
  have hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1 := fun m hm ↦
    hz ((mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) z).mpr ⟨m, hm⟩)
  have hu_ne1 : u ≠ 1 := by simpa using hu_not_pow 0
  have hlead_ne : uHalf ω₁ z - (uHalf ω₁ z)⁻¹ ≠ 0 :=
    fun h0 ↦ hu_ne1 ((uHalf_sub_inv_eq_zero_iff ω₁ z).mp h0)
  have hfac_ne : ∀ n : ℕ, 1 - q ^ (n + 1) * u ≠ 0 ∧ 1 - q ^ (n + 1) * u⁻¹ ≠ 0 := by
    intro n
    refine ⟨fun h1 ↦ hu_not_pow ((n + 1 : ℕ) : ℤ) (by rw [zpow_natCast]; exact (sub_eq_zero.mp h1).symm),
      fun h2 ↦ ?_⟩
    have heq : q ^ (n + 1) = u :=
      (mul_inv_eq_one₀ hu_ne).mp (sub_eq_zero.mp h2).symm
    apply hu_not_pow (-((n + 1 : ℕ) : ℤ))
    rw [_root_.zpow_neg, zpow_natCast, ← heq, inv_mul_cancel₀ (pow_ne_zero (n + 1) hq0)]
  -- Compute `logDeriv (thetaSymPartial N ω₁ q) z = -scaleLam ω₁ * tateZetaPartial N u q`:
  have hpartial_ld : ∀ N : ℕ,
      logDeriv (thetaSymPartial N ω₁ q) z = -scaleLam ω₁ * tateZetaPartial N u q := by
    intro N
    have hd_half := hasDerivAt_uHalf ω₁ z
    have hd_hinv : HasDerivAt (fun w ↦ (uHalf ω₁ w)⁻¹)
        (-(scaleLam ω₁ / 2 * uHalf ω₁ z) / uHalf ω₁ z ^ 2) z :=
      hd_half.inv (uHalf_ne_zero ω₁ z)
    have hd_lead : HasDerivAt (fun w ↦ uHalf ω₁ w - (uHalf ω₁ w)⁻¹)
        (scaleLam ω₁ / 2 * uHalf ω₁ z - -(scaleLam ω₁ / 2 * uHalf ω₁ z) / uHalf ω₁ z ^ 2) z :=
      hd_half.sub hd_hinv
    have hld_lead : logDeriv (fun w ↦ uHalf ω₁ w - (uHalf ω₁ w)⁻¹) z =
        -scaleLam ω₁ * (tateZetaKernel u + 1 / 2) := by
      rw [logDeriv_apply, hd_lead.deriv]
      unfold tateZetaKernel
      have huh_ne := uHalf_ne_zero ω₁ z
      have huh_sq : uHalf ω₁ z ^ 2 = u := uHalf_sq ω₁ z
      have hum1 : uHalf ω₁ z ^ 2 - 1 ≠ 0 := by
        rw [huh_sq]; exact sub_ne_zero.mpr hu_ne1
      have h1mu : 1 - uHalf ω₁ z ^ 2 ≠ 0 := by
        rw [huh_sq]; exact sub_ne_zero.mpr hu_ne1.symm
      have hm1u : -1 + uHalf ω₁ z ^ 2 ≠ 0 := by
        intro h0; exact hum1 (by linear_combination h0)
      rw [← huh_sq]
      field_simp [huh_ne, hlead_ne, hum1, h1mu, hm1u]
      ring
    have hd_fac : ∀ n : ℕ,
        DifferentiableAt ℂ (thetaFactor ω₁ q n) z ∧
          thetaFactor ω₁ q n z ≠ 0 ∧
          logDeriv (thetaFactor ω₁ q n) z =
            -scaleLam ω₁ * (tateZetaKernel (q ^ (n + 1) * u) -
              tateZetaKernel (q ^ (n + 1) * u⁻¹)) := by
      intro n
      have hdu := hasDerivAt_uParam ω₁ z
      have hdu_inv := hdu.inv hu_ne
      have hd1 : HasDerivAt (fun w ↦ 1 - q ^ (n + 1) * uParam ω₁ w)
          (-(q ^ (n + 1) * (scaleLam ω₁ * u))) z := by
        simpa using (hdu.const_mul (q ^ (n + 1))).const_sub (1 : ℂ)
      have hd2 : HasDerivAt (fun w ↦ 1 - q ^ (n + 1) * (uParam ω₁ w)⁻¹)
          (-(q ^ (n + 1) * (-(scaleLam ω₁ * u) / u ^ 2))) z := by
        simpa using (hdu_inv.const_mul (q ^ (n + 1))).const_sub (1 : ℂ)
      have hne1 := (hfac_ne n).1
      have hne2 := (hfac_ne n).2
      refine ⟨(hd1.mul hd2).differentiableAt, mul_ne_zero hne1 hne2, ?_⟩
      have hfun_eq : thetaFactor ω₁ q n =
          fun w ↦ (1 - q ^ (n + 1) * uParam ω₁ w) *
            (1 - q ^ (n + 1) * (uParam ω₁ w)⁻¹) := rfl
      rw [hfun_eq, logDeriv_fun_mul z hne1 hne2 hd1.differentiableAt hd2.differentiableAt,
        logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv]
      unfold tateZetaKernel
      dsimp only [u] at hne1 hne2 ⊢
      field_simp [hu_ne, hne1, hne2]
      ring
    have hprod_all : ∀ s : Finset ℕ,
        (∏ n ∈ s, thetaFactor ω₁ q n z) ≠ 0 ∧
          DifferentiableAt ℂ (fun w ↦ ∏ n ∈ s, thetaFactor ω₁ q n w) z ∧
          logDeriv (fun w ↦ ∏ n ∈ s, thetaFactor ω₁ q n w) z =
            ∑ n ∈ s, logDeriv (thetaFactor ω₁ q n) z := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact ⟨one_ne_zero, differentiableAt_const (1 : ℂ), by simp⟩
      | cons a s ha ih =>
        obtain ⟨ih_ne, ih_diff, ih_ld⟩ := ih
        simp_rw [Finset.prod_cons, Finset.sum_cons]
        refine ⟨mul_ne_zero (hd_fac a).2.1 ih_ne, (hd_fac a).1.mul ih_diff, ?_⟩
        rw [logDeriv_fun_mul z (hd_fac a).2.1 ih_ne (hd_fac a).1 ih_diff, ih_ld]
    obtain ⟨hprod_ne, hprod_diff, hprod_ld⟩ := hprod_all (Finset.range N)
    have hfun_sym : thetaSymPartial N ω₁ q =
        fun w ↦ (uHalf ω₁ w - (uHalf ω₁ w)⁻¹) *
          (∏ n ∈ Finset.range N, thetaFactor ω₁ q n w) := rfl
    rw [hfun_sym, logDeriv_fun_mul z hlead_ne hprod_ne hd_lead.differentiableAt hprod_diff,
      hld_lead, hprod_ld]
    simp_rw [(hd_fac _).2.2]
    unfold tateZetaPartial
    rw [← Finset.mul_sum]
    ring
  -- Pass `N → ∞` via `Complex.logDeriv_tendsto`:
  have hdiff_sym_N : ∀ N : ℕ, DifferentiableOn ℂ (thetaSymPartial N ω₁ q) (Metric.ball z 1) := by
    intro N
    have hd_half : Differentiable ℂ (uHalf ω₁) := fun w ↦ (hasDerivAt_uHalf ω₁ w).differentiableAt
    have hd_inv : Differentiable ℂ (fun w ↦ (uHalf ω₁ w)⁻¹) :=
      fun w ↦ (hd_half w).inv (uHalf_ne_zero ω₁ w)
    have hd_fac : ∀ n : ℕ, Differentiable ℂ (thetaFactor ω₁ q n) := by
      intro n
      have hdu : Differentiable ℂ (uParam ω₁) := fun w ↦ (hasDerivAt_uParam ω₁ w).differentiableAt
      have hdui : Differentiable ℂ (fun w ↦ (uParam ω₁ w)⁻¹) :=
        fun w ↦ (hdu w).inv (uParam_ne_zero ω₁ w)
      exact ((differentiable_const 1).sub (hdu.const_mul _)).mul
        ((differentiable_const 1).sub (hdui.const_mul _))
    have hprod_d : ∀ s : Finset ℕ, Differentiable ℂ (fun w ↦ ∏ n ∈ s, thetaFactor ω₁ q n w) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.prod_cons]
        exact (hd_fac a).mul ih
    exact ((hd_half.sub hd_inv).mul (hprod_d (Finset.range N))).differentiableOn
  have htheta_ne : thetaSym ω₁ q z ≠ 0 :=
    fun h0 ↦ hz ((thetaSym_eq_zero_iff hω₁ τ z).mp h0)
  have ht_ld := Complex.logDeriv_tendsto Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
    (tendstoUniformlyOn_thetaSymPartial ω₁ hq1 z).tendstoLocallyUniformlyOn
    (Filter.Eventually.of_forall hdiff_sym_N) htheta_ne
  have ht_zeta : Tendsto (fun N : ℕ ↦ -scaleLam ω₁ * tateZetaPartial N u q)
      atTop (𝓝 (-ZE ω₁ q z)) := by
    unfold ZE
    simpa [neg_mul] using (complex_tendsto_tateZetaPartial (u := u) hq1).const_mul (-scaleLam ω₁)
  exact tendsto_nhds_unique (ht_ld.congr hpartial_ld) ht_zeta

/-- Entire derivative-normalized symmetric Tate theta `σ_E(z) = θ_sym(z) / θ_sym'(0)` (`σ_E'(0) = 1`). -/
def sigmaE (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  thetaSym ω₁ q z / deriv (thetaSym ω₁ q) 0

theorem differentiable_sigmaE (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) :
    Differentiable ℂ (sigmaE ω₁ q) :=
  (differentiable_thetaSym ω₁ hq1).div_const _

theorem sigmaE_zero (ω₁ : ℝ) (q : ℂ) : sigmaE ω₁ q 0 = 0 := by
  simp [sigmaE, thetaSym, uHalf_zero]

theorem hasDerivAt_sigmaE_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) {q : ℂ} (hq1 : ‖q‖ < 1) :
    HasDerivAt (sigmaE ω₁ q) 1 0 := by
  have hd := (hasDerivAt_thetaSym_zero ω₁ hq1).div_const (deriv (thetaSym ω₁ q) 0)
  have hval : (scaleLam ω₁ * thetaProd ω₁ q 0) / deriv (thetaSym ω₁ q) 0 = 1 := by
    rw [← (hasDerivAt_thetaSym_zero ω₁ hq1).deriv]
    exact div_self (deriv_thetaSym_zero_ne_zero hω₁ hq1)
  rwa [hval] at hd

theorem tendsto_sigmaE_div_id_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) {q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun z : ℂ ↦ sigmaE ω₁ q z / z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  have hs := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sigmaE_zero hω₁ hq1)
  refine hs.congr fun z ↦ ?_
  simp [_root_.slope, sigmaE_zero, div_eq_inv_mul]

theorem sigmaE_neg (ω₁ : ℝ) (q z : ℂ) :
    sigmaE ω₁ q (-z) = -sigmaE ω₁ q z := by
  unfold sigmaE; rw [thetaSym_neg, neg_div]

theorem sigmaE_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (q z : ℂ) :
    sigmaE ω₁ q (z + (ω₁ : ℂ)) = -sigmaE ω₁ q z := by
  unfold sigmaE; rw [thetaSym_add_omega1 hω₁, neg_div]

theorem sigmaE_eq_zero_iff {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ) :
    sigmaE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z = 0 ↔
      z ∈ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ) := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  unfold sigmaE
  rw [div_eq_zero_iff, thetaSym_eq_zero_iff hω₁ τ z]
  exact ⟨fun h ↦ h.resolve_right (deriv_thetaSym_zero_ne_zero hω₁ hq1), Or.inl⟩

theorem logDeriv_sigmaE_eq_neg_ZE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z : ℂ} (hz : z ∉ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ)) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    logDeriv (sigmaE ω₁ q) z = -ZE ω₁ q z := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hfun : sigmaE ω₁ q = fun w ↦ (deriv (thetaSym ω₁ q) 0)⁻¹ * thetaSym ω₁ q w := by
    ext w; unfold sigmaE; rw [div_eq_inv_mul]
  rw [hfun, logDeriv_const_mul z _ (inv_ne_zero (deriv_thetaSym_zero_ne_zero hω₁ hq1))]
  exact logDeriv_thetaSym_eq_neg_ZE hω₁ τ hz

/-- For real `q_r` (`|q_r| < 1`) and `x : ℝ`, `sigmaE ω₁ q_r x` is real (`im = 0`). -/
theorem im_sigmaE_ofReal {ω₁ q_r : ℝ} (_hω₁ : 0 < ω₁) (hq_abs : |q_r| < 1) (x : ℝ) :
    (sigmaE ω₁ (q_r : ℂ) (x : ℂ)).im = 0 := by
  have hq1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq_abs
  have hconj_prod : ∀ y : ℝ,
      starRingEnd ℂ (thetaProd ω₁ (q_r : ℂ) (y : ℂ)) = thetaProd ω₁ (q_r : ℂ) (y : ℂ) := by
    intro y
    have hconj_u : starRingEnd ℂ (uParam ω₁ (y : ℂ)) = (uParam ω₁ (y : ℂ))⁻¹ := by
      unfold uParam
      rw [← Complex.exp_conj, ← Complex.exp_neg]
      congr 1; simp [map_div₀, map_ofNat]; ring
    have hconj_fac : ∀ n : ℕ,
        starRingEnd ℂ (thetaFactor ω₁ (q_r : ℂ) n (y : ℂ)) =
          thetaFactor ω₁ (q_r : ℂ) n (y : ℂ) := by
      intro n
      unfold thetaFactor
      simp only [map_mul, map_sub, map_one, map_pow, map_inv₀, Complex.conj_ofReal,
        hconj_u, inv_inv]
      ring
    have hpartial : ∀ N : ℕ,
        starRingEnd ℂ (thetaProdPartial N ω₁ (q_r : ℂ) (y : ℂ)) =
          thetaProdPartial N ω₁ (q_r : ℂ) (y : ℂ) := by
      intro N
      unfold thetaProdPartial
      rw [map_prod]
      exact Finset.prod_congr rfl fun n _ ↦ hconj_fac n
    have ht1 : Tendsto (fun N : ℕ ↦ starRingEnd ℂ (thetaProdPartial N ω₁ (q_r : ℂ) (y : ℂ)))
        atTop (𝓝 (starRingEnd ℂ (thetaProd ω₁ (q_r : ℂ) (y : ℂ)))) :=
      (Complex.continuous_conj.tendsto _).comp (tendsto_thetaProdPartial ω₁ hq1 (y : ℂ))
    have ht2 := tendsto_thetaProdPartial ω₁ hq1 (y : ℂ)
    exact tendsto_nhds_unique ht1 (ht2.congr fun N ↦ (hpartial N).symm)
  have hconj_uh : starRingEnd ℂ (uHalf ω₁ (x : ℂ)) = (uHalf ω₁ (x : ℂ))⁻¹ := by
    unfold uHalf
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1; simp [map_div₀]; ring
  have hconj_sym : starRingEnd ℂ (thetaSym ω₁ (q_r : ℂ) (x : ℂ)) =
      -thetaSym ω₁ (q_r : ℂ) (x : ℂ) := by
    unfold thetaSym
    rw [map_mul, map_sub, map_inv₀, hconj_uh, inv_inv, hconj_prod x]
    ring
  have hconj_der0 : starRingEnd ℂ (deriv (thetaSym ω₁ (q_r : ℂ)) 0) =
      -deriv (thetaSym ω₁ (q_r : ℂ)) 0 := by
    rw [(hasDerivAt_thetaSym_zero ω₁ hq1).deriv, map_mul]
    have hconj_lam : starRingEnd ℂ (scaleLam ω₁) = -scaleLam ω₁ := by
      unfold scaleLam; simp [map_div₀, map_ofNat]; ring
    have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
    rw [hconj_lam, h0, hconj_prod 0, ← h0]
    ring
  apply Complex.conj_eq_iff_im.mp
  unfold sigmaE
  rw [map_div₀, hconj_sym, hconj_der0, neg_div_neg_eq]

/-- **Doubling identity for the theta-normalized sigma (`C_doub² = 4`)**:
There exists `C_doub ∈ ℂ` with `C_doub ^ 2 = 4` (hence `‖C_doub‖ = 2` and `C_doub ^ 4 = 16`)
such that `sigmaE ω₁ q (2 * z) = C_doub * (YE ω₁ q z * sigmaE ω₁ q z ^ 4)` for every
`z ∈ ℂ` with `2 * z ∉ pairPeriodLattice ω₁ (ω₁ * τ)`. -/
theorem exists_sigmaE_two_mul {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ∃ C_doub : ℂ, C_doub ^ 2 = 4 ∧
      ∀ {z : ℂ}, 2 * z ∉ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ) →
        sigmaE ω₁ q (2 * z) = C_doub * (YE ω₁ q z * sigmaE ω₁ q z ^ 4) := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ)
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  set s_half : Set ℂ := (fun z : ℂ ↦ 2 * z) ⁻¹' Λ
  have hs_closed : IsClosed s_half :=
    (isClosed_pairPeriodLattice (ω₁ : ℂ) (Complex.ofReal_ne_zero.mpr hω₁.ne') τ).preimage (by fun_prop)
  have hs_count : s_half.Countable :=
    (countable_pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ))).preimage
      (mul_right_injective₀ (two_ne_zero : (2 : ℂ) ≠ 0))
  set U₂ : Set ℂ := s_halfᶜ
  have hU₂_open : IsOpen U₂ := hs_closed.isOpen_compl
  have hU₂_pre : IsPreconnected U₂ := ((hs_count).isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hnot_Λ_of_U₂ : ∀ {z : ℂ}, z ∈ U₂ → z ∉ Λ := by
    intro z hz hmem
    apply hz
    change 2 * z ∈ Λ
    rw [two_mul]
    exact (pairPeriodLattice _ _).add_mem hmem hmem
  let f : ℂ → ℂ := fun z ↦ sigmaE ω₁ q (2 * z)
  let g : ℂ → ℂ := fun z ↦ YE ω₁ q z * sigmaE ω₁ q z ^ 4
  have hf_diff : DifferentiableOn ℂ f U₂ :=
    ((differentiable_sigmaE ω₁ hq1).comp (by fun_prop : Differentiable ℂ fun z : ℂ ↦ 2 * z)).differentiableOn
  have hg_diff : DifferentiableOn ℂ g U₂ :=
    ((differentiableOn_YE hω₁ τ).mono fun _ hz ↦ hnot_Λ_of_U₂ hz).mul
      (((differentiable_sigmaE ω₁ hq1).pow 4).differentiableOn)
  have hf_ne : ∀ z ∈ U₂, f z ≠ 0 := fun z hz h0 ↦
    hz ((sigmaE_eq_zero_iff hω₁ τ (2 * z)).mp h0)
  have hg_ne : ∀ z ∈ U₂, g z ≠ 0 := fun z hz ↦
    mul_ne_zero (hasDerivAt_YE hω₁ τ hA hB (hnot_Λ_of_U₂ hz) hz).1
      (pow_ne_zero 4 fun h0 ↦ hnot_Λ_of_U₂ hz ((sigmaE_eq_zero_iff hω₁ τ z).mp h0))
  have hld_eq : Set.EqOn (logDeriv f) (logDeriv g) U₂ := by
    intro z hz
    have hz1 : z ∉ Λ := hnot_Λ_of_U₂ hz
    have hz2 : 2 * z ∉ Λ := hz
    have hld_f : logDeriv f z = -2 * ZE ω₁ q (2 * z) := by
      have hd_mul2 : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) * w) ((2 : ℂ) * 1) z :=
        (hasDerivAt_id' z).const_mul (2 : ℂ)
      have hcomp := logDeriv_comp (x := z) (g := fun w : ℂ ↦ (2 : ℂ) * w)
        (differentiable_sigmaE ω₁ hq1 (2 * z)) hd_mul2.differentiableAt
      have hd2 : deriv (fun w : ℂ ↦ (2 : ℂ) * w) z = 2 := by
        simpa only [mul_one] using hd_mul2.deriv
      change logDeriv ((sigmaE ω₁ q) ∘ (fun w : ℂ ↦ 2 * w)) z = _
      rw [hcomp, logDeriv_sigmaE_eq_neg_ZE hω₁ τ hz2, hd2]
      ring
    obtain ⟨hYE_ne, hdYE⟩ := hasDerivAt_YE hω₁ τ hA hB hz1 hz2
    have hsig_ne : sigmaE ω₁ q z ≠ 0 :=
      fun h0 ↦ hz1 ((sigmaE_eq_zero_iff hω₁ τ z).mp h0)
    have hds : DifferentiableAt ℂ (sigmaE ω₁ q) z := differentiable_sigmaE ω₁ hq1 z
    have hld_g : logDeriv g z = (3 * XE ω₁ q z ^ 2 + A) / YE ω₁ q z - 4 * ZE ω₁ q z := by
      have hsig4_ne : (fun w ↦ sigmaE ω₁ q w ^ 4) z ≠ 0 := pow_ne_zero 4 hsig_ne
      have hds4 : DifferentiableAt ℂ (fun w ↦ sigmaE ω₁ q w ^ 4) z := hds.pow 4
      dsimp only [g]
      rw [logDeriv_fun_mul z hYE_ne hsig4_ne hdYE.differentiableAt hds4,
        logDeriv_apply (YE ω₁ q) z, hdYE.deriv, logDeriv_fun_pow hds 4,
        logDeriv_sigmaE_eq_neg_ZE hω₁ τ hz1]
      ring
    -- Use `complex_tateZeta_tangent_slope` scaled by `scaleLam ω₁ ^ 4`:
    have hu : ∀ m : ℤ, q ^ m * uParam ω₁ z ≠ 1 := fun m hm ↦
      hz1 ((mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) z).mpr ⟨m, hm⟩)
    have hu2 : ∀ m : ℤ, q ^ m * (uParam ω₁ z * uParam ω₁ z) ≠ 1 := by
      intro m hm; apply hz2
      apply (mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) (2 * z)).mpr
      change ∃ m : ℤ, q ^ m * uParam ω₁ (2 * z) = 1
      rw [show (2 : ℂ) * z = z + z from two_mul z, uParam_add hω₁]
      exact ⟨m, hm⟩
    have htan := (complex_tateZeta_tangent_slope hq0 hq1 (uParam_ne_zero ω₁ z) hu hu2).1
    have htan_scaled : 2 * (2 * ZE ω₁ q z - ZE ω₁ q (2 * z)) * YE ω₁ q z =
        3 * XE ω₁ q z ^ 2 + A := by
      unfold ZE XE YE
      rw [show (2 : ℂ) * z = z + z from two_mul z, uParam_add hω₁, ← hA]
      linear_combination (scaleLam ω₁) ^ 4 * htan
    have hdiv : (3 * XE ω₁ q z ^ 2 + A) / YE ω₁ q z =
        2 * (2 * ZE ω₁ q z - ZE ω₁ q (2 * z)) :=
      (div_eq_iff hYE_ne).mpr htan_scaled.symm
    rw [hld_f, hld_g, hdiv]
    ring
  obtain ⟨C_doub, _, hEqOn⟩ :=
    (logDeriv_eqOn_iff hf_diff hg_diff hU₂_open hU₂_pre hg_ne hf_ne).mp hld_eq
  refine ⟨C_doub, ?_, fun {z} hz ↦ hEqOn hz⟩
  -- Pin down `C_doub ^ 2 = 4` by letting `z → 0` in `𝓝[≠] 0`:
  have hmap2 : Tendsto (fun z : ℂ ↦ (2 : ℂ) * z) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc0 : Tendsto (fun z : ℂ ↦ (2 : ℂ) * z) (𝓝 0) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun z : ℂ ↦ (2 : ℂ) * z)).tendsto 0
      exact hc0.mono_left nhdsWithin_le_nhds
    · rw [eventually_nhdsWithin_iff]
      exact Filter.Eventually.of_forall fun z hz ↦ mul_ne_zero (by norm_num) hz
  have hev_U₂ : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ U₂ :=
    hmap2.eventually (eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ)
  have hev_ne0 : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  have hlhs : Tendsto (fun z : ℂ ↦ (f z / z) ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 4) := by
    have hcomp := (tendsto_sigmaE_div_id_zero hω₁ hq1).comp hmap2
    have hmul2 : Tendsto (fun z : ℂ ↦ 2 * (sigmaE ω₁ q (2 * z) / (2 * z)))
        (𝓝[≠] (0 : ℂ)) (𝓝 2) := by
      simpa [Function.comp_def] using hcomp.const_mul (2 : ℂ)
    have hp := hmul2.pow 2
    norm_num at hp
    refine hp.congr' ?_
    filter_upwards [hev_ne0] with z hz
    dsimp [f]; field_simp [hz]
  have hrhs : Tendsto (fun z : ℂ ↦ (C_doub * g z / z) ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 (C_doub ^ 2)) := by
    have hY2 := tendsto_cube_mul_YE_sq_zero hω₁ τ hA hB
    have hs8 : Tendsto (fun z : ℂ ↦ (sigmaE ω₁ q z / z) ^ 8) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using (tendsto_sigmaE_div_id_zero hω₁ hq1).pow 8
    have hprod := (hY2.mul hs8).const_mul (C_doub ^ 2)
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev_ne0] with z hz
    dsimp [g, q]; field_simp [hz]
  have hcongr : (fun z : ℂ ↦ (C_doub * g z / z) ^ 2) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z : ℂ ↦ (f z / z) ^ 2) := by
    filter_upwards [hev_U₂] with z hz
    have he := hEqOn hz
    simp only [Pi.smul_apply, smul_eq_mul] at he
    rw [he]
  exact tendsto_nhds_unique (hrhs.congr' hcongr) hlhs

theorem norm_sigmaE_two_mul {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    {z : ℂ} (h2z : 2 * z ∉ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ)) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ‖sigmaE ω₁ q (2 * z)‖ = 2 * ‖YE ω₁ q z‖ * ‖sigmaE ω₁ q z‖ ^ 4 := by
  dsimp only
  obtain ⟨C_doub, hC2, hEq⟩ := exists_sigmaE_two_mul hω₁ τ hA hB
  have hnorm_C : ‖C_doub‖ = 2 := by
    have hsq : ‖C_doub‖ ^ 2 = 4 := by
      rw [← norm_pow, hC2]; norm_num
    nlinarith [norm_nonneg C_doub]
  rw [hEq h2z, norm_mul, norm_mul, norm_pow, hnorm_C, ← mul_assoc]

/-- **Two-variable addition identity for the theta-normalized sigma**:
For `z, w ∉ pairPeriodLattice ω₁ (ω₁ * τ)` with `z + w ∉ pairPeriodLattice ω₁ (ω₁ * τ)` and
`z - w ∉ pairPeriodLattice ω₁ (ω₁ * τ)`,
`sigmaE ω₁ q (z + w) * sigmaE ω₁ q (z - w) = -(XE ω₁ q z - XE ω₁ q w) * sigmaE ω₁ q z ^ 2 * sigmaE ω₁ q w ^ 2`. -/
theorem sigmaE_add_mul_sub {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z w : ℂ} (hz : z ∉ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ))
    (hw : w ∉ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ))
    (hzw_add : z + w ∉ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ))
    (hzw_sub : z - w ∉ (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ)) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    sigmaE ω₁ q (z + w) * sigmaE ω₁ q (z - w) =
      -(XE ω₁ q z - XE ω₁ q w) * sigmaE ω₁ q z ^ 2 * sigmaE ω₁ q w ^ 2 := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := (pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)) : Set ℂ)
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hΛ_closed : IsClosed Λ := isClosed_pairPeriodLattice (ω₁ : ℂ) (Complex.ofReal_ne_zero.mpr hω₁.ne') τ
  have hΛ_count : Λ.Countable := countable_pairPeriodLattice _ _
  set bad : Set ℂ := Λ ∪ ((fun u ↦ u + w) ⁻¹' Λ) ∪ ((fun u ↦ u - w) ⁻¹' Λ)
  have hbad_closed : IsClosed bad :=
    ((hΛ_closed.union (hΛ_closed.preimage (by fun_prop))).union
      (hΛ_closed.preimage (by fun_prop)))
  have hbad_count : bad.Countable := by
    have hc1 : ((fun u ↦ u + w) ⁻¹' Λ).Countable := by
      have hsub : (fun u ↦ u + w) ⁻¹' Λ ⊆ (fun v ↦ v - w) '' Λ := fun u hu ↦
        ⟨u + w, hu, by ring⟩
      exact (hΛ_count.image _).mono hsub
    have hc2 : ((fun u ↦ u - w) ⁻¹' Λ).Countable := by
      have hsub : (fun u ↦ u - w) ⁻¹' Λ ⊆ (fun v ↦ v + w) '' Λ := fun u hu ↦
        ⟨u - w, hu, by ring⟩
      exact (hΛ_count.image _).mono hsub
    exact (hΛ_count.union hc1).union hc2
  set U_w : Set ℂ := badᶜ
  have hUw_open : IsOpen U_w := hbad_closed.isOpen_compl
  have hUw_pre : IsPreconnected U_w := ((hbad_count).isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hmem_Uw : ∀ {u : ℂ}, u ∈ U_w ↔ u ∉ Λ ∧ u + w ∉ Λ ∧ u - w ∉ Λ := by
    intro u
    simp only [U_w, bad, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage]
    tauto
  let f : ℂ → ℂ := fun u ↦ sigmaE ω₁ q (u + w) * sigmaE ω₁ q (u - w)
  let g : ℂ → ℂ := fun u ↦ (XE ω₁ q u - XE ω₁ q w) * sigmaE ω₁ q u ^ 2 * sigmaE ω₁ q w ^ 2
  have hf_diff : DifferentiableOn ℂ f U_w :=
    (((differentiable_sigmaE ω₁ hq1).comp (by fun_prop)).mul
      ((differentiable_sigmaE ω₁ hq1).comp (by fun_prop))).differentiableOn
  have hg_diff : DifferentiableOn ℂ g U_w := by
    have hX_diff : DifferentiableOn ℂ (fun u ↦ XE ω₁ q u - XE ω₁ q w) U_w :=
      ((differentiableOn_XE hω₁ τ).mono fun u hu ↦ (hmem_Uw.mp hu).1).sub
        (differentiableOn_const _)
    exact (hX_diff.mul (((differentiable_sigmaE ω₁ hq1).pow 2).differentiableOn)).mul
      (differentiableOn_const _)
  have hsig_w_ne : sigmaE ω₁ q w ≠ 0 :=
    fun h0 ↦ hw ((sigmaE_eq_zero_iff hω₁ τ w).mp h0)
  have hXE_ne_on : ∀ u ∈ U_w, XE ω₁ q u - XE ω₁ q w ≠ 0 := by
    intro u hu h0
    obtain ⟨hu_Λ, hu_add, hu_sub⟩ := hmem_Uw.mp hu
    have hxeq : tateShortX (uParam ω₁ u) q = tateShortX (uParam ω₁ w) q := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁))
      exact sub_eq_zero.mp h0
    have hu_p : ∀ m : ℤ, q ^ m * uParam ω₁ u ≠ 1 := fun m hm ↦
      hu_Λ ((mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) u).mpr ⟨m, hm⟩)
    have hw_p : ∀ m : ℤ, q ^ m * uParam ω₁ w ≠ 1 := fun m hm ↦
      hw ((mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) w).mpr ⟨m, hm⟩)
    rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ u) (uParam_ne_zero ω₁ w)
        hu_p hw_p hxeq with ⟨m, hm⟩ | ⟨m, hm⟩
    · apply hu_sub
      apply (mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) (u - w)).mpr
      change ∃ m : ℤ, q ^ m * uParam ω₁ (u - w) = 1
      rw [uParam_sub hω₁]
      exact ⟨m, hm⟩
    · apply hu_add
      apply (mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) (u + w)).mpr
      change ∃ m : ℤ, q ^ m * uParam ω₁ (u + w) = 1
      rw [uParam_add hω₁]
      exact ⟨m, hm⟩
  have hf_ne : ∀ u ∈ U_w, f u ≠ 0 := fun u hu ↦
    mul_ne_zero
      (fun h0 ↦ (hmem_Uw.mp hu).2.1 ((sigmaE_eq_zero_iff hω₁ τ (u + w)).mp h0))
      (fun h0 ↦ (hmem_Uw.mp hu).2.2 ((sigmaE_eq_zero_iff hω₁ τ (u - w)).mp h0))
  have hg_ne : ∀ u ∈ U_w, g u ≠ 0 := fun u hu ↦
    mul_ne_zero
      (mul_ne_zero (hXE_ne_on u hu)
        (pow_ne_zero 2 fun h0 ↦ (hmem_Uw.mp hu).1 ((sigmaE_eq_zero_iff hω₁ τ u).mp h0)))
      (pow_ne_zero 2 hsig_w_ne)
  have hld_eq : Set.EqOn (logDeriv f) (logDeriv g) U_w := by
    intro u hu
    obtain ⟨hu_Λ, hu_add, hu_sub⟩ := hmem_Uw.mp hu
    have hdf1 : DifferentiableAt ℂ (fun v ↦ sigmaE ω₁ q (v + w)) u :=
      (differentiable_sigmaE ω₁ hq1 (u + w)).comp u (differentiableAt_id.add_const w)
    have hdf2 : DifferentiableAt ℂ (fun v ↦ sigmaE ω₁ q (v - w)) u :=
      (differentiable_sigmaE ω₁ hq1 (u - w)).comp u (differentiableAt_id.sub_const w)
    have hld_f : logDeriv f u = -ZE ω₁ q (u + w) - ZE ω₁ q (u - w) := by
      have hf1_ne : (fun v ↦ sigmaE ω₁ q (v + w)) u ≠ 0 :=
        fun h0 ↦ hu_add ((sigmaE_eq_zero_iff hω₁ τ (u + w)).mp h0)
      have hf2_ne : (fun v ↦ sigmaE ω₁ q (v - w)) u ≠ 0 :=
        fun h0 ↦ hu_sub ((sigmaE_eq_zero_iff hω₁ τ (u - w)).mp h0)
      dsimp only [f]
      rw [logDeriv_fun_mul u hf1_ne hf2_ne hdf1 hdf2]
      have hd_add_u : HasDerivAt (fun v : ℂ ↦ v + w) 1 u := (hasDerivAt_id' u).add_const w
      have hd_sub_u : HasDerivAt (fun v : ℂ ↦ v - w) 1 u := (hasDerivAt_id' u).sub_const w
      have hc1 := logDeriv_comp (x := u) (g := fun v : ℂ ↦ v + w)
        (differentiable_sigmaE ω₁ hq1 (u + w)) hd_add_u.differentiableAt
      have hc2 := logDeriv_comp (x := u) (g := fun v : ℂ ↦ v - w)
        (differentiable_sigmaE ω₁ hq1 (u - w)) hd_sub_u.differentiableAt
      change logDeriv ((sigmaE ω₁ q) ∘ (fun v ↦ v + w)) u +
        logDeriv ((sigmaE ω₁ q) ∘ (fun v ↦ v - w)) u = _
      rw [hc1, hc2, hd_add_u.deriv, hd_sub_u.deriv, mul_one, mul_one,
        logDeriv_sigmaE_eq_neg_ZE hω₁ τ hu_add, logDeriv_sigmaE_eq_neg_ZE hω₁ τ hu_sub]
      ring
    have hdX := ((hasDerivAt_ZE_and_XE hω₁ τ hu_Λ).2).sub_const (XE ω₁ q w)
    have hds := differentiable_sigmaE ω₁ hq1 u
    have hsig_u_ne : sigmaE ω₁ q u ≠ 0 :=
      fun h0 ↦ hu_Λ ((sigmaE_eq_zero_iff hω₁ τ u).mp h0)
    have hld_g : logDeriv g u =
        (2 * YE ω₁ q u) / (XE ω₁ q u - XE ω₁ q w) - 2 * ZE ω₁ q u := by
      have hfun_g : g = fun v ↦
          ((XE ω₁ q v - XE ω₁ q w) * sigmaE ω₁ q v ^ 2) * (sigmaE ω₁ q w ^ 2) := rfl
      have hsig_u2_ne : (fun v ↦ sigmaE ω₁ q v ^ 2) u ≠ 0 := pow_ne_zero 2 hsig_u_ne
      have hds2 : DifferentiableAt ℂ (fun v ↦ sigmaE ω₁ q v ^ 2) u := hds.pow 2
      have hdX' : DifferentiableAt ℂ (fun v ↦ XE ω₁ q v - XE ω₁ q w) u := by
        simpa only [q] using hdX.differentiableAt
      rw [hfun_g, logDeriv_mul_const u _ (pow_ne_zero 2 hsig_w_ne),
        logDeriv_fun_mul u (hXE_ne_on u hu) hsig_u2_ne hdX' hds2,
        logDeriv_apply (fun v ↦ XE ω₁ q v - XE ω₁ q w) u]
      have hdX_der : deriv (fun v ↦ XE ω₁ q v - XE ω₁ q w) u = 2 * YE ω₁ q u := by
        simpa only [q] using hdX.deriv
      rw [hdX_der, logDeriv_fun_pow hds 2, logDeriv_sigmaE_eq_neg_ZE hω₁ τ hu_Λ]
      ring
    -- Sum `complex_tateZeta_chord_slope` at `(u, w)` and `(u, -w)`:
    have hu_p : ∀ m : ℤ, q ^ m * uParam ω₁ u ≠ 1 := fun m hm ↦
      hu_Λ ((mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) u).mpr ⟨m, hm⟩)
    have hw_p : ∀ m : ℤ, q ^ m * uParam ω₁ w ≠ 1 := fun m hm ↦
      hw ((mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) w).mpr ⟨m, hm⟩)
    have hnw_Λ : -w ∉ Λ := fun hmem ↦ hw (by
        change w ∈ pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ))
        simpa using (pairPeriodLattice _ _).neg_mem hmem)
    have hnw_p : ∀ m : ℤ, q ^ m * uParam ω₁ (-w) ≠ 1 := fun m hm ↦
      hnw_Λ ((mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) (-w)).mpr ⟨m, hm⟩)
    have huw_add_p : ∀ m : ℤ, q ^ m * (uParam ω₁ u * uParam ω₁ w) ≠ 1 := by
      intro m hm; apply hu_add
      apply (mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) (u + w)).mpr
      change ∃ m : ℤ, q ^ m * uParam ω₁ (u + w) = 1
      rw [uParam_add hω₁]
      exact ⟨m, hm⟩
    have huw_sub_p : ∀ m : ℤ, q ^ m * (uParam ω₁ u * uParam ω₁ (-w)) ≠ 1 := by
      intro m hm; apply hu_sub
      apply (mem_pairPeriodLattice_iff_exp (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) (u - w)).mpr
      change ∃ m : ℤ, q ^ m * uParam ω₁ (u - w) = 1
      rw [sub_eq_add_neg, uParam_add hω₁]
      exact ⟨m, hm⟩
    have hch1 := complex_tateZeta_chord_slope hq0 hq1 (uParam_ne_zero ω₁ u)
      (uParam_ne_zero ω₁ w) hu_p hw_p huw_add_p
    have hch2 := complex_tateZeta_chord_slope hq0 hq1 (uParam_ne_zero ω₁ u)
      (uParam_ne_zero ω₁ (-w)) hu_p hnw_p huw_sub_p
    have hsum_Z : (2 * ZE ω₁ q u - ZE ω₁ q (u + w) - ZE ω₁ q (u - w)) *
        (XE ω₁ q u - XE ω₁ q w) = 2 * YE ω₁ q u := by
      have hz_neg := ZE_neg hω₁ τ hw
      have hx_neg := XE_neg ω₁ q w
      have hy_neg := YE_neg ω₁ hq1 w
      have hch1_s : (ZE ω₁ q u + ZE ω₁ q w - ZE ω₁ q (u + w)) * (XE ω₁ q u - XE ω₁ q w) =
          YE ω₁ q u - YE ω₁ q w := by
        unfold ZE XE YE
        rw [uParam_add hω₁]
        linear_combination (scaleLam ω₁) ^ 3 * hch1
      have hch2_s : (ZE ω₁ q u + ZE ω₁ q (-w) - ZE ω₁ q (u - w)) * (XE ω₁ q u - XE ω₁ q (-w)) =
          YE ω₁ q u - YE ω₁ q (-w) := by
        have hu_sub_eq : uParam ω₁ (u - w) = uParam ω₁ u * uParam ω₁ (-w) := by
          rw [sub_eq_add_neg, uParam_add hω₁]
        unfold ZE XE YE
        rw [hu_sub_eq]
        linear_combination (scaleLam ω₁) ^ 3 * hch2
      rw [hz_neg, hx_neg, hy_neg] at hch2_s
      linear_combination hch1_s + hch2_s
    have hdiv : (2 * YE ω₁ q u) / (XE ω₁ q u - XE ω₁ q w) =
        2 * ZE ω₁ q u - ZE ω₁ q (u + w) - ZE ω₁ q (u - w) :=
      (div_eq_iff (hXE_ne_on u hu)).mpr hsum_Z.symm
    rw [hld_f, hld_g, hdiv]
    ring
  obtain ⟨C_w, _, hEqOn⟩ :=
    (logDeriv_eqOn_iff hf_diff hg_diff hUw_open hUw_pre hg_ne hf_ne).mp hld_eq
  -- Pin down `C_w = -1` by letting `u → 0` in `𝓝[≠] 0`:
  have hnw_Λ : -w ∉ Λ := fun hmem ↦ hw (by
        change w ∈ pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ))
        simpa using (pairPeriodLattice _ _).neg_mem hmem)
  obtain ⟨ε₁, hε₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hΛ_closed.isOpen_compl w hw
  obtain ⟨ε₂, hε₂_pos, hball₂⟩ := Metric.isOpen_iff.mp hΛ_closed.isOpen_compl (-w) hnw_Λ
  have hev_Uw : ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), u ∈ U_w := by
    have hb : ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), u ∈ Metric.ball (0 : ℂ) (min ε₁ ε₂) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min hε₁_pos hε₂_pos))
    filter_upwards [eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ, hb] with u hu_Λ hu_b
    rw [Metric.mem_ball, dist_zero_right] at hu_b
    refine hmem_Uw.mpr ⟨hu_Λ, ?_, ?_⟩
    · apply hball₁; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact hu_b.trans_le (min_le_left _ _)
    · apply hball₂
      rw [Metric.mem_ball, dist_eq_norm, show (u - w) - (-w) = u by ring]
      exact hu_b.trans_le (min_le_right _ _)
  have hlhs : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (-sigmaE ω₁ q w ^ 2)) := by
    have hc : Continuous f :=
      ((differentiable_sigmaE ω₁ hq1).continuous.comp (by fun_prop)).mul
        ((differentiable_sigmaE ω₁ hq1).continuous.comp (by fun_prop))
    have hf0 : f 0 = -sigmaE ω₁ q w ^ 2 := by
      dsimp [f]; rw [zero_add, zero_sub, sigmaE_neg]; ring
    have ht0 : Tendsto f (𝓝 0) (𝓝 (-sigmaE ω₁ q w ^ 2)) := by
      simpa [hf0] using hc.tendsto 0
    exact ht0.mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto (fun u ↦ C_w * g u) (𝓝[≠] (0 : ℂ)) (𝓝 (C_w * sigmaE ω₁ q w ^ 2)) := by
    have hX := tendsto_sq_mul_XE_zero hω₁ hq1
    have hu0 : Tendsto (fun u : ℂ ↦ u ^ 2 * XE ω₁ q w) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hid0 : Tendsto (fun u : ℂ ↦ u) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hid0.pow 2).mul_const (XE ω₁ q w)
    have hdiff_X : Tendsto (fun u : ℂ ↦ u ^ 2 * XE ω₁ q u - u ^ 2 * XE ω₁ q w)
        (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using hX.sub hu0
    have hs2 : Tendsto (fun u : ℂ ↦ (sigmaE ω₁ q u / u) ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using (tendsto_sigmaE_div_id_zero hω₁ hq1).pow 2
    have hprod := ((hdiff_X.mul hs2).mul_const (sigmaE ω₁ q w ^ 2)).const_mul C_w
    simp only [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu_ne
    have hu_ne' : u ≠ 0 := hu_ne
    dsimp [g]; field_simp [hu_ne']
  have hcongr : (fun u ↦ C_w * g u) =ᶠ[𝓝[≠] (0 : ℂ)] f := by
    filter_upwards [hev_Uw] with u hu
    simpa only [Pi.smul_apply, smul_eq_mul] using (hEqOn hu).symm
  have hC_eq : C_w * sigmaE ω₁ q w ^ 2 = -sigmaE ω₁ q w ^ 2 :=
    tendsto_nhds_unique hrhs (hlhs.congr' hcongr.symm)
  have hCw_val : C_w = -1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hsig_w_ne)
    linear_combination hC_eq
  have hz_Uw : z ∈ U_w := hmem_Uw.mpr ⟨hz, hzw_add, hzw_sub⟩
  have hfinal := hEqOn hz_Uw
  simp only [Pi.smul_apply, smul_eq_mul, hCw_val] at hfinal
  dsimp [f, g] at hfinal
  linear_combination hfinal

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

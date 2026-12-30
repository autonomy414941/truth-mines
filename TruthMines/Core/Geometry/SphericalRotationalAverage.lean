module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Core.Geometry.TorusSpectralDual

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.Core.Verification.TrigHornerSoundness

/-!
# Dimension-Generic Spherical Bessel Kernel `Ω_d`, `O(d)` Rotational Averaging, and Planar Frames

The spherical kernel and the isotropic frame specialize the abstract dual bounds in
`TorusSpectralDual`. The even-dimensional unit-distance certificates use
`eq_sphericalOmega_add_two` to identify their explicit integer-order Bessel sums with this kernel
and `abs_sphericalOmega_sub_even_series_le` to bound the truncation error.

1. **Wallis Integrals & Cosine Moments**:
   * `wallisIntegral k = ∫ θ in 0..π, (sin θ)^k` with positivity and the partial-Wallis identity
     `∫₀^α sin^(n+2) θ dθ + sin^(n+1) α cos α / (n + 2) = ((n + 1) / (n + 2)) ∫₀^α sin^n θ dθ`.
   * `wallisCosMoment k n = ∫ θ in 0..π, (cos θ)^(2k) (sin θ)^n` and its two-step recurrence.
2. **Spherical Bessel Kernel `sphericalOmega d x`** (`d ≥ 2`, both even and odd dimensions):
   * `sphericalOmega d x = (1 / W_{d-2}) ∫₀^π cos(x cos θ) (sin θ)^(d-2) dθ`, satisfying
     `Ω_d(0) = 1`, evenness, `|Ω_d(x)| ≤ 1`, and two derivatives (`sphericalOmegaDeriv`,
     `sphericalOmegaDeriv2`).
   * Exact differential ladder and recurrences:
     - `x * Ω_{d+2}(x) = -d * Ω_d'(x)` (`d ≥ 2`),
     - `x * Ω_d'(x) = (d - 2) * (Ω_{d-2}(x) - Ω_d(x))` and `hasDerivAt_sphericalOmega_scale` (`d ≥ 4`),
     - `x^2 * Ω_{d+2}(x) = d * (d - 2) * (Ω_d(x) - Ω_{d-2}(x))` (`d ≥ 4`),
     - `Ω_d''(x) = -Ω_d(x) + ((d - 1) / d) * Ω_{d+2}(x)`, sharp global curvature bound
       `|Ω_d''(x)| ≤ 1 / d`, and the radial Bessel ODE `x Ω_d'' + (d - 1) Ω_d' + x Ω_d = 0`.
   * Exact alternating power series `sphericalOmegaSeries d M x` with remainder bound
     `|Ω_d(x) - sphericalOmegaSeries d M x| ≤ sphericalOmegaCoeff d M * x^(2M)` for all `d ≥ 2`, `M`.
3. **`O(d)` Geometry, Spherical Cap Volume, and Isotropic Rotational Averaging**:
   * Coordinate splitting `splitCoord d : Space (d + 1) → ℝ × Space d` (`MeasurePreserving`),
     Householder reflections `householderEquiv` with transitivity on `S^{d-1}`, punctured unit ball
     volume ratio, and the exact spherical-cap cone volume theorem for all `d ≥ 2`.
   * Layer-cake single-vector rotational average on `B^d \ {0}` and two-vector Gram–Schmidt planar
     frame `rot2D` on `rotDomain d ⊆ B^d × B^d`, yielding `isotropicPlanarRotationFrame d hd :
     TorusSpectralDual.PlanarRotationFrame d (Space d × Space d)`.
4. **Automatic Multi-Rung Radial Ladder Synthesis**:
   * `tsum_sphericalOmega_ladder_band` propagates band vanishing down every rung
     `Ω_d → Ω_{d-2} → ⋯ → Ω_{2 or 3}` simultaneously for even and odd `d ≥ 2`, yielding the
     dimension-generic spectral dual density bound `unitDistanceSupremeDensity_le_of_sphericalLadder`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Geometry.SphericalRotationalAverage

noncomputable section

open scoped ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology TruthMines.Core.Geometry.EuclideanPeriodization

/-! ## Section 1: Wallis Integrals and Trigonometric Moment Recurrences -/

/-- Wallis sine-power integral `W_k = ∫₀^π (sin θ)^k dθ`. -/
def wallisIntegral (k : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ k

theorem wallisIntegral_zero : wallisIntegral 0 = Real.pi := by
  unfold wallisIntegral
  simp

theorem wallisIntegral_one : wallisIntegral 1 = 2 := by
  unfold wallisIntegral
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => -Real.cos t) ((Real.sin θ) ^ 1) θ := by
    intro θ _
    simpa [pow_one] using (Real.hasDerivAt_cos θ).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun θ : ℝ => (Real.sin θ) ^ 1).intervalIntegrable _ _)]
  simp [Real.cos_pi, Real.cos_zero]
  norm_num

/-- Universal partial-Wallis reduction identity on `[0, α]`:
`∫₀^α sin^(n + 2) θ dθ + sin^(n + 1) α * cos α / (n + 2) = ((n + 1) / (n + 2)) ∫₀^α sin^n θ dθ`. -/
theorem integral_sin_pow_succ_succ_add (n : ℕ) (α : ℝ) :
    (∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ (n + 2)) +
      (Real.sin α) ^ (n + 1) * Real.cos α / ((n + 2 : ℕ) : ℝ) =
    (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * ∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ n := by
  let G : ℝ → ℝ := fun t => (Real.sin t) ^ (n + 1) * Real.cos t / ((n + 2 : ℕ) : ℝ)
  have hden : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hdG : ∀ θ ∈ Set.uIcc (0 : ℝ) α,
      HasDerivAt G
        ((((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (Real.sin θ) ^ n - (Real.sin θ) ^ (n + 2)) θ := by
    intro θ _
    have hs : HasDerivAt (fun t : ℝ => (Real.sin t) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (Real.sin θ) ^ n * Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).fun_pow (n + 1)
    have hmul := (hs.mul (Real.hasDerivAt_cos θ)).div_const ((n + 2 : ℕ) : ℝ)
    refine hmul.congr_deriv ?_
    have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hsp1 : (Real.sin θ) ^ (n + 1) = (Real.sin θ) ^ n * Real.sin θ := by rw [pow_succ]
    have hsp2 : (Real.sin θ) ^ (n + 2) = (Real.sin θ) ^ n * (Real.sin θ) ^ 2 := by
      rw [pow_add]
    have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    field_simp [hden]
    rw [hsp1, hsp2, hcast]
    calc _ = ((n + 1 : ℕ) : ℝ) * (Real.sin θ) ^ n * (Real.cos θ) ^ 2 -
            (Real.sin θ) ^ n * (Real.sin θ) ^ 2 := by ring
      _ = ((n + 1 : ℕ) : ℝ) * (Real.sin θ) ^ n * (1 - (Real.sin θ) ^ 2) -
            (Real.sin θ) ^ n * (Real.sin θ) ^ 2 := by rw [hcs]
      _ = ((n + 1 : ℕ) : ℝ) * (Real.sin θ) ^ n -
            (((n + 1 : ℕ) : ℝ) + 1) * ((Real.sin θ) ^ n * (Real.sin θ) ^ 2) := by ring
  have hi1 : IntervalIntegrable
      (fun θ : ℝ => (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (Real.sin θ) ^ n) volume 0 α :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => (Real.sin θ) ^ (n + 2)) volume 0 α :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdG (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    rw [Real.sin_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, zero_div]
  rw [hG0, sub_zero] at hftc
  dsimp only [G] at hftc
  linarith

/-- Reduction in a form that can be iterated to evaluate even powers at a variable endpoint. -/
theorem integral_sin_pow_add_two (n : ℕ) (α : ℝ) :
    (∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ (n + 2)) =
      (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ n) -
      (Real.sin α) ^ (n + 1) * Real.cos α / ((n + 2 : ℕ) : ℝ) :=
  eq_sub_of_add_eq (integral_sin_pow_succ_succ_add n α)

theorem wallisIntegral_succ_succ (n : ℕ) :
    wallisIntegral (n + 2) = (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * wallisIntegral n := by
  have h := integral_sin_pow_succ_succ_add n Real.pi
  rw [Real.sin_pi, zero_pow (Nat.succ_ne_zero n), zero_mul, zero_div, add_zero] at h
  exact h

theorem wallisIntegral_pos : ∀ k : ℕ, 0 < wallisIntegral k
  | 0 => by rw [wallisIntegral_zero]; exact Real.pi_pos
  | 1 => by rw [wallisIntegral_one]; norm_num
  | k + 2 => by
      rw [wallisIntegral_succ_succ k]
      have hk := wallisIntegral_pos k
      positivity

theorem wallisIntegral_ne_zero (k : ℕ) : wallisIntegral k ≠ 0 :=
  (wallisIntegral_pos k).ne'

/-- Even cosine-power Wallis moment `∫₀^π (cos θ)^(2k) (sin θ)^n dθ`. -/
def wallisCosMoment (k n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * k) * (Real.sin θ) ^ n

theorem wallisCosMoment_zero (n : ℕ) : wallisCosMoment 0 n = wallisIntegral n := by
  unfold wallisCosMoment wallisIntegral
  simp

theorem wallisCosMoment_succ (k n : ℕ) :
    wallisCosMoment (k + 1) n =
      (((2 * k + 1 : ℕ) : ℝ) / ((2 * k + n + 2 : ℕ) : ℝ)) * wallisCosMoment k n := by
  let H : ℝ → ℝ := fun t => (Real.cos t) ^ (2 * k + 1) * (Real.sin t) ^ (n + 1)
  have hdH : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt H
        (((2 * k + n + 2 : ℕ) : ℝ) * ((Real.cos θ) ^ (2 * (k + 1)) * (Real.sin θ) ^ n) -
          ((2 * k + 1 : ℕ) : ℝ) * ((Real.cos θ) ^ (2 * k) * (Real.sin θ) ^ n)) θ := by
    intro θ _
    have hc : HasDerivAt (fun t : ℝ => (Real.cos t) ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * k) * (-Real.sin θ)) θ := by
      simpa using (Real.hasDerivAt_cos θ).fun_pow (2 * k + 1)
    have hs : HasDerivAt (fun t : ℝ => (Real.sin t) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (Real.sin θ) ^ n * Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).fun_pow (n + 1)
    refine (hc.mul hs).congr_deriv ?_
    have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hsp1 : (Real.sin θ) ^ (n + 1) = (Real.sin θ) ^ n * Real.sin θ := by rw [pow_succ]
    have hcp1 : (Real.cos θ) ^ (2 * k + 1) = (Real.cos θ) ^ (2 * k) * Real.cos θ := by rw [pow_succ]
    have hcp2 : (Real.cos θ) ^ (2 * (k + 1)) = (Real.cos θ) ^ (2 * k) * (Real.cos θ) ^ 2 := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, pow_add]
    rw [hsp1, hcp1, hcp2]
    push_cast
    calc ((2 * (k : ℝ) + 1) * (Real.cos θ) ^ (2 * k) * -Real.sin θ) *
            ((Real.sin θ) ^ n * Real.sin θ) +
          (Real.cos θ) ^ (2 * k) * Real.cos θ *
            (((n : ℝ) + 1) * (Real.sin θ) ^ n * Real.cos θ)
      _ = -(2 * (k : ℝ) + 1) * (Real.cos θ) ^ (2 * k) * (Real.sin θ) ^ n * (Real.sin θ) ^ 2 +
            ((n : ℝ) + 1) * (Real.cos θ) ^ (2 * k) * (Real.cos θ) ^ 2 * (Real.sin θ) ^ n := by ring
      _ = -(2 * (k : ℝ) + 1) * (Real.cos θ) ^ (2 * k) * (Real.sin θ) ^ n * (1 - (Real.cos θ) ^ 2) +
            ((n : ℝ) + 1) * (Real.cos θ) ^ (2 * k) * (Real.cos θ) ^ 2 * (Real.sin θ) ^ n := by
          rw [hsc]
      _ = (2 * (k : ℝ) + (n : ℝ) + 2) * ((Real.cos θ) ^ (2 * k) * (Real.cos θ) ^ 2 * (Real.sin θ) ^ n) -
            (2 * (k : ℝ) + 1) * ((Real.cos θ) ^ (2 * k) * (Real.sin θ) ^ n) := by ring
  have hi1 : IntervalIntegrable
      (fun θ : ℝ => ((2 * k + n + 2 : ℕ) : ℝ) * ((Real.cos θ) ^ (2 * (k + 1)) * (Real.sin θ) ^ n))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ => ((2 * k + 1 : ℕ) : ℝ) * ((Real.cos θ) ^ (2 * k) * (Real.sin θ) ^ n))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  have hH0 : H 0 = 0 := by
    dsimp only [H]
    rw [Real.sin_zero, zero_pow (Nat.succ_ne_zero n), mul_zero]
  have hHpi : H Real.pi = 0 := by
    dsimp only [H]
    rw [Real.sin_pi, zero_pow (Nat.succ_ne_zero n), mul_zero]
  rw [hHpi, hH0, sub_zero] at hftc
  have hden : ((2 * k + n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold wallisCosMoment
  field_simp [hden]
  linarith

/-! ## Section 2: Dimension-Generic Spherical Bessel Kernel `sphericalOmega` -/

/-- `d`-dimensional normalized spherical Fourier kernel (`d ≥ 2`):
`Ω_d(x) = (1 / W_{d - 2}) ∫₀^π cos(x cos θ) (sin θ)^(d - 2) dθ`. -/
def sphericalOmega (d : ℕ) (x : ℝ) : ℝ :=
  (1 / wallisIntegral (d - 2)) *
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (d - 2)

/-- First derivative of `sphericalOmega d`:
`Ω_d'(x) = (1 / W_{d - 2}) ∫₀^π (-sin(x cos θ) cos θ) (sin θ)^(d - 2) dθ`. -/
def sphericalOmegaDeriv (d : ℕ) (x : ℝ) : ℝ :=
  (1 / wallisIntegral (d - 2)) *
    ∫ θ in (0 : ℝ)..Real.pi, (-Real.sin (x * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ (d - 2)

/-- Second derivative of `sphericalOmega d`:
`Ω_d''(x) = (1 / W_{d - 2}) ∫₀^π (-cos(x cos θ) cos² θ) (sin θ)^(d - 2) dθ`. -/
def sphericalOmegaDeriv2 (d : ℕ) (x : ℝ) : ℝ :=
  (1 / wallisIntegral (d - 2)) *
    ∫ θ in (0 : ℝ)..Real.pi, (-Real.cos (x * Real.cos θ) * (Real.cos θ) ^ 2) * (Real.sin θ) ^ (d - 2)

@[simp] theorem sphericalOmega_zero (d : ℕ) : sphericalOmega d 0 = 1 := by
  unfold sphericalOmega
  simp only [zero_mul, Real.cos_zero, one_mul]
  change (1 / wallisIntegral (d - 2)) * wallisIntegral (d - 2) = 1
  exact one_div_mul_cancel (wallisIntegral_ne_zero (d - 2))

theorem sphericalOmega_neg (d : ℕ) (x : ℝ) : sphericalOmega d (-x) = sphericalOmega d x := by
  unfold sphericalOmega
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [neg_mul, Real.cos_neg]

theorem abs_sphericalOmega_le_one (d : ℕ) (x : ℝ) : |sphericalOmega d x| ≤ 1 := by
  unfold sphericalOmega
  have hW := wallisIntegral_pos (d - 2)
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hW)]
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hf : IntervalIntegrable
      (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (d - 2)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun θ : ℝ => (Real.sin θ) ^ (d - 2)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h1 := intervalIntegral.abs_integral_le_integral_abs
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (d - 2)) (μ := volume) hpi
  have h2 :
      (∫ θ in (0 : ℝ)..Real.pi, |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (d - 2)|) ≤
      wallisIntegral (d - 2) := by
    unfold wallisIntegral
    refine intervalIntegral.integral_mono_on hpi hf.abs hg fun θ hθ => ?_
    have hsn : 0 ≤ (Real.sin θ) ^ (d - 2) :=
      pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) (d - 2)
    rw [abs_mul, abs_of_nonneg hsn]
    exact mul_le_of_le_one_left hsn (Real.abs_cos_le_one _)
  calc (1 / wallisIntegral (d - 2)) *
        |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (d - 2)|
    _ ≤ (1 / wallisIntegral (d - 2)) * wallisIntegral (d - 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (one_div_nonneg.mpr hW.le)
    _ = 1 := one_div_mul_cancel hW.ne'

theorem hasDerivAt_sphericalOmega (d : ℕ) (x : ℝ) :
    HasDerivAt (sphericalOmega d) (sphericalOmegaDeriv d x) x := by
  let n : ℕ := d - 2
  let F : ℝ → ℝ → ℝ := fun u θ => Real.cos (u * Real.cos θ) * (Real.sin θ) ^ n
  let F' : ℝ → ℝ → ℝ := fun u θ => (-Real.sin (u * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ n
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
    (F := F) (F' := F') (x₀ := x) (s := Set.univ) (bound := fun _ : ℝ => (1 : ℝ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun u => (by fun_prop : Continuous (F u)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F x)).intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous (F' x)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ _ u _ => by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_pow]
      have h1 : |Real.sin (u * Real.cos θ)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one _
      have h3 : |Real.sin θ| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      have h12 : |Real.sin (u * Real.cos θ)| * |Real.cos θ| ≤ 1 := by
        simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      simpa using mul_le_mul h12 h3 (pow_nonneg (abs_nonneg _) n) zero_le_one)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ u _ => by
      dsimp only [F, F']
      have hlin : HasDerivAt (fun t : ℝ => t * Real.cos θ) (Real.cos θ) u := by
        simpa using (hasDerivAt_id' u).mul_const (Real.cos θ)
      exact ((Real.hasDerivAt_cos (u * Real.cos θ)).comp u hlin).mul_const ((Real.sin θ) ^ n))
  exact hdom.2.const_mul (1 / wallisIntegral n)

theorem continuous_sphericalOmega (d : ℕ) : Continuous (sphericalOmega d) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_sphericalOmega d x).continuousAt

theorem hasDerivAt_sphericalOmegaDeriv (d : ℕ) (x : ℝ) :
    HasDerivAt (sphericalOmegaDeriv d) (sphericalOmegaDeriv2 d x) x := by
  let n : ℕ := d - 2
  let F : ℝ → ℝ → ℝ := fun u θ => (-Real.sin (u * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ n
  let F' : ℝ → ℝ → ℝ := fun u θ => (-Real.cos (u * Real.cos θ) * (Real.cos θ) ^ 2) * (Real.sin θ) ^ n
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
    (F := F) (F' := F') (x₀ := x) (s := Set.univ) (bound := fun _ : ℝ => (1 : ℝ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun u => (by fun_prop : Continuous (F u)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F x)).intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous (F' x)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ _ u _ => by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_pow, abs_pow]
      have h1 : |Real.cos (u * Real.cos θ)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |Real.cos θ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      have h3 : |Real.sin θ| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      have h12 : |Real.cos (u * Real.cos θ)| * |Real.cos θ| ^ 2 ≤ 1 := by
        simpa using mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) 2) zero_le_one
      simpa using mul_le_mul h12 h3 (pow_nonneg (abs_nonneg _) n) zero_le_one)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ u _ => by
      dsimp only [F, F']
      have hlin : HasDerivAt (fun t : ℝ => t * Real.cos θ) (Real.cos θ) u := by
        simpa using (hasDerivAt_id' u).mul_const (Real.cos θ)
      have hsin := ((Real.hasDerivAt_sin (u * Real.cos θ)).comp u hlin).neg
      have hmul := (hsin.mul_const (Real.cos θ)).mul_const ((Real.sin θ) ^ n)
      refine hmul.congr_deriv ?_
      ring)
  exact hdom.2.const_mul (1 / wallisIntegral n)

theorem continuous_sphericalOmegaDeriv (d : ℕ) : Continuous (sphericalOmegaDeriv d) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_sphericalOmegaDeriv d x).continuousAt

@[simp] theorem sphericalOmegaDeriv_zero (d : ℕ) : sphericalOmegaDeriv d 0 = 0 := by
  unfold sphericalOmegaDeriv
  simp

theorem sphericalOmegaDeriv_neg (d : ℕ) (x : ℝ) :
    sphericalOmegaDeriv d (-x) = -sphericalOmegaDeriv d x := by
  unfold sphericalOmegaDeriv
  have hcongr :
      (∫ θ in (0 : ℝ)..Real.pi,
        (-Real.sin (-x * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ (d - 2)) =
      -(∫ θ in (0 : ℝ)..Real.pi,
        (-Real.sin (x * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ (d - 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show -x * Real.cos θ = -(x * Real.cos θ) by ring, Real.sin_neg]
    ring
  rw [hcongr]
  ring

/-- Closed form of the 3D spherical kernel: `Ω₃(x) = sin x / x` (`1` at `x = 0`). -/
theorem sphericalOmega_three (x : ℝ) :
    sphericalOmega 3 x = if x = 0 then 1 else Real.sin x / x := by
  split_ifs with hx
  · subst hx; exact sphericalOmega_zero 3
  · unfold sphericalOmega
    have hW1 : wallisIntegral (3 - 2) = 2 := wallisIntegral_one
    rw [hW1]
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => -Real.sin (x * Real.cos t) / x)
          (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (3 - 2)) θ := by
      intro θ _
      have harg : HasDerivAt (fun t : ℝ => x * Real.cos t) (x * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).const_mul x
      have h1 := ((Real.hasDerivAt_sin (x * Real.cos θ)).comp θ harg).neg.div_const x
      refine h1.congr_deriv ?_
      change -(Real.cos (x * Real.cos θ) * (x * -Real.sin θ)) / x =
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 1
      rw [pow_one]
      field_simp [hx]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Real.cos_pi, Real.cos_zero, mul_neg_one, mul_one, Real.sin_neg]
    field_simp [hx]
    ring

/-- **Dimension-Shift Derivative Identity** (`d ≥ 2`): `x * Ω_{d + 2}(x) = -d * Ω_d'(x)`. -/
theorem mul_sphericalOmega_add_two {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    x * sphericalOmega (d + 2) x = -(d : ℝ) * sphericalOmegaDeriv d x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let H : ℝ → ℝ := fun t => Real.sin (x * Real.cos t) * (Real.sin t) ^ (n + 1)
  have hdH : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt H
        (((n + 1 : ℕ) : ℝ) * (Real.sin (x * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ n) -
          x * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (n + 2))) θ := by
    intro θ _
    have harg : HasDerivAt (fun t : ℝ => x * Real.cos t) (x * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul x
    have h1 := (Real.hasDerivAt_sin (x * Real.cos θ)).comp θ harg
    have h2 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (Real.sin θ) ^ n * Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).fun_pow (n + 1)
    refine (h1.mul h2).congr_deriv ?_
    have hsp1 : (Real.sin θ) ^ (n + 1) = (Real.sin θ) ^ n * Real.sin θ := by rw [pow_succ]
    have hsp2 : (Real.sin θ) ^ (n + 2) = (Real.sin θ) ^ n * (Real.sin θ) ^ 2 := by rw [pow_add]
    rw [hsp1, hsp2]
    simp only [Function.comp_apply]
    ring
  have hi1 : IntervalIntegrable
      (fun θ : ℝ => ((n + 1 : ℕ) : ℝ) * (Real.sin (x * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ n))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ => x * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (n + 2)))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  have hH0 : H 0 = 0 := by
    dsimp only [H]; rw [Real.sin_zero, zero_pow (Nat.succ_ne_zero n), mul_zero]
  have hHpi : H Real.pi = 0 := by
    dsimp only [H]; rw [Real.sin_pi, zero_pow (Nat.succ_ne_zero n), mul_zero]
  rw [hHpi, hH0, sub_zero] at hftc
  have hneg_int :
      (∫ θ in (0 : ℝ)..Real.pi, (-Real.sin (x * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ n) =
      -(∫ θ in (0 : ℝ)..Real.pi, Real.sin (x * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ n) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => by ring
  unfold sphericalOmega sphericalOmegaDeriv
  have hsub1 : n + 2 + 2 - 2 = n + 2 := by omega
  have hsub2 : n + 2 - 2 = n := by omega
  rw [hsub1, hsub2, hneg_int, wallisIntegral_succ_succ n]
  set I1 : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin (x * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ n
  set I2 : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (n + 2)
  have hWn : wallisIntegral n ≠ 0 := wallisIntegral_ne_zero n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hWn, hn1, hn2]
  linarith

/-- **Scale-Derivative Ladder Identity** (`d ≥ 4`):
`x * Ω_d'(x) = (d - 2) * (Ω_{d - 2}(x) - Ω_d(x))`. -/
theorem mul_sphericalOmegaDeriv {d : ℕ} (hd : 4 ≤ d) (x : ℝ) :
    x * sphericalOmegaDeriv d x =
      ((d - 2 : ℕ) : ℝ) * (sphericalOmega (d - 2) x - sphericalOmega d x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let H : ℝ → ℝ := fun t => Real.cos (x * Real.cos t) * ((Real.sin t) ^ (m + 1) * Real.cos t)
  have hdH : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt H
        (x * (Real.sin (x * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ (m + 2)) +
          (((m + 1 : ℕ) : ℝ) * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ m) -
            ((m + 2 : ℕ) : ℝ) * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (m + 2)))) θ := by
    intro θ _
    have harg : HasDerivAt (fun t : ℝ => x * Real.cos t) (x * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul x
    have h1 := (Real.hasDerivAt_cos (x * Real.cos θ)).comp θ harg
    have h2a : HasDerivAt (fun t : ℝ => (Real.sin t) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (Real.sin θ) ^ m * Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).fun_pow (m + 1)
    have h2 := h2a.mul (Real.hasDerivAt_cos θ)
    refine (h1.mul h2).congr_deriv ?_
    have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hsp1 : (Real.sin θ) ^ (m + 1) = (Real.sin θ) ^ m * Real.sin θ := by rw [pow_succ]
    have hsp2 : (Real.sin θ) ^ (m + 2) = (Real.sin θ) ^ m * (Real.sin θ) ^ 2 := by rw [pow_add]
    rw [hsp1, hsp2]
    push_cast
    calc -(Real.sin (x * Real.cos θ)) * (x * -Real.sin θ) *
            ((Real.sin θ) ^ m * Real.sin θ * Real.cos θ) +
          Real.cos (x * Real.cos θ) *
            (((m : ℝ) + 1) * (Real.sin θ) ^ m * Real.cos θ * Real.cos θ +
              (Real.sin θ) ^ m * Real.sin θ * -Real.sin θ)
      _ = x * (Real.sin (x * Real.cos θ) * Real.cos θ * ((Real.sin θ) ^ m * (Real.sin θ) ^ 2)) +
            Real.cos (x * Real.cos θ) * (Real.sin θ) ^ m *
              (((m : ℝ) + 1) * (Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) := by ring
      _ = x * (Real.sin (x * Real.cos θ) * Real.cos θ * ((Real.sin θ) ^ m * (Real.sin θ) ^ 2)) +
            Real.cos (x * Real.cos θ) * (Real.sin θ) ^ m *
              (((m : ℝ) + 1) * (1 - (Real.sin θ) ^ 2) - (Real.sin θ) ^ 2) := by rw [hcs]
      _ = x * (Real.sin (x * Real.cos θ) * Real.cos θ * ((Real.sin θ) ^ m * (Real.sin θ) ^ 2)) +
            (((m : ℝ) + 1) * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ m) -
              ((m : ℝ) + 2) * (Real.cos (x * Real.cos θ) * ((Real.sin θ) ^ m * (Real.sin θ) ^ 2))) := by
          ring
  have hi0 : IntervalIntegrable
      (fun θ : ℝ => x * (Real.sin (x * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ (m + 2)))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi1 : IntervalIntegrable
      (fun θ : ℝ => ((m + 1 : ℕ) : ℝ) * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ m))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ => ((m + 2 : ℕ) : ℝ) * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (m + 2)))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH (hi0.add (hi1.sub hi2))
  rw [intervalIntegral.integral_add hi0 (hi1.sub hi2), intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  have hH0 : H 0 = 0 := by
    dsimp only [H]; rw [Real.sin_zero, zero_pow (Nat.succ_ne_zero m), zero_mul, mul_zero]
  have hHpi : H Real.pi = 0 := by
    dsimp only [H]; rw [Real.sin_pi, zero_pow (Nat.succ_ne_zero m), zero_mul, mul_zero]
  rw [hHpi, hH0, sub_zero] at hftc
  have hneg_int :
      (∫ θ in (0 : ℝ)..Real.pi,
        (-Real.sin (x * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ (m + 2)) =
      -(∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (x * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ (m + 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => by ring
  unfold sphericalOmega sphericalOmegaDeriv
  have hsub1 : m + 4 - 2 = m + 2 := by omega
  have hsub2 : m + 4 - 2 - 2 = m := by omega
  rw [hsub2, hsub1, hneg_int, wallisIntegral_succ_succ m]
  set I0 : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin (x * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ (m + 2)
  set I1 : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ m
  set I2 : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (m + 2)
  have hWm : wallisIntegral m ≠ 0 := wallisIntegral_ne_zero m
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hWm, hm1, hm2]
  linarith

/-- Scale-derivative identity matching `TorusSpectralDual.tsum_scale_deriv_transfer_band` for all `d ≥ 4`. -/
theorem hasDerivAt_sphericalOmega_scale {d : ℕ} (hd : 4 ≤ d) (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun u : ℝ => sphericalOmega d (u * t))
      ((((d - 2 : ℕ) : ℝ) * (sphericalOmega (d - 2) (ρ * t) - sphericalOmega d (ρ * t))) / ρ) ρ := by
  have hlin : HasDerivAt (fun u : ℝ => u * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_sphericalOmega d (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  have hmul := mul_sphericalOmegaDeriv hd (ρ * t)
  rw [eq_div_iff hρ]
  linarith

/-- **Three-Term Algebraic Recurrence** (`d ≥ 4`):
`x^2 * Ω_{d + 2}(x) = d * (d - 2) * (Ω_d(x) - Ω_{d - 2}(x))`. -/
theorem sq_mul_sphericalOmega_add_two {d : ℕ} (hd : 4 ≤ d) (x : ℝ) :
    x ^ 2 * sphericalOmega (d + 2) x =
      (d : ℝ) * ((d - 2 : ℕ) : ℝ) * (sphericalOmega d x - sphericalOmega (d - 2) x) := by
  have h1 := mul_sphericalOmega_add_two (by omega : 2 ≤ d) x
  have h2 := mul_sphericalOmegaDeriv hd x
  calc x ^ 2 * sphericalOmega (d + 2) x
    _ = x * (x * sphericalOmega (d + 2) x) := by ring
    _ = -(d : ℝ) * (x * sphericalOmegaDeriv d x) := by rw [h1]; ring
    _ = (d : ℝ) * ((d - 2 : ℕ) : ℝ) * (sphericalOmega d x - sphericalOmega (d - 2) x) := by
        rw [h2]; ring

/-- Exact second derivative formula (`d ≥ 2`):
`Ω_d''(x) = -Ω_d(x) + ((d - 1) / d) * Ω_{d + 2}(x)`. -/
theorem sphericalOmegaDeriv2_eq {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    sphericalOmegaDeriv2 d x =
      -sphericalOmega d x + (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * sphericalOmega (d + 2) x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  unfold sphericalOmegaDeriv2 sphericalOmega
  have hsub1 : n + 2 - 2 = n := by omega
  have hsub2 : n + 2 + 2 - 2 = n + 2 := by omega
  have hsub3 : n + 2 - 1 = n + 1 := by omega
  rw [hsub1, hsub2, hsub3]
  have hsplit :
      (∫ θ in (0 : ℝ)..Real.pi, (-Real.cos (x * Real.cos θ) * (Real.cos θ) ^ 2) * (Real.sin θ) ^ n) =
      -(∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n) +
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (n + 2)) := by
    have hi1 : IntervalIntegrable
        (fun θ : ℝ => -(Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (n + 2)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hsp2 : (Real.sin θ) ^ (n + 2) = (Real.sin θ) ^ n * (Real.sin θ) ^ 2 := by rw [pow_add]
    rw [hcs, hsp2]
    ring
  rw [hsplit, wallisIntegral_succ_succ n]
  have hWn : wallisIntegral n ≠ 0 := wallisIntegral_ne_zero n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hWn, hn1, hn2]

/-- Sharp global curvature bound (`d ≥ 2`): `|Ω_d''(x)| ≤ 1 / d` (attained at `x = 0`). -/
theorem abs_sphericalOmegaDeriv2_le {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    |sphericalOmegaDeriv2 d x| ≤ 1 / (d : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  unfold sphericalOmegaDeriv2
  have hsub : n + 2 - 2 = n := by omega
  rw [hsub]
  have hWn := wallisIntegral_pos n
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hWn)]
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hf : IntervalIntegrable
      (fun θ : ℝ => (-Real.cos (x * Real.cos θ) * (Real.cos θ) ^ 2) * (Real.sin θ) ^ n)
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hg : IntervalIntegrable
      (fun θ : ℝ => (Real.cos θ) ^ 2 * (Real.sin θ) ^ n) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h1 := intervalIntegral.abs_integral_le_integral_abs
    (f := fun θ => (-Real.cos (x * Real.cos θ) * (Real.cos θ) ^ 2) * (Real.sin θ) ^ n)
    (μ := volume) hpi
  have h2 :
      (∫ θ in (0 : ℝ)..Real.pi, |(-Real.cos (x * Real.cos θ) * (Real.cos θ) ^ 2) * (Real.sin θ) ^ n|) ≤
      ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ 2 * (Real.sin θ) ^ n := by
    refine intervalIntegral.integral_mono_on hpi hf.abs hg fun θ hθ => ?_
    have hsn : 0 ≤ (Real.sin θ) ^ n := pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) n
    have hcn : 0 ≤ (Real.cos θ) ^ 2 := sq_nonneg _
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hcn, abs_of_nonneg hsn]
    calc |Real.cos (x * Real.cos θ)| * (Real.cos θ) ^ 2 * (Real.sin θ) ^ n
      _ ≤ 1 * (Real.cos θ) ^ 2 * (Real.sin θ) ^ n := by
          gcongr; exact Real.abs_cos_le_one _
      _ = (Real.cos θ) ^ 2 * (Real.sin θ) ^ n := by rw [one_mul]
  have hcos2_eval :
      (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ 2 * (Real.sin θ) ^ n) =
      (1 / ((n + 2 : ℕ) : ℝ)) * wallisIntegral n := by
    have hcm := wallisCosMoment_succ 0 n
    simp only [Nat.mul_zero, Nat.zero_add, wallisCosMoment_zero] at hcm
    have hrewrite :
        (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ 2 * (Real.sin θ) ^ n) = wallisCosMoment 1 n := by
      unfold wallisCosMoment; simp
    rw [hrewrite, hcm]
    have : 1 * (n + 2) = n + 2 := one_mul _
    congr 1
    push_cast
    ring
  calc (1 / wallisIntegral n) *
        |∫ θ in (0 : ℝ)..Real.pi, (-Real.cos (x * Real.cos θ) * (Real.cos θ) ^ 2) * (Real.sin θ) ^ n|
    _ ≤ (1 / wallisIntegral n) * ((1 / ((n + 2 : ℕ) : ℝ)) * wallisIntegral n) := by
        rw [← hcos2_eval]
        exact mul_le_mul_of_nonneg_left (h1.trans h2) (one_div_nonneg.mpr hWn.le)
    _ = 1 / ((n + 2 : ℕ) : ℝ) := by
        have hWne := hWn.ne'
        field_simp [hWne]

/-- **Radial Spherical Bessel ODE** (`d ≥ 2`): `x Ω_d''(x) + (d - 1) Ω_d'(x) + x Ω_d(x) = 0`. -/
theorem sphericalOmega_ode {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    x * sphericalOmegaDeriv2 d x + ((d - 1 : ℕ) : ℝ) * sphericalOmegaDeriv d x +
      x * sphericalOmega d x = 0 := by
  have h2 := sphericalOmegaDeriv2_eq hd x
  have hshift := mul_sphericalOmega_add_two hd x
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  rw [h2]
  calc x * (-sphericalOmega d x + (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * sphericalOmega (d + 2) x) +
        ((d - 1 : ℕ) : ℝ) * sphericalOmegaDeriv d x + x * sphericalOmega d x
    _ = (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * (x * sphericalOmega (d + 2) x) +
          ((d - 1 : ℕ) : ℝ) * sphericalOmegaDeriv d x := by ring
    _ = (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * (-(d : ℝ) * sphericalOmegaDeriv d x) +
          ((d - 1 : ℕ) : ℝ) * sphericalOmegaDeriv d x := by rw [hshift]
    _ = 0 := by field_simp [hd_ne]; ring

/-- Identify a normalized profile from the three-term recurrence, including the origin
where cancellation of the quadratic factor is unavailable. -/
theorem eq_sphericalOmega_add_two {d : ℕ} (hd : 4 ≤ d) {f : ℝ → ℝ} (h0 : f 0 = 1)
    (hsq : ∀ x, x ^ 2 * f x =
      (d : ℝ) * ((d - 2 : ℕ) : ℝ) * (sphericalOmega d x - sphericalOmega (d - 2) x)) :
    f = sphericalOmega (d + 2) := by
  funext x
  by_cases hx : x = 0
  · rw [hx, h0, sphericalOmega_zero]
  · exact mul_left_cancel₀ (pow_ne_zero 2 hx)
      ((hsq x).trans (sq_mul_sphericalOmega_add_two hd x).symm)

/-! ### Exact Alternating Power Series and Remainder Bound for `sphericalOmega` -/

/-- `k`-th unsigned power-series coefficient of `sphericalOmega d`:
`a₀ = 1`, `a_{k + 1} = a_k / ((2k + 2)(2k + d))`. -/
def sphericalOmegaCoeff (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => sphericalOmegaCoeff d k / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + d : ℕ) : ℝ))

/-- `M`-term alternating Taylor polynomial of `sphericalOmega d`. -/
def sphericalOmegaSeries (d M : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * sphericalOmegaCoeff d k * x ^ (2 * k)

theorem sphericalOmegaCoeff_eq {d : ℕ} (hd : 2 ≤ d) :
    ∀ k : ℕ,
      sphericalOmegaCoeff d k =
        wallisCosMoment k (d - 2) / (wallisIntegral (d - 2) * ((2 * k).factorial : ℝ))
  | 0 => by
      simp [sphericalOmegaCoeff, wallisCosMoment_zero, wallisIntegral_ne_zero]
  | k + 1 => by
      have ih := sphericalOmegaCoeff_eq hd k
      simp only [sphericalOmegaCoeff, ih, wallisCosMoment_succ]
      have hsub : 2 * k + (d - 2) + 2 = 2 * k + d := by omega
      have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [hsub, hfac]
      push_cast
      have hW : wallisIntegral (d - 2) ≠ 0 := wallisIntegral_ne_zero (d - 2)
      have hf : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have h2kd : (2 * (k : ℝ) + (d : ℝ)) ≠ 0 := by positivity
      field_simp [hW, hf, h2k1, h2k2, h2kd]

private def cosDerivSeq (m : ℕ) (y : ℝ) : ℝ :=
  Real.cos (y + (m : ℝ) * (Real.pi / 2))

private theorem hasDerivAt_cosDerivSeq (m : ℕ) (y : ℝ) :
    HasDerivAt (cosDerivSeq m) (cosDerivSeq (m + 1) y) y := by
  unfold cosDerivSeq
  have hlin : HasDerivAt (fun t : ℝ => t + (m : ℝ) * (Real.pi / 2)) 1 y := by
    simpa using (hasDerivAt_id' y).add_const ((m : ℝ) * (Real.pi / 2))
  have hcos := (Real.hasDerivAt_cos (y + (m : ℝ) * (Real.pi / 2))).comp y hlin
  refine hcos.congr_deriv ?_
  have harg : y + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2) =
      (y + (m : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
    push_cast; ring
  rw [harg, Real.cos_add_pi_div_two]
  ring

private theorem cosDerivSeq_two_mul_zero (k : ℕ) : cosDerivSeq (2 * k) 0 = (-1 : ℝ) ^ k := by
  unfold cosDerivSeq
  have harg : (0 : ℝ) + ((2 * k : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.cos_nat_mul_pi]

private theorem cosDerivSeq_two_mul_succ_zero (k : ℕ) : cosDerivSeq (2 * k + 1) 0 = 0 := by
  unfold cosDerivSeq
  have harg : (0 : ℝ) + ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2) =
      (k : ℝ) * Real.pi + Real.pi / 2 := by
    push_cast; ring
  rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

private theorem abs_cos_sub_evenTaylor_le (M : ℕ) (u : ℝ) :
    |Real.cos u - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
      u ^ (2 * M) / ((2 * M).factorial : ℝ) := by
  have hsum_eq :
      (∑ m ∈ Finset.range (2 * M), cosDerivSeq m 0 * u ^ m / (m.factorial : ℝ)) =
      ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    induction M with
    | zero => simp
    | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        cosDerivSeq_two_mul_succ_zero, cosDerivSeq_two_mul_zero]
      simp
  have hrem := TruthMines.Core.Verification.KernelFixedPoint.abs_taylorRem_le (2 * M) hasDerivAt_cosDerivSeq
    (x₀ := 0) (v := u) (M := 1) zero_le_one (fun x _ => Real.abs_cos_le_one _)
  unfold TruthMines.Core.Verification.KernelFixedPoint.taylorRem at hrem
  rw [zero_add, hsum_eq, one_mul] at hrem
  have hc0 : cosDerivSeq 0 u = Real.cos u := by simp [cosDerivSeq]
  have habs_pow : |u| ^ (2 * M) = u ^ (2 * M) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  rwa [hc0, habs_pow] at hrem

/-- **Universal Alternating Power Series Remainder Bound** (`d ≥ 2`, all `M : ℕ`, `x : ℝ`):
`|Ω_d(x) - ∑_{k < M} (-1)^k a_{d,k} x^(2k)| ≤ a_{d,M} x^(2M)`. -/
theorem abs_sphericalOmega_sub_series_le {d : ℕ} (hd : 2 ≤ d) (M : ℕ) (x : ℝ) :
    |sphericalOmega d x - sphericalOmegaSeries d M x| ≤
      sphericalOmegaCoeff d M * x ^ (2 * M) := by
  let n : ℕ := d - 2
  have hW_pos : 0 < wallisIntegral n := wallisIntegral_pos n
  have hseries_eq :
      sphericalOmegaSeries d M x =
        (1 / wallisIntegral n) *
          ∫ θ in (0 : ℝ)..Real.pi,
            (∑ k ∈ Finset.range M,
              (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
              (Real.sin θ) ^ n := by
    have hsum_int :
        (∫ θ in (0 : ℝ)..Real.pi,
          (∑ k ∈ Finset.range M,
            (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
            (Real.sin θ) ^ n) =
        ∑ k ∈ Finset.range M,
          ((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) * wallisCosMoment k n := by
      have hcongr :
          (∫ θ in (0 : ℝ)..Real.pi,
            (∑ k ∈ Finset.range M,
              (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
              (Real.sin θ) ^ n) =
          ∫ θ in (0 : ℝ)..Real.pi,
            ∑ k ∈ Finset.range M,
              ((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) *
                ((Real.cos θ) ^ (2 * k) * (Real.sin θ) ^ n) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow]; ring
      rw [hcongr, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul]
        rfl
      · intro k _
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [hsum_int, Finset.mul_sum]
    unfold sphericalOmegaSeries
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sphericalOmegaCoeff_eq hd k]
    dsimp only [n]
    ring
  rw [hseries_eq]
  unfold sphericalOmega
  change |(1 / wallisIntegral n) *
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n) -
      (1 / wallisIntegral n) *
        (∫ θ in (0 : ℝ)..Real.pi,
          (∑ k ∈ Finset.range M,
            (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
            (Real.sin θ) ^ n)| ≤
    sphericalOmegaCoeff d M * x ^ (2 * M)
  rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hW_pos)]
  have hf1 : IntervalIntegrable
      (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hf2 : IntervalIntegrable
      (fun θ : ℝ =>
        (∑ k ∈ Finset.range M,
          (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          (Real.sin θ) ^ n) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hf1 hf2]
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hpi
    (f := fun θ =>
      Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n -
        (∑ k ∈ Finset.range M,
          (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          (Real.sin θ) ^ n)
  have hg : IntervalIntegrable
      (fun θ : ℝ => (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ n)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 :
      (∫ θ in (0 : ℝ)..Real.pi,
        |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n -
          (∑ k ∈ Finset.range M,
            (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
            (Real.sin θ) ^ n|) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        (x ^ (2 * M) / ((2 * M).factorial : ℝ)) * ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ n) := by
    refine intervalIntegral.integral_mono_on hpi (hf1.sub hf2).abs hg fun θ hθ => ?_
    have hsn : 0 ≤ (Real.sin θ) ^ n := pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) n
    rw [← sub_mul, abs_mul, abs_of_nonneg hsn]
    calc |Real.cos (x * Real.cos θ) -
            ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)| *
          (Real.sin θ) ^ n
      _ ≤ ((x * Real.cos θ) ^ (2 * M) / ((2 * M).factorial : ℝ)) * (Real.sin θ) ^ n :=
          mul_le_mul_of_nonneg_right (abs_cos_sub_evenTaylor_le M (x * Real.cos θ)) hsn
      _ = (x ^ (2 * M) / ((2 * M).factorial : ℝ)) * ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ n) := by
          rw [mul_pow]; ring
  have h3 := h1.trans h2
  rw [intervalIntegral.integral_const_mul] at h3
  calc (1 / wallisIntegral n) *
        |∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n -
            (∑ k ∈ Finset.range M,
              (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
              (Real.sin θ) ^ n|
    _ ≤ (1 / wallisIntegral n) *
          ((x ^ (2 * M) / ((2 * M).factorial : ℝ)) * wallisCosMoment M n) :=
        mul_le_mul_of_nonneg_left h3 (one_div_nonneg.mpr hW_pos.le)
    _ = sphericalOmegaCoeff d M * x ^ (2 * M) := by
        rw [sphericalOmegaCoeff_eq hd M]
        dsimp only [n]
        ring

/-! ### Even-dimensional factorial formulas -/

/-- The coefficient of order `2 * m` in dimension `2 * n + 2`, in the factorial form
used by integer-order Bessel certificates. -/
theorem sphericalOmegaCoeff_even (n m : ℕ) :
    sphericalOmegaCoeff (2 * n + 2) m =
      (n.factorial : ℝ) / (4 ^ m * ((m.factorial : ℝ) * ((m + n).factorial : ℝ))) := by
  induction m with
  | zero =>
    simp [sphericalOmegaCoeff, Nat.factorial_ne_zero]
  | succ m ih =>
    rw [sphericalOmegaCoeff, ih, Nat.succ_add, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast
    rw [div_div]
    congr 1
    ring

theorem wallisCosMoment_even (n m : ℕ) :
    wallisCosMoment m (2 * n) =
      (wallisIntegral (2 * n) * (n.factorial : ℝ)) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + n).factorial : ℝ))) := by
  have h := sphericalOmegaCoeff_eq (by omega : 2 ≤ 2 * n + 2) m
  rw [Nat.add_sub_cancel, sphericalOmegaCoeff_even] at h
  have hfac : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [(div_eq_iff (mul_ne_zero (wallisIntegral_ne_zero _) hfac)).mp h.symm]
  ring

/-- Error bound for the factorial expansion in powers of `x² / 4`. -/
theorem abs_sphericalOmega_sub_even_series_le (n M : ℕ) (x : ℝ) :
    |sphericalOmega (2 * n + 2) x -
      ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * n.factorial * (x ^ 2 / 4) ^ m /
        ((m.factorial : ℝ) * ((m + n).factorial : ℝ))| ≤
      n.factorial * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + n).factorial : ℝ)) := by
  have h (m : ℕ) : sphericalOmegaCoeff (2 * n + 2) m * x ^ (2 * m) =
      n.factorial * (x ^ 2 / 4) ^ m / ((m.factorial : ℝ) * ((m + n).factorial : ℝ)) := by
    rw [sphericalOmegaCoeff_even, pow_mul, div_pow]
    ring
  have hs := abs_sphericalOmega_sub_series_le (by omega : 2 ≤ 2 * n + 2) M x
  unfold sphericalOmegaSeries at hs
  rw [h] at hs
  refine le_trans (le_of_eq ?_) hs
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc _ (sphericalOmegaCoeff _ _), h]
  ring

/-! ## Section 3: `O(d)` Geometry, Coordinate Splitting, and Spherical Cap Cone Volume -/

/-- First standard basis vector `e₀ = (1, 0, ..., 0) ∈ ℝ^{n + 1}`. -/
def basisFirst (n : ℕ) : Space (n + 1) :=
  EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)

/-- Second standard basis vector `e₁ = (0, 1, 0, ..., 0) ∈ ℝ^{n + 2}`. -/
def basisSecond (n : ℕ) : Space (n + 2) :=
  EuclideanSpace.single (Fin.succ (0 : Fin (n + 1))) (1 : ℝ)

@[simp] theorem basisFirst_zero (n : ℕ) : basisFirst n 0 = 1 := by
  simp [basisFirst]

@[simp] theorem basisFirst_succ (n : ℕ) (i : Fin n) : basisFirst n i.succ = 0 := by
  simp [basisFirst]

@[simp] theorem basisSecond_zero (n : ℕ) : basisSecond n 0 = 0 := by
  simp [basisSecond]

@[simp] theorem basisSecond_one (n : ℕ) : basisSecond n (Fin.succ 0) = 1 := by
  simp [basisSecond]

theorem norm_basisFirst (n : ℕ) : ‖basisFirst n‖ = 1 := by
  simp [basisFirst, PiLp.norm_single]

theorem norm_basisSecond (n : ℕ) : ‖basisSecond n‖ = 1 := by
  simp [basisSecond, PiLp.norm_single]

theorem inner_basisFirst (n : ℕ) (y : Space (n + 1)) : inner ℝ (basisFirst n) y = y 0 := by
  simp [basisFirst, EuclideanSpace.inner_single_left]

theorem abs_coord_le_norm {d : ℕ} (h : Space d) (i : Fin d) : |h i| ≤ ‖h‖ := by
  have hle : (h i) ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (h i) ^ 2 = ‖h i‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖h j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg h, sq_abs (h i), abs_nonneg (h i)]

/-- Split `y ∈ ℝ^{d + 1}` into `(y₀, (y₁, ..., y_d)) ∈ ℝ × ℝ^d`. -/
def splitCoord (d : ℕ) (y : Space (d + 1)) : ℝ × Space d :=
  (y 0, WithLp.toLp 2 (fun i : Fin d => y i.succ))

theorem norm_sq_splitCoord (d : ℕ) (y : Space (d + 1)) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitCoord d y).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [splitCoord, Real.norm_eq_abs, sq_abs]

theorem continuous_splitCoord (d : ℕ) : Continuous (splitCoord d) := by
  refine Continuous.prodMk (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) 0) ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi fun i => ?_)
  exact PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) i.succ

theorem volume_preserving_splitCoord (d : ℕ) :
    MeasurePreserving (splitCoord d) (volume : Measure (Space (d + 1)))
      ((volume : Measure ℝ).prod (volume : Measure (Space d))) := by
  let mp1 := PiLp.volume_preserving_ofLp (Fin (d + 1))
  let mp2 := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  let mp3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin d))
  have hcomp := mp3.comp (mp2.comp mp1)
  have hfun : (Prod.map id (WithLp.toLp 2) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0 ∘ WithLp.ofLp) = splitCoord d := by
    funext y
    ext
    · rfl
    · rfl
  rwa [hfun] at hcomp

/-! ### Householder Reflections and `O(d)` Transitivity on `S^{d - 1}` -/

/-- Householder reflection linear map across `w⊥` in `ℝ^d`. -/
def householderLinearMap {d : ℕ} (w : Space d) : Space d →ₗ[ℝ] Space d where
  toFun v := v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w
  map_add' u v := by
    rw [inner_add_right, mul_add, add_div, add_smul]
    abel
  map_smul' c v := by
    rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

theorem householderLinearMap_apply {d : ℕ} (w v : Space d) :
    householderLinearMap w v = v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w := rfl

theorem householder_norm {d : ℕ} (w : Space d) (hw : w ≠ 0) (v : Space d) :
    ‖householderLinearMap w v‖ = ‖v‖ := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hsq : ‖householderLinearMap w v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [householderLinearMap_apply, norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm v w]
    field_simp [hw2]
    ring
  nlinarith [norm_nonneg (householderLinearMap w v), norm_nonneg v]

theorem householder_involutive {d : ℕ} (w : Space d) (hw : w ≠ 0) :
    Function.Involutive (householderLinearMap w) := by
  intro v
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [householderLinearMap_apply, householderLinearMap_apply, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq]
  have hcoeff : 2 * (inner ℝ w v - 2 * inner ℝ w v / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
      -(2 * inner ℝ w v / ‖w‖ ^ 2) := by
    field_simp [hw2]
    ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Householder orthogonal reflection `Space d ≃ₗᵢ[ℝ] Space d` across `w⊥` (`w ≠ 0`). -/
def householderEquiv {d : ℕ} (w : Space d) (hw : w ≠ 0) : Space d ≃ₗᵢ[ℝ] Space d :=
  { LinearEquiv.ofInvolutive (householderLinearMap w) (householder_involutive w hw) with
    norm_map' := householder_norm w hw }

/-- `O(d)` acts transitively on the unit sphere `S^{d - 1}` via a single Householder reflection. -/
theorem exists_linearIsometryEquiv_unit_to_unit {d : ℕ} {a b : Space d}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Space d ≃ₗᵢ[ℝ] Space d, U a = b := by
  by_cases h : a = b
  · exact ⟨LinearIsometryEquiv.refl ℝ (Space d), h⟩
  · let w : Space d := a - b
    have hw : w ≠ 0 := sub_ne_zero.mpr h
    refine ⟨householderEquiv w hw, ?_⟩
    change householderLinearMap w a = b
    rw [householderLinearMap_apply]
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - inner ℝ b a) := by
      dsimp only [w]
      rw [norm_sub_sq_real, ha, hb, real_inner_comm a b]
      ring
    have hwa : 2 * inner ℝ w a = ‖w‖ ^ 2 := by
      rw [hw_sq]
      dsimp only [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, ha]
      ring
    have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [hwa, div_self hw2_ne, one_smul]
    dsimp only [w]
    abel

/-! ### Punctured Unit Ball Volume Ratio and Spherical Cap Cone Volume -/

/-- Punctured closed unit ball `B^d \ {0}` in `ℝ^d`. -/
def puncturedUnitBall (d : ℕ) : Set (Space d) :=
  Metric.closedBall 0 1 \ {0}

theorem measurableSet_puncturedUnitBall (d : ℕ) : MeasurableSet (puncturedUnitBall d) :=
  measurableSet_closedBall.diff (measurableSet_singleton 0)

private theorem volume_singleton_zero_space (n : ℕ) :
    volume ({0} : Set (Space (n + 1))) = 0 := by
  have : Nontrivial (Space (n + 1)) := ⟨⟨0, basisFirst n, fun h => by
    have h0 := congr_arg (fun v : Space (n + 1) => v 0) h
    simp at h0⟩⟩
  exact measure_singleton (0 : Space (n + 1))

theorem volume_puncturedUnitBall_eq {d : ℕ} (hd : 1 ≤ d) :
    volume (puncturedUnitBall d) = volume (Metric.closedBall (0 : Space d) 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact measure_sdiff_null (volume_singleton_zero_space n)

theorem volume_puncturedUnitBall_lt_top (d : ℕ) : volume (puncturedUnitBall d) < ⊤ :=
  (measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top

theorem volume_puncturedUnitBall_toReal_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (volume (puncturedUnitBall d)).toReal := by
  rw [volume_puncturedUnitBall_eq hd]
  have hpos : 0 < volume (Metric.closedBall (0 : Space d) 1) :=
    (Metric.measure_ball_pos volume (0 : Space d) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne

private theorem volume_sphere_space (n : ℕ) (r : ℝ) :
    volume (Metric.sphere (0 : Space (n + 1)) r) = 0 := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [Metric.sphere_eq_empty_of_neg hr_neg, measure_empty]
  · simp [volume_singleton_zero_space n]
  · have hsub : Metric.sphere (0 : Space (n + 1)) r =
        Metric.closedBall (0 : Space (n + 1)) r \ Metric.ball (0 : Space (n + 1)) r := by
      ext z
      rw [Metric.mem_sphere, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
    rw [hsub, measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne,
      Measure.addHaar_closedBall volume (0 : Space (n + 1)) hr_pos.le,
      Measure.addHaar_ball_of_pos volume (0 : Space (n + 1)) hr_pos, tsub_self]

private theorem lintegral_Icc_indicator_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nn : ∀ t ∈ Set.Icc a b, 0 ≤ f t) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((Set.Icc a b).indicator f t)) =
      ENNReal.ofReal (∫ t in a..b, f t) := by
  let g : ℝ → ℝ := (Set.Icc a b).indicator f
  have hg_nn : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall fun t => by
    dsimp only [g]
    by_cases ht : t ∈ Set.Icc a b
    · rw [Set.indicator_of_mem ht]; exact hf_nn t ht
    · simp [ht]
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf_cont.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  congr 1
  dsimp only [g]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Universal unit-ball volume ratio: `vol(B^{n + 2}) = W_{n + 2} * vol(B^{n + 1})`. -/
theorem volume_closedBall_succ_succ (n : ℕ) :
    volume (Metric.closedBall (0 : Space (n + 2)) 1) =
      ENNReal.ofReal (wallisIntegral (n + 2)) * volume (Metric.ball (0 : Space (n + 1)) 1) := by
  let T : Set (ℝ × Space (n + 1)) := {tz | tz.1 ^ 2 + ‖tz.2‖ ^ 2 ≤ 1}
  have hT_meas : MeasurableSet T :=
    (isClosed_le (by fun_prop : Continuous fun tz : ℝ × Space (n + 1) => tz.1 ^ 2 + ‖tz.2‖ ^ 2)
      continuous_const).measurableSet
  have hpre : splitCoord (n + 1) ⁻¹' T = Metric.closedBall (0 : Space (n + 2)) 1 := by
    ext y
    simp only [mem_preimage, T, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    have h1 : (splitCoord (n + 1) y).1 = y 0 := rfl
    rw [h1, ← norm_sq_splitCoord (n + 1) y]
    exact ⟨fun h => by nlinarith [norm_nonneg y], fun h => by nlinarith [norm_nonneg y]⟩
  rw [← hpre, (volume_preserving_splitCoord (n + 1)).measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]
  let f : ℝ → ℝ := fun t => (Real.sqrt (1 - t ^ 2)) ^ (n + 1)
  let g : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator f
  have hfiber : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' T) = ENNReal.ofReal (g t) * volume (Metric.ball (0 : Space (n + 1)) 1) := by
    intro t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have heq : Prod.mk t ⁻¹' T = Metric.closedBall (0 : Space (n + 1)) (Real.sqrt (1 - t ^ 2)) := by
        ext z
        simp only [mem_preimage, T, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro h; exact (Real.le_sqrt (norm_nonneg z) h1t).mpr (by linarith)
        · intro h
          have hz2 : ‖z‖ ^ 2 ≤ 1 - t ^ 2 := by
            have := sq_le_sq' (by linarith [norm_nonneg z, Real.sqrt_nonneg (1 - t ^ 2)]) h
            rwa [Real.sq_sqrt h1t] at this
          linarith
      rw [heq, Measure.addHaar_closedBall volume (0 : Space (n + 1)) (Real.sqrt_nonneg _)]
      have hrank : Module.finrank ℝ (Space (n + 1)) = n + 1 := by simp
      rw [hrank]
      dsimp only [g, f]
      rw [Set.indicator_of_mem ht]
    · have ht2 : 1 < t ^ 2 := by
        by_contra hle; push Not at hle
        have habs : |t| ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
        exact ht (abs_le.mp habs)
      have hempty : Prod.mk t ⁻¹' T = ∅ := by
        ext z
        simp only [mem_preimage, T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; nlinarith [sq_nonneg ‖z‖]
      dsimp only [g]
      rw [hempty, measure_empty, Set.indicator_of_notMem ht, ENNReal.ofReal_zero, zero_mul]
  simp_rw [hfiber]
  have hg_meas : Measurable (fun t => ENNReal.ofReal (g t)) :=
    ENNReal.measurable_ofReal.comp
      (((by fun_prop : Continuous f).measurable).indicator measurableSet_Icc)
  rw [lintegral_mul_const _ hg_meas]
  congr 1
  dsimp only [g]
  rw [lintegral_Icc_indicator_eq_intervalIntegral (by norm_num)
    (by fun_prop : Continuous f).continuousOn (fun t _ => pow_nonneg (Real.sqrt_nonneg _) (n + 1))]
  congr 1
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := Real.pi) (b := 0)
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (g := f)
    (fun θ _ => Real.hasDerivAt_cos θ)
    Real.continuous_sin.neg.continuousOn
    (by fun_prop : Continuous f)
  rw [Real.cos_pi, Real.cos_zero] at hsub
  rw [← hsub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  simp only [Function.comp_apply]
  unfold wallisIntegral
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have h1c : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  dsimp only [f]
  rw [h1c, Real.sqrt_sq hsin_nn, pow_succ]
  ring

/-- Universal `d`-dimensional spherical cap fraction (`d ≥ 2`):
`sphericalCapFrac d c = (∫₀^{arccos c} (sin θ)^(d - 2) dθ) / W_{d - 2}`. -/
def sphericalCapFrac (d : ℕ) (c : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.arccos c, (Real.sin θ) ^ (d - 2)) / wallisIntegral (d - 2)

/-- Angular parameterization `sphericalCapTheta n θ = (∫₀^θ (sin t)^n dt) / W_n`. -/
def sphericalCapTheta (n : ℕ) (θ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..θ, (Real.sin t) ^ n) / wallisIntegral n

theorem hasDerivAt_sphericalCapTheta (n : ℕ) (θ : ℝ) :
    HasDerivAt (sphericalCapTheta n) ((Real.sin θ) ^ n / wallisIntegral n) θ := by
  have hf : Continuous (fun t : ℝ => (Real.sin t) ^ n) := by fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 θ)
    (hf.stronglyMeasurableAtFilter volume (𝓝 θ)) hf.continuousAt
  exact hd.div_const (wallisIntegral n)

theorem sphericalCapTheta_zero (n : ℕ) : sphericalCapTheta n 0 = 0 := by
  simp [sphericalCapTheta]

theorem sphericalCapTheta_pi (n : ℕ) : sphericalCapTheta n Real.pi = 1 := by
  unfold sphericalCapTheta
  exact div_self (wallisIntegral_ne_zero n)

theorem sphericalCapTheta_eq_capFrac_cos (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    sphericalCapTheta n θ = sphericalCapFrac (n + 2) (Real.cos θ) := by
  unfold sphericalCapTheta sphericalCapFrac
  have hsub : n + 2 - 2 = n := by omega
  rw [hsub, Real.arccos_cos h0 hpi]

theorem continuous_sphericalCapFrac (d : ℕ) : Continuous (sphericalCapFrac d) := by
  have hth : Continuous (sphericalCapTheta (d - 2)) :=
    continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_sphericalCapTheta (d - 2) θ).continuousAt
  exact hth.comp Real.continuous_arccos

theorem sphericalCapFrac_nonneg (d : ℕ) {c : ℝ} : 0 ≤ sphericalCapFrac d c := by
  unfold sphericalCapFrac
  refine div_nonneg ?_ (wallisIntegral_pos (d - 2)).le
  refine intervalIntegral.integral_nonneg (Real.arccos_nonneg c) fun θ hθ => ?_
  exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (Real.arccos_le_pi c))) _

theorem sphericalCapFrac_add_neg (d : ℕ) (c : ℝ) :
    sphericalCapFrac d c + sphericalCapFrac d (-c) = 1 := by
  let n : ℕ := d - 2
  let α : ℝ := Real.arccos c
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => (Real.sin t) ^ n) Real.pi (a := α) (b := Real.pi)
  rw [sub_self] at hcomp
  have hsin_symm :
      (∫ t in α..Real.pi, (Real.sin (Real.pi - t)) ^ n) =
      ∫ t in α..Real.pi, (Real.sin t) ^ n := by
    refine intervalIntegral.integral_congr fun t _ => by rw [Real.sin_pi_sub]
  rw [hsin_symm] at hcomp
  have hsum :
      (∫ t in (0 : ℝ)..α, (Real.sin t) ^ n) +
        (∫ t in (0 : ℝ)..(Real.pi - α), (Real.sin t) ^ n) = wallisIntegral n := by
    rw [← hcomp, intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous _).intervalIntegrable 0 α)
      ((by fun_prop : Continuous _).intervalIntegrable α Real.pi)]
    rfl
  unfold sphericalCapFrac
  change (∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ n) / wallisIntegral n +
      (∫ θ in (0 : ℝ)..Real.arccos (-c), (Real.sin θ) ^ n) / wallisIntegral n = 1
  rw [Real.arccos_neg, ← add_div, hsum, div_self (wallisIntegral_ne_zero n)]

theorem sphericalCapFrac_zero (d : ℕ) : sphericalCapFrac d 0 = 1 / 2 := by
  have h := sphericalCapFrac_add_neg d 0
  rw [neg_zero] at h
  linarith

theorem sphericalCapFrac_one (d : ℕ) : sphericalCapFrac d 1 = 0 := by
  unfold sphericalCapFrac
  simp [Real.arccos_one]

/-- Positive-threshold north-pole cap volume (`0 < c < 1`) inside `puncturedUnitBall (n + 2)`. -/
private theorem volume_puncturedUnitBall_north_cap_pos (n : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    volume {y : Space (n + 2) | y ∈ puncturedUnitBall (n + 2) ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (sphericalCapFrac (n + 2) c) * volume (puncturedUnitBall (n + 2)) := by
  have hc_le1 : c ≤ 1 := hc1.le
  have hc_ge_neg1 : -1 ≤ c := by linarith
  have h1c2_pos : 0 < 1 - c ^ 2 := by nlinarith
  let κ : ℝ := Real.sqrt (1 - c ^ 2) / c
  have hκ_pos : 0 < κ := div_pos (Real.sqrt_pos.mpr h1c2_pos) hc0
  have hκ_sq : κ ^ 2 = (1 - c ^ 2) / c ^ 2 := by
    dsimp only [κ]; rw [div_pow, Real.sq_sqrt h1c2_pos.le]
  let T : Set (ℝ × Space (n + 1)) :=
    {tz | tz.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ‖tz.2‖ ≤ min (Real.sqrt (1 - tz.1 ^ 2)) (κ * tz.1)}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {tz : ℝ × Space (n + 1) | tz.1 ∈ Set.Icc (0 : ℝ) 1} :=
      measurableSet_Icc.preimage measurable_fst
    have h2 : Continuous (fun tz : ℝ × Space (n + 1) => ‖tz.2‖) :=
      continuous_norm.comp continuous_snd
    have h3 : Continuous (fun tz : ℝ × Space (n + 1) =>
        min (Real.sqrt (1 - tz.1 ^ 2)) (κ * tz.1)) := by fun_prop
    exact h1.inter (isClosed_le h2 h3).measurableSet
  have hset_eq :
      {y : Space (n + 2) | y ∈ puncturedUnitBall (n + 2) ∧ c ≤ y 0 / ‖y‖} =
      (splitCoord (n + 1) ⁻¹' T) \ {0} := by
    ext y
    simp only [puncturedUnitBall, T, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
      Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Icc]
    have hnorm := norm_sq_splitCoord (n + 1) y
    have hy0_fst : (splitCoord (n + 1) y).1 = y 0 := rfl
    set z : Space (n + 1) := (splitCoord (n + 1) y).2
    rw [hy0_fst]
    constructor
    · rintro ⟨⟨hy1, hyne⟩, hdiv⟩
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
      have hcy : c * ‖y‖ ≤ y 0 := (le_div_iff₀ hy_pos).mp hdiv
      have hy0_nn : 0 ≤ y 0 := le_trans (mul_nonneg hc0.le hy_pos.le) hcy
      have hy0_le1 : y 0 ≤ 1 := by
        have hsq1 : y 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖, hy1, norm_nonneg y]
        nlinarith
      have hz_ball : ‖z‖ ^ 2 ≤ 1 - y 0 ^ 2 := by nlinarith [hy1, norm_nonneg y]
      have hz_cone : ‖z‖ ^ 2 ≤ κ ^ 2 * y 0 ^ 2 := by
        have hcsq : c ^ 2 * (y 0 ^ 2 + ‖z‖ ^ 2) ≤ y 0 ^ 2 := by
          rw [← hnorm]
          have := mul_self_le_mul_self (mul_nonneg hc0.le hy_pos.le) hcy
          nlinarith
        rw [hκ_sq]
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
        rw [div_mul_eq_mul_div, le_div_iff₀ hc2_pos]
        linarith
      refine ⟨⟨⟨hy0_nn, hy0_le1⟩, le_min ?_ ?_⟩, hyne⟩
      · have h1y0 : 0 ≤ 1 - y 0 ^ 2 := le_trans (sq_nonneg ‖z‖) hz_ball
        exact (Real.le_sqrt (norm_nonneg z) h1y0).mpr hz_ball
      · have hkt_nn : 0 ≤ κ * y 0 := mul_nonneg hκ_pos.le hy0_nn
        have hsq' : ‖z‖ ^ 2 ≤ (κ * y 0) ^ 2 := by simpa [mul_pow] using hz_cone
        exact (sq_le_sq₀ (norm_nonneg z) hkt_nn).mp hsq'
    · rintro ⟨⟨⟨hy0_nn, hy0_le1⟩, hz_min⟩, hyne⟩
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
      have hz_b : ‖z‖ ≤ Real.sqrt (1 - y 0 ^ 2) := hz_min.trans (min_le_left _ _)
      have hz_c : ‖z‖ ≤ κ * y 0 := hz_min.trans (min_le_right _ _)
      have h1y0 : 0 ≤ 1 - y 0 ^ 2 := by
        have : y 0 ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ hy0_nn zero_le_one).mpr hy0_le1
        linarith
      have hz_b2 : ‖z‖ ^ 2 ≤ 1 - y 0 ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg z) hz_b
        rwa [← sq, ← sq, Real.sq_sqrt h1y0] at this
      have hz_c2 : ‖z‖ ^ 2 ≤ κ ^ 2 * y 0 ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg z) hz_c
        nlinarith
      have hy_le1 : ‖y‖ ≤ 1 := by
        have hy2 : ‖y‖ ^ 2 ≤ 1 := by linarith [hnorm, hz_b2]
        nlinarith [norm_nonneg y]
      refine ⟨⟨hy_le1, hyne⟩, (le_div_iff₀ hy_pos).mpr ?_⟩
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
      rw [hκ_sq, div_mul_eq_mul_div, le_div_iff₀ hc2_pos] at hz_c2
      have hcsq : (c * ‖y‖) ^ 2 ≤ y 0 ^ 2 := by
        calc (c * ‖y‖) ^ 2 = c ^ 2 * (y 0 ^ 2 + ‖z‖ ^ 2) := by rw [← hnorm]; ring
          _ ≤ y 0 ^ 2 := by linarith
      exact (sq_le_sq₀ (mul_nonneg hc0.le hy_pos.le) hy0_nn).mp hcsq
  rw [hset_eq, measure_sdiff_null (volume_singleton_zero_space (n + 1)),
    (volume_preserving_splitCoord (n + 1)).measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]
  let f : ℝ → ℝ := fun u => (min (Real.sqrt (1 - u ^ 2)) (κ * u)) ^ (n + 1)
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
  let Vsub : ENNReal := volume (Metric.ball (0 : Space (n + 1)) 1)
  have hfiber : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T) = ENNReal.ofReal (g t) * Vsub := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · let rt : ℝ := min (Real.sqrt (1 - t ^ 2)) (κ * t)
      have hrt_nn : 0 ≤ rt := le_min (Real.sqrt_nonneg _) (mul_nonneg hκ_pos.le ht.1)
      have hball : Prod.mk t ⁻¹' T = Metric.closedBall (0 : Space (n + 1)) rt := by
        ext z
        simp only [T, rt, Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
        exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
      rw [hball, Measure.addHaar_closedBall volume (0 : Space (n + 1)) hrt_nn]
      have hrank : Module.finrank ℝ (Space (n + 1)) = n + 1 := by simp
      rw [hrank]
      dsimp only [g, f, rt, Vsub]
      rw [Set.indicator_of_mem ht]
    · have hempty : Prod.mk t ⁻¹' T = ∅ := by
        ext z
        simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => ht h.1
      dsimp only [g]
      rw [hempty, measure_empty, Set.indicator_of_notMem ht, ENNReal.ofReal_zero, zero_mul]
  simp_rw [hfiber]
  have hg_meas : Measurable (fun t => ENNReal.ofReal (g t)) :=
    ENNReal.measurable_ofReal.comp
      (((by fun_prop : Continuous f).measurable).indicator measurableSet_Icc)
  rw [lintegral_mul_const _ hg_meas]
  dsimp only [g]
  rw [lintegral_Icc_indicator_eq_intervalIntegral zero_le_one
    (by fun_prop : Continuous f).continuousOn
    (fun t ht => pow_nonneg (le_min (Real.sqrt_nonneg _) (mul_nonneg hκ_pos.le ht.1)) (n + 1))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((by fun_prop : Continuous f).intervalIntegrable 0 c)
    ((by fun_prop : Continuous f).intervalIntegrable c 1)]
  let α : ℝ := Real.arccos c
  have hα0 : 0 ≤ α := Real.arccos_nonneg c
  have hαpi : α ≤ Real.pi := Real.arccos_le_pi c
  have hcosα : Real.cos α = c := Real.cos_arccos hc_ge_neg1 hc_le1
  have hsinα : Real.sin α = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  have hpiece1 : (∫ u in (0 : ℝ)..c, f u) =
      (Real.sin α) ^ (n + 1) * Real.cos α / ((n + 2 : ℕ) : ℝ) := by
    have hcongr1 : (∫ u in (0 : ℝ)..c, f u) =
        ∫ u in (0 : ℝ)..c, κ ^ (n + 1) * u ^ (n + 1) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hc0.le] at hu
      have hku_nn : 0 ≤ κ * u := mul_nonneg hκ_pos.le hu.1
      have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hc1]
      have hle : κ * u ≤ Real.sqrt (1 - u ^ 2) := by
        refine (Real.le_sqrt hku_nn h1u2).mpr ?_
        rw [mul_pow, hκ_sq]
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
        rw [div_mul_eq_mul_div, div_le_iff₀ hc2_pos]
        have hu2_le : u ^ 2 ≤ c ^ 2 := by nlinarith [hu.1, hu.2]
        nlinarith
      dsimp only [f]
      rw [min_eq_right hle, mul_pow]
    rw [hcongr1]
    have hd1 : ∀ u ∈ Set.uIcc (0 : ℝ) c,
        HasDerivAt (fun t : ℝ => κ ^ (n + 1) * (t ^ (n + 2) / ((n + 2 : ℕ) : ℝ)))
          (κ ^ (n + 1) * u ^ (n + 1)) u := by
      intro u _
      have hp := (hasDerivAt_pow (n + 2) u).div_const ((n + 2 : ℕ) : ℝ)
      refine (hp.const_mul (κ ^ (n + 1))).congr_deriv ?_
      have hden : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub]
      field_simp [hden]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [zero_pow (Nat.succ_ne_zero (n + 1)), zero_div, mul_zero, sub_zero, hcosα, hsinα]
    dsimp only [κ]
    rw [div_pow, pow_succ c (n + 1)]
    have hc_pow_ne : c ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hc0.ne'
    have hden : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hc_pow_ne, hden]
  have hpiece2 : (∫ u in c..(1 : ℝ), f u) = ∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ (n + 2) := by
    have hcongr2 : (∫ u in c..(1 : ℝ), f u) =
        ∫ u in c..(1 : ℝ), (Real.sqrt (1 - u ^ 2)) ^ (n + 1) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hc_le1] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hc0 hu.1
      have hku_nn : 0 ≤ κ * u := mul_nonneg hκ_pos.le hu_pos.le
      have hle : Real.sqrt (1 - u ^ 2) ≤ κ * u := by
        refine (Real.sqrt_le_left hku_nn).mpr ?_
        rw [mul_pow, hκ_sq]
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
        rw [div_mul_eq_mul_div, le_div_iff₀ hc2_pos]
        have hc2_le : c ^ 2 ≤ u ^ 2 := by nlinarith [hc0, hu.1]
        nlinarith
      dsimp only [f]
      rw [min_eq_left hle]
    rw [hcongr2]
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := α) (b := 0)
      (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (g := fun u => (Real.sqrt (1 - u ^ 2)) ^ (n + 1))
      (fun θ _ => Real.hasDerivAt_cos θ)
      Real.continuous_sin.neg.continuousOn
      (by fun_prop)
    rw [hcosα, Real.cos_zero] at hsub
    rw [← hsub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp only [Function.comp_apply]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hα0] at hθ
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hαpi)
    have h1cos : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1cos, Real.sqrt_sq hsin_nn, pow_succ]
    ring
  rw [hpiece1, hpiece2, add_comm, integral_sin_pow_succ_succ_add n α]
  have hcap_prod :
      (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ n) =
      sphericalCapFrac (n + 2) c * wallisIntegral (n + 2) := by
    unfold sphericalCapFrac
    have hsub : n + 2 - 2 = n := by omega
    rw [hsub, wallisIntegral_succ_succ n]
    have hWn : wallisIntegral n ≠ 0 := wallisIntegral_ne_zero n
    dsimp only [α]
    field_simp [hWn]
  rw [hcap_prod, ENNReal.ofReal_mul (sphericalCapFrac_nonneg (n + 2)), mul_assoc,
    volume_puncturedUnitBall_eq (by omega : 1 ≤ n + 2), volume_closedBall_succ_succ n]

/-- Cone surface `{y ∈ B^{n + 2} \ {0} | y₀ / ‖y‖ = c}` has measure `0` for `c ≠ 0`. -/
private theorem volume_puncturedUnitBall_cone_surface_zero (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    volume {y : Space (n + 2) | y ∈ puncturedUnitBall (n + 2) ∧ y 0 / ‖y‖ = c} = 0 := by
  by_cases hc1 : 1 < |c|
  · have hempty : {y : Space (n + 2) | y ∈ puncturedUnitBall (n + 2) ∧ y 0 / ‖y‖ = c} = ∅ := by
      ext y
      simp only [puncturedUnitBall, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hy heq
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
      have habs0 : |y 0| ≤ ‖y‖ := abs_coord_le_norm y 0
      have : |c| ≤ 1 := by
        rw [← heq, abs_div, abs_of_pos hy_pos]
        exact (div_le_one hy_pos).mpr habs0
      linarith
    rw [hempty, measure_empty]
  · push Not at hc1
    let κ : ℝ := Real.sqrt (1 - c ^ 2) / |c|
    have hκ_sq : κ ^ 2 = (1 - c ^ 2) / c ^ 2 := by
      dsimp only [κ]
      have h1c2 : 0 ≤ 1 - c ^ 2 := by
        have : |c| ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (abs_nonneg c) zero_le_one).mpr hc1
        rw [sq_abs] at this; linarith
      rw [div_pow, Real.sq_sqrt h1c2, sq_abs]
    let S : Set (ℝ × Space (n + 1)) := {tz | ‖tz.2‖ = κ * |tz.1|}
    have hS_meas : MeasurableSet S := by
      have h1 : Continuous (fun tz : ℝ × Space (n + 1) => ‖tz.2‖) := continuous_norm.comp continuous_snd
      have h2 : Continuous (fun tz : ℝ × Space (n + 1) => κ * |tz.1|) := by fun_prop
      exact (isClosed_eq h1 h2).measurableSet
    have hsub :
        {y : Space (n + 2) | y ∈ puncturedUnitBall (n + 2) ∧ y 0 / ‖y‖ = c} ⊆
        splitCoord (n + 1) ⁻¹' S := by
      rintro y ⟨⟨_, hyne⟩, heq⟩
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
      have hy0 : y 0 = c * ‖y‖ := (div_eq_iff hy_pos.ne').mp heq
      have hnorm := norm_sq_splitCoord (n + 1) y
      change ‖(splitCoord (n + 1) y).2‖ = κ * |y 0|
      have hκ_nn : 0 ≤ κ := div_nonneg (Real.sqrt_nonneg _) (abs_pos.mpr hc).le
      have hrhs_nn : 0 ≤ κ * |y 0| := mul_nonneg hκ_nn (abs_nonneg _)
      have hsq_eq : ‖(splitCoord (n + 1) y).2‖ ^ 2 = (κ * |y 0|) ^ 2 := by
        have hz2 : ‖(splitCoord (n + 1) y).2‖ ^ 2 = ‖y‖ ^ 2 - (c * ‖y‖) ^ 2 := by
          rw [← hy0]; linarith
        rw [hz2, mul_pow κ, sq_abs, hκ_sq, hy0]
        have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
        field_simp [hc2_ne]
      exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq_eq
    refine measure_mono_null hsub ?_
    rw [(volume_preserving_splitCoord (n + 1)).measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply hS_meas]
    have hfiber0 : ∀ t : ℝ, volume (Prod.mk t ⁻¹' S) = 0 := by
      intro t
      have hsph : Prod.mk t ⁻¹' S = Metric.sphere (0 : Space (n + 1)) (κ * |t|) := by
        ext z; rw [Set.mem_preimage, Metric.mem_sphere, dist_zero_right]; rfl
      rw [hsph, volume_sphere_space n]
    simp [hfiber0]

/-- **North-Pole Spherical Cap Cone Volume Theorem** in `ℝ^{n + 2}` (`c ∈ (-1, 1]`). -/
theorem volume_puncturedUnitBall_north_cap_eq (n : ℕ) {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space (n + 2) | y ∈ puncturedUnitBall (n + 2) ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (sphericalCapFrac (n + 2) c) * volume (puncturedUnitBall (n + 2)) := by
  let B : Set (Space (n + 2)) := puncturedUnitBall (n + 2)
  have hB_meas : MeasurableSet B := measurableSet_puncturedUnitBall (n + 2)
  have hVb_ne_top : volume B ≠ ⊤ := (volume_puncturedUnitBall_lt_top (n + 2)).ne
  let negIso : Space (n + 2) ≃ₗᵢ[ℝ] Space (n + 2) := LinearIsometryEquiv.neg ℝ
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hmc_pos : 0 < -c := by linarith
    have hmc_lt1 : -c < 1 := by linarith
    let A_ge : Set (Space (n + 2)) := {y | y ∈ B ∧ c ≤ y 0 / ‖y‖}
    let A_lt : Set (Space (n + 2)) := {y | y ∈ B ∧ y 0 / ‖y‖ < c}
    let B_gt : Set (Space (n + 2)) := {y | y ∈ B ∧ -c < y 0 / ‖y‖}
    let B_ge : Set (Space (n + 2)) := {y | y ∈ B ∧ -c ≤ y 0 / ‖y‖}
    let B_eq : Set (Space (n + 2)) := {y | y ∈ B ∧ y 0 / ‖y‖ = -c}
    have hmeas_div : Measurable (fun y : Space (n + 2) => y 0 / ‖y‖) :=
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).div continuous_norm.measurable
    have hA_lt_meas : MeasurableSet A_lt :=
      hB_meas.inter (measurableSet_lt hmeas_div measurable_const)
    have hB_gt_meas : MeasurableSet B_gt :=
      hB_meas.inter (measurableSet_lt measurable_const hmeas_div)
    have hunion_A : B = A_ge ∪ A_lt := by
      ext y
      simp only [A_ge, A_lt, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hy => (le_or_gt c (y 0 / ‖y‖)).imp (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩),
        fun h => h.elim And.left And.left⟩
    have hdisj_A : Disjoint A_ge A_lt := by
      rw [Set.disjoint_left]; rintro y ⟨_, h1⟩ ⟨_, h2⟩; linarith
    have hpre_neg : negIso ⁻¹' B_gt = A_lt := by
      ext y
      have hneg : negIso y = -y := rfl
      simp only [B_gt, A_lt, B, puncturedUnitBall, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_sdiff, Set.mem_singleton_iff, Metric.mem_closedBall, dist_zero_right, hneg,
        norm_neg, neg_eq_zero, PiLp.neg_apply]
      constructor <;> rintro ⟨hy, hlt⟩ <;> refine ⟨hy, ?_⟩
      · rw [neg_div] at hlt; linarith
      · rw [neg_div]; linarith
    have hvol_Alt_Bgt : volume A_lt = volume B_gt := by
      rw [← hpre_neg, negIso.measurePreserving.measure_preimage hB_gt_meas.nullMeasurableSet]
    have hB_ge_eq : B_ge = B_gt ∪ B_eq := by
      ext y
      simp only [B_ge, B_gt, B_eq, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hy, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hy, hlt⟩
        · exact Or.inr ⟨hy, heq.symm⟩
      · rintro (⟨hy, hlt⟩ | ⟨hy, heq⟩)
        · exact ⟨hy, hlt.le⟩
        · exact ⟨hy, heq.ge⟩
    have hBeq_zero : volume B_eq = 0 := volume_puncturedUnitBall_cone_surface_zero n hmc_pos.ne'
    have hvol_Bgt : volume B_gt = ENNReal.ofReal (sphericalCapFrac (n + 2) (-c)) * volume B := by
      have h1 : volume B_ge = volume B_gt := by
        rw [hB_ge_eq]
        exact le_antisymm
          ((measure_union_le B_gt B_eq).trans (by rw [hBeq_zero, add_zero]))
          (measure_mono Set.subset_union_left)
      rw [← h1]
      exact volume_puncturedUnitBall_north_cap_pos n hmc_pos hmc_lt1
    have hsum_vol : volume B =
        volume A_ge + ENNReal.ofReal (sphericalCapFrac (n + 2) (-c)) * volume B := by
      calc volume B = volume (A_ge ∪ A_lt) := by rw [← hunion_A]
        _ = volume A_ge + volume A_lt := measure_union hdisj_A hA_lt_meas
        _ = volume A_ge + volume B_gt := by rw [hvol_Alt_Bgt]
        _ = volume A_ge + ENNReal.ofReal (sphericalCapFrac (n + 2) (-c)) * volume B := by
            rw [hvol_Bgt]
    have hfin : ENNReal.ofReal (sphericalCapFrac (n + 2) (-c)) * volume B ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVb_ne_top
    have hqvol : volume B =
        ENNReal.ofReal (sphericalCapFrac (n + 2) c) * volume B +
          ENNReal.ofReal (sphericalCapFrac (n + 2) (-c)) * volume B := by
      rw [← add_mul, ← ENNReal.ofReal_add (sphericalCapFrac_nonneg (n + 2))
        (sphericalCapFrac_nonneg (n + 2)), sphericalCapFrac_add_neg, ENNReal.ofReal_one, one_mul]
    have hsum_vol' : ENNReal.ofReal (sphericalCapFrac (n + 2) c) * volume B +
        ENNReal.ofReal (sphericalCapFrac (n + 2) (-c)) * volume B =
        volume A_ge + ENNReal.ofReal (sphericalCapFrac (n + 2) (-c)) * volume B := by
      calc ENNReal.ofReal (sphericalCapFrac (n + 2) c) * volume B +
            ENNReal.ofReal (sphericalCapFrac (n + 2) (-c)) * volume B
        _ = volume B := hqvol.symm
        _ = volume A_ge + ENNReal.ofReal (sphericalCapFrac (n + 2) (-c)) * volume B := hsum_vol
    exact (ENNReal.add_left_inj hfin).mp hsum_vol'.symm
  · let A_pos : Set (Space (n + 2)) := {y | y ∈ B ∧ 0 < y 0 / ‖y‖}
    let A_neg : Set (Space (n + 2)) := {y | y ∈ B ∧ y 0 / ‖y‖ < 0}
    let A_zero : Set (Space (n + 2)) := {y | y ∈ B ∧ y 0 = 0}
    let A_ge : Set (Space (n + 2)) := {y | y ∈ B ∧ (0 : ℝ) ≤ y 0 / ‖y‖}
    have hmeas_div : Measurable (fun y : Space (n + 2) => y 0 / ‖y‖) :=
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).div continuous_norm.measurable
    have hA_pos_meas : MeasurableSet A_pos :=
      hB_meas.inter (measurableSet_lt measurable_const hmeas_div)
    have hA_neg_meas : MeasurableSet A_neg :=
      hB_meas.inter (measurableSet_lt hmeas_div measurable_const)
    have hA_zero_vol : volume A_zero = 0 := by
      let Z : Set (ℝ × Space (n + 1)) := {0} ×ˢ Set.univ
      have hZ_meas : MeasurableSet Z := (measurableSet_singleton 0).prod MeasurableSet.univ
      have hsub : A_zero ⊆ splitCoord (n + 1) ⁻¹' Z := fun _ ⟨_, hy0⟩ => ⟨hy0, trivial⟩
      refine measure_mono_null hsub ?_
      rw [(volume_preserving_splitCoord (n + 1)).measure_preimage hZ_meas.nullMeasurableSet,
        Measure.prod_prod, measure_singleton, zero_mul]
    have hA_ge_vol : volume A_ge = volume A_pos := by
      have hun : A_ge = A_pos ∪ A_zero := by
        ext y
        simp only [A_ge, A_pos, A_zero, B, puncturedUnitBall, Set.mem_union, Set.mem_ofPred_eq,
          Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hy1, hyne⟩, hle⟩
          have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨⟨hy1, hyne⟩, hlt⟩
          · have hy0 : y 0 = 0 := by
              have := (div_eq_iff hy_pos.ne').mp heq.symm
              linarith
            exact Or.inr ⟨⟨hy1, hyne⟩, hy0⟩
        · rintro (⟨hy, hlt⟩ | ⟨hy, hy0⟩)
          · exact ⟨hy, hlt.le⟩
          · rw [hy0, zero_div]; exact ⟨hy, le_rfl⟩
      rw [hun]
      exact le_antisymm
        ((measure_union_le A_pos A_zero).trans (by rw [hA_zero_vol, add_zero]))
        (measure_mono Set.subset_union_left)
    have hpre_neg : negIso ⁻¹' A_pos = A_neg := by
      ext y
      have hneg : negIso y = -y := rfl
      simp only [A_pos, A_neg, B, puncturedUnitBall, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_sdiff, Set.mem_singleton_iff, Metric.mem_closedBall, dist_zero_right, hneg,
        norm_neg, neg_eq_zero, PiLp.neg_apply]
      constructor <;> rintro ⟨hy, hlt⟩ <;> refine ⟨hy, ?_⟩
      · rw [neg_div] at hlt; linarith
      · rw [neg_div]; linarith
    have hvol_eq : volume A_neg = volume A_pos := by
      rw [← hpre_neg, negIso.measurePreserving.measure_preimage hA_pos_meas.nullMeasurableSet]
    have hdisj : Disjoint A_ge A_neg := by
      rw [Set.disjoint_left]; rintro y ⟨_, h1⟩ ⟨_, h2⟩; linarith
    have hunion : B = A_ge ∪ A_neg := by
      ext y
      simp only [A_ge, A_neg, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hy => (le_or_gt 0 (y 0 / ‖y‖)).imp (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩),
        fun h => h.elim And.left And.left⟩
    have h2vol : volume B = 2 * volume A_ge := by
      calc volume B = volume (A_ge ∪ A_neg) := by rw [← hunion]
        _ = volume A_ge + volume A_neg := measure_union hdisj hA_neg_meas
        _ = volume A_ge + volume A_ge := by rw [hvol_eq, ← hA_ge_vol]
        _ = 2 * volume A_ge := (two_mul _).symm
    rw [sphericalCapFrac_zero]
    have hhalf : volume B = 2 * (ENNReal.ofReal (1 / 2) * volume B) := by
      rw [← mul_assoc]
      have h2 : (2 : ENNReal) * ENNReal.ofReal (1 / 2) = 1 := by
        have : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
        rw [this, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [h2, one_mul]
    rw [hhalf] at h2vol
    exact (ENNReal.mul_right_inj (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤)).mp (by simpa [mul_comm] using h2vol.symm)
  · rcases eq_or_lt_of_le hc2 with rfl | hc_lt1
    · rw [sphericalCapFrac_one, ENNReal.ofReal_zero, zero_mul]
      let Z : Set (ℝ × Space (n + 1)) := Set.univ ×ˢ {0}
      have hZ_meas : MeasurableSet Z := MeasurableSet.univ.prod (measurableSet_singleton 0)
      have hsub : {y : Space (n + 2) | y ∈ B ∧ 1 ≤ y 0 / ‖y‖} ⊆ splitCoord (n + 1) ⁻¹' Z := by
        rintro y ⟨⟨_, hyne⟩, h1⟩
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
        have hy0 : ‖y‖ ≤ y 0 := by simpa using (le_div_iff₀ hy_pos).mp h1
        have hnorm := norm_sq_splitCoord (n + 1) y
        have hz0 : ‖(splitCoord (n + 1) y).2‖ = 0 := by
          have hz2 : ‖(splitCoord (n + 1) y).2‖ ^ 2 ≤ 0 := by nlinarith [hy_pos]
          nlinarith [norm_nonneg (splitCoord (n + 1) y).2, sq_nonneg ‖(splitCoord (n + 1) y).2‖]
        exact ⟨trivial, norm_eq_zero.mp hz0⟩
      refine measure_mono_null hsub ?_
      rw [(volume_preserving_splitCoord (n + 1)).measure_preimage hZ_meas.nullMeasurableSet,
        Measure.prod_prod, volume_singleton_zero_space n, mul_zero]
    · exact volume_puncturedUnitBall_north_cap_pos n hc_pos hc_lt1

/-- **General `d`-Dimensional Spherical-Cap Cone Volume Theorem** (`d ≥ 2`):
For every unit vector `a ∈ S^{d - 1}` and `c ∈ (-1, 1]`,
`volume {y ∈ B^d \ {0} | c ≤ ⟨a, y⟩ / ‖y‖} = ENNReal.ofReal (sphericalCapFrac d c) * volume (B^d \ {0})`. -/
theorem volume_puncturedUnitBall_cap_eq {d : ℕ} (hd : 2 ≤ d) (a : Space d) (ha : ‖a‖ = 1)
    {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space d | y ∈ puncturedUnitBall d ∧ c ≤ inner ℝ a y / ‖y‖} =
      ENNReal.ofReal (sphericalCapFrac d c) * volume (puncturedUnitBall d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rcases exists_linearIsometryEquiv_unit_to_unit ha (norm_basisFirst (n + 1)) with ⟨U, hU⟩
  let S₀ : Set (Space (n + 2)) := {u | u ∈ puncturedUnitBall (n + 2) ∧ c ≤ u 0 / ‖u‖}
  have hS₀_meas : MeasurableSet S₀ := by
    have hdiv : Measurable (fun u : Space (n + 2) => u 0 / ‖u‖) :=
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).div continuous_norm.measurable
    exact (measurableSet_puncturedUnitBall (n + 2)).inter (measurableSet_le measurable_const hdiv)
  have hpre :
      U ⁻¹' S₀ = {y : Space (n + 2) | y ∈ puncturedUnitBall (n + 2) ∧ c ≤ inner ℝ a y / ‖y‖} := by
    ext y
    have h0 : U y = 0 ↔ y = 0 := by rw [← norm_eq_zero, U.norm_map, norm_eq_zero]
    have hin : (U y) 0 = inner ℝ a y := by
      rw [← inner_basisFirst (n + 1) (U y), ← hU, U.inner_map_map]
    simp only [S₀, puncturedUnitBall, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_singleton_iff, Metric.mem_closedBall, dist_zero_right, U.norm_map, h0, hin]
  rw [← hpre, U.measurePreserving.measure_preimage hS₀_meas.nullMeasurableSet]
  exact volume_puncturedUnitBall_north_cap_eq n hc1 hc2

/-! ## Section 4: Layer-Cake Rotational Average and `O(d)` Planar Frames -/

/-- **Single-Vector Rotational Average on `B^d \ {0}`** (`d ≥ 2`):
`∫ y in B^d \ {0}, cos ⟨ξ, ‖y‖⁻¹ • y⟩ = sphericalOmega d ‖ξ‖ * (volume (B^d \ {0})).toReal`. -/
theorem setIntegral_puncturedUnitBall_cos_unit {d : ℕ} (hd : 2 ≤ d) (ξ : Space d) :
    (∫ y in puncturedUnitBall d, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) =
      sphericalOmega d ‖ξ‖ * (volume (puncturedUnitBall d)).toReal := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let B : Set (Space (n + 2)) := puncturedUnitBall (n + 2)
  have hB_meas : MeasurableSet B := measurableSet_puncturedUnitBall (n + 2)
  have hB_lt_top : volume B < ⊤ := volume_puncturedUnitBall_lt_top (n + 2)
  by_cases hξ : ξ = 0
  · subst hξ
    simp [Measure.real]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let x : ℝ := ‖ξ‖
    let a : Space (n + 2) := ‖ξ‖⁻¹ • ξ
    have ha_norm : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
    let Y : Space (n + 2) → ℝ := fun y => inner ℝ a y / ‖y‖
    have hY_meas : Measurable Y :=
      ((continuous_const.inner continuous_id).measurable).div continuous_norm.measurable
    have hinner_eq : ∀ y ∈ B, inner ℝ ξ (‖y‖⁻¹ • y) = x * Y y := by
      intro y _
      have hξ_eq : ξ = x • a := by
        dsimp only [x, a]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
      conv_lhs => rw [hξ_eq]
      rw [real_inner_smul_left, real_inner_smul_right]
      dsimp only [Y]; ring
    have hY_bounds : ∀ y ∈ B, -1 ≤ Y y ∧ Y y ≤ 1 := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
      have habs : |Y y| ≤ 1 := by
        dsimp only [Y]
        rw [abs_div, abs_of_pos hy_pos, div_le_one hy_pos]
        calc |inner ℝ a y| ≤ ‖a‖ * ‖y‖ := abs_real_inner_le_norm a y
          _ = ‖y‖ := by rw [ha_norm, one_mul]
      exact abs_le.mp habs
    let I : Set ℝ := Set.Ioc (-1 : ℝ) 1
    let S_le : Set (Space (n + 2) × ℝ) := {p | p.2 ≤ Y p.1}
    have hS_le_meas : MeasurableSet S_le :=
      measurableSet_le measurable_snd (hY_meas.comp measurable_fst)
    let F : Space (n + 2) × ℝ → ℝ := S_le.indicator (fun p => -x * Real.sin (x * p.2))
    have hF_meas : Measurable F :=
      (measurable_const.mul (Real.continuous_sin.measurable.comp
        (measurable_const.mul measurable_snd))).indicator hS_le_meas
    have hprod_lt_top : (volume.prod volume) (B ×ˢ I) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hB_lt_top measure_Ioc_lt_top
    have hF_int : IntegrableOn F (B ×ˢ I) (volume.prod volume) := by
      refine Measure.integrableOn_of_bounded hprod_lt_top.ne hF_meas.aestronglyMeasurable
        (M := x) (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [F]
      by_cases hp : p ∈ S_le
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hξ_pos]
        exact mul_le_of_le_one_right hξ_pos.le (Real.abs_sin_le_one _)
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact hξ_pos.le
    have hfiber_y : ∀ y ∈ B, (∫ c in I, F (y, c)) = Real.cos (x * Y y) - Real.cos x := by
      intro y hy
      obtain ⟨hY1, hY2⟩ := hY_bounds y hy
      have hF_y : (fun c : ℝ => F (y, c)) =
          (Set.Iic (Y y)).indicator (fun c => -x * Real.sin (x * c)) := by
        ext c; simp [F, S_le, Set.indicator_apply]
      rw [hF_y, MeasureTheory.setIntegral_indicator measurableSet_Iic]
      have hinter : I ∩ Set.Iic (Y y) = Set.Ioc (-1) (Y y) := by
        ext c
        simp only [I, mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.trans hY2⟩, h3⟩⟩
      rw [hinter, ← intervalIntegral.integral_of_le hY1]
      have hderiv : ∀ c ∈ Set.uIcc (-1 : ℝ) (Y y),
          HasDerivAt (fun u : ℝ => Real.cos (x * u)) (-x * Real.sin (x * c)) c := by
        intro c _
        have h1 : HasDerivAt (fun u : ℝ => x * u) x c := by
          simpa using (hasDerivAt_id' c).const_mul x
        convert h1.cos using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun c : ℝ => -x * Real.sin (x * c)).intervalIntegrable _ _)]
      rw [mul_neg_one, Real.cos_neg]
    have hLHS :
        (∫ p in B ×ˢ I, F p ∂(volume.prod volume)) =
          (∫ y in B, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) - Real.cos x * (volume B).toReal := by
      rw [MeasureTheory.setIntegral_prod F hF_int,
        MeasureTheory.setIntegral_congr_fun hB_meas hfiber_y]
      have hcos_int : IntegrableOn (fun y => Real.cos (x * Y y)) B volume := by
        have hm : Measurable (fun y => Real.cos (x * Y y)) :=
          Real.continuous_cos.measurable.comp (measurable_const.mul hY_meas)
        refine Measure.integrableOn_of_bounded hB_lt_top.ne hm.aestronglyMeasurable
          (M := 1) (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      have hconst_int : IntegrableOn (fun _ : Space (n + 2) => Real.cos x) B volume :=
        integrableOn_const hB_lt_top.ne
      rw [MeasureTheory.integral_sub hcos_int hconst_int, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_comm (volume.real B), Measure.real]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun hB_meas fun y hy => ?_
      rw [hinner_eq y hy]
    have hF_swap_int :
        IntegrableOn (fun pc : ℝ × Space (n + 2) => F pc.swap) (I ×ˢ B) (volume.prod volume) := by
      have hswap_lt_top : (volume.prod volume) (I ×ˢ B) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top hB_lt_top
      have hswap_meas : Measurable (fun pc : ℝ × Space (n + 2) => F pc.swap) :=
        hF_meas.comp measurable_swap
      refine Measure.integrableOn_of_bounded hswap_lt_top.ne hswap_meas.aestronglyMeasurable
        (M := x) (Filter.Eventually.of_forall fun pc => ?_)
      dsimp only [F]
      by_cases hp : pc.swap ∈ S_le
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hξ_pos]
        exact mul_le_of_le_one_right hξ_pos.le (Real.abs_sin_le_one _)
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact hξ_pos.le
    have hfiber_c : ∀ c ∈ I,
        (∫ y in B, F (y, c)) =
          (sphericalCapFrac (n + 2) c * (-x * Real.sin (x * c))) * (volume B).toReal := by
      intro c hc
      let C_cap : Set (Space (n + 2)) := {y | c ≤ Y y}
      have hC_meas : MeasurableSet C_cap := measurableSet_le measurable_const hY_meas
      have hF_c : (fun y : Space (n + 2) => F (y, c)) =
          C_cap.indicator (fun _ => -x * Real.sin (x * c)) := by
        ext y; simp [F, S_le, C_cap, Set.indicator_apply]
      rw [hF_c, MeasureTheory.setIntegral_indicator hC_meas, MeasureTheory.setIntegral_const,
        smul_eq_mul, Measure.real]
      have hcap_eq : B ∩ C_cap = {y : Space (n + 2) | y ∈ B ∧ c ≤ inner ℝ a y / ‖y‖} := rfl
      rw [hcap_eq, volume_puncturedUnitBall_cap_eq (by omega : 2 ≤ n + 2) a ha_norm hc.1 hc.2,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sphericalCapFrac_nonneg (n + 2))]
      ring
    have hRHS :
        (∫ p in B ×ˢ I, F p ∂(volume.prod volume)) =
          (sphericalOmega (n + 2) x - Real.cos x) * (volume B).toReal := by
      rw [← MeasureTheory.setIntegral_prod_swap B I F,
        MeasureTheory.setIntegral_prod _ hF_swap_int]
      have hswap_apply : ∀ c ∈ I,
          (∫ y in B, F (Prod.swap (c, y))) =
            (sphericalCapFrac (n + 2) c * (-x * Real.sin (x * c))) * (volume B).toReal :=
        fun c hc => hfiber_c c hc
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hswap_apply,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_mul_const]
      congr 1
      have hsub := intervalIntegral.integral_comp_mul_deriv
        (a := Real.pi) (b := 0)
        (f := Real.cos) (f' := fun θ => -Real.sin θ)
        (g := fun c => sphericalCapFrac (n + 2) c * (-x * Real.sin (x * c)))
        (fun θ _ => Real.hasDerivAt_cos θ)
        Real.continuous_sin.neg.continuousOn
        ((continuous_sphericalCapFrac (n + 2)).mul (by fun_prop))
      rw [Real.cos_pi, Real.cos_zero] at hsub
      rw [← hsub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      simp only [Function.comp_apply]
      have hcongr_theta :
          (∫ θ in (0 : ℝ)..Real.pi,
            -(((fun c => sphericalCapFrac (n + 2) c * (-x * Real.sin (x * c))) (Real.cos θ)) *
              (-Real.sin θ))) =
          ∫ θ in (0 : ℝ)..Real.pi,
            (-x * Real.sin (x * Real.cos θ) * Real.sin θ) * sphericalCapTheta n θ := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        dsimp only
        rw [← sphericalCapTheta_eq_capFrac_cos n hθ.1 hθ.2]
        ring
      rw [hcongr_theta]
      let P : ℝ → ℝ := fun θ => -Real.cos (x * Real.cos θ) * sphericalCapTheta n θ
      have hdP : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt P
            ((-x * Real.sin (x * Real.cos θ) * Real.sin θ) * sphericalCapTheta n θ -
              (1 / wallisIntegral n) * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n)) θ := by
        intro θ _
        have harg : HasDerivAt (fun t : ℝ => x * Real.cos t) (x * (-Real.sin θ)) θ :=
          (Real.hasDerivAt_cos θ).const_mul x
        have hncos : HasDerivAt (fun t : ℝ => -Real.cos (x * Real.cos t))
            (-(-Real.sin (x * Real.cos θ) * (x * (-Real.sin θ)))) θ :=
          harg.cos.neg
        have hmul := hncos.mul (hasDerivAt_sphericalCapTheta n θ)
        refine hmul.congr_deriv ?_
        ring
      have hcont_th : Continuous (sphericalCapTheta n) :=
        continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_sphericalCapTheta n θ).continuousAt
      have hi1 : IntervalIntegrable
          (fun θ => (-x * Real.sin (x * Real.cos θ) * Real.sin θ) * sphericalCapTheta n θ)
          volume 0 Real.pi :=
        ((by fun_prop : Continuous _).mul hcont_th).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun θ => (1 / wallisIntegral n) * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n))
          volume 0 Real.pi :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hdP (hi1.sub hi2)
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hibp
      have hP0 : P 0 = 0 := by simp [P, sphericalCapTheta_zero]
      have hPpi : P Real.pi = -Real.cos x := by
        simp [P, sphericalCapTheta_pi, Real.cos_pi, Real.cos_neg]
      rw [hPpi, hP0, sub_zero] at hibp
      have hom : (1 / wallisIntegral n) *
          (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n) =
          sphericalOmega (n + 2) x := by
        unfold sphericalOmega
        have hsub : n + 2 - 2 = n := by omega
        rw [hsub]
      rw [hom] at hibp
      linarith
    dsimp only [x] at hLHS hRHS
    linarith

/-! ### Two-Vector Orthonormal Plane Frame `rot2D` on `rotDomain d ⊆ B^d × B^d` -/

/-- Component of `z` orthogonal to `y` in `ℝ^d`. -/
def orthoProjPerp {d : ℕ} (y z : Space d) : Space d :=
  z - (inner ℝ y z / ‖y‖ ^ 2) • y

/-- Positive-measure `O(d)`-invariant domain of non-collinear vector pairs in `B^d × B^d`. -/
def rotDomain (d : ℕ) : Set (Space d × Space d) :=
  {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧ p.1 ≠ 0 ∧ orthoProjPerp p.1 p.2 ≠ 0}

/-- First unit frame vector `u₀(y, z) = ‖y‖⁻¹ • y`. -/
def rotUnitFirst {d : ℕ} (p : Space d × Space d) : Space d :=
  ‖p.1‖⁻¹ • p.1

/-- Second unit frame vector `u₁(y, z) = ‖orthoProjPerp y z‖⁻¹ • orthoProjPerp y z`. -/
def rotUnitSecond {d : ℕ} (p : Space d × Space d) : Space d :=
  ‖orthoProjPerp p.1 p.2‖⁻¹ • orthoProjPerp p.1 p.2

/-- Isometric planar embedding `(x₀, x₁) ↦ x₀ u₀(p) + x₁ u₁(p) ∈ ℝ^d`. -/
def rot2D {d : ℕ} (p : Space d × Space d) (x0 x1 : ℝ) : Space d :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurable_orthoProjPerp (d : ℕ) :
    Measurable (fun p : Space d × Space d => orthoProjPerp p.1 p.2) := by
  unfold orthoProjPerp
  refine measurable_snd.sub ?_
  exact (((continuous_fst.inner continuous_snd).measurable.div
    ((continuous_norm.comp continuous_fst).pow 2).measurable).smul measurable_fst)

theorem measurableSet_rotDomain (d : ℕ) : MeasurableSet (rotDomain d) := by
  have h1 : MeasurableSet {p : Space d × Space d | ‖p.1‖ ≤ 1} :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet
  have h2 : MeasurableSet {p : Space d × Space d | ‖p.2‖ ≤ 1} :=
    (isClosed_le (continuous_norm.comp continuous_snd) continuous_const).measurableSet
  have h3 : MeasurableSet {p : Space d × Space d | p.1 ≠ 0} :=
    ((measurableSet_singleton (0 : Space d)).preimage measurable_fst).compl
  have h4 : MeasurableSet {p : Space d × Space d | orthoProjPerp p.1 p.2 ≠ 0} :=
    ((measurableSet_singleton (0 : Space d)).preimage (measurable_orthoProjPerp d)).compl
  exact h1.inter (h2.inter (h3.inter h4))

theorem measurable_rot2D (d : ℕ) (x0 x1 : ℝ) :
    Measurable (fun p : Space d × Space d => rot2D p x0 x1) := by
  unfold rot2D rotUnitFirst rotUnitSecond
  have hu0 : Measurable (fun p : Space d × Space d => ‖p.1‖⁻¹ • p.1) :=
    ((continuous_norm.comp continuous_fst).measurable.inv).smul measurable_fst
  have hu1 : Measurable (fun p : Space d × Space d =>
      ‖orthoProjPerp p.1 p.2‖⁻¹ • orthoProjPerp p.1 p.2) :=
    ((continuous_norm.measurable.comp (measurable_orthoProjPerp d)).inv).smul
      (measurable_orthoProjPerp d)
  exact (hu0.const_smul x0).add (hu1.const_smul x1)

theorem volume_rotDomain_lt_top (d : ℕ) : volume (rotDomain d) < ⊤ := by
  have hsub : rotDomain d ⊆
      Metric.closedBall (0 : Space d) 1 ×ˢ Metric.closedBall (0 : Space d) 1 := by
    rintro ⟨y, z⟩ ⟨hy, hz, _, _⟩
    exact ⟨by simpa using hy, by simpa using hz⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top

theorem volume_rotDomain_toReal_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < (volume (rotDomain d)).toReal := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let e0 : Space (n + 2) := basisFirst (n + 1)
  let e1 : Space (n + 2) := basisSecond n
  let idx1 : Fin (n + 2) := Fin.succ (0 : Fin (n + 1))
  let B0 : Set (Space (n + 2)) := Metric.ball ((1 / 2 : ℝ) • e0) (1 / 8)
  let B1 : Set (Space (n + 2)) := Metric.ball ((1 / 2 : ℝ) • e1) (1 / 8)
  have hsub : B0 ×ˢ B1 ⊆ rotDomain (n + 2) := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    dsimp only at hy hz
    rw [Metric.mem_ball, dist_eq_norm] at hy hz
    have hy_norm : ‖y‖ ≤ 1 := by
      calc ‖y‖ = ‖(y - (1 / 2 : ℝ) • e0) + (1 / 2 : ℝ) • e0‖ := by abel_nf
        _ ≤ ‖y - (1 / 2 : ℝ) • e0‖ + ‖(1 / 2 : ℝ) • e0‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 2 := by
            rw [norm_smul, norm_basisFirst, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
        _ ≤ 1 := by norm_num
    have hz_norm58 : ‖z‖ ≤ 5 / 8 := by
      calc ‖z‖ = ‖(z - (1 / 2 : ℝ) • e1) + (1 / 2 : ℝ) • e1‖ := by abel_nf
        _ ≤ ‖z - (1 / 2 : ℝ) • e1‖ + ‖(1 / 2 : ℝ) • e1‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 2 := by
            rw [norm_smul, norm_basisSecond, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
        _ = 5 / 8 := by norm_num
    have hy0_gt : 3 / 8 < y 0 := by
      have hcoord := abs_coord_le_norm (y - (1 / 2 : ℝ) • e0) 0
      have hval : (y - (1 / 2 : ℝ) • e0) 0 = y 0 - 1 / 2 := by
        simp [e0, PiLp.sub_apply, PiLp.smul_apply]
      rw [hval] at hcoord
      have : |y 0 - 1 / 2| < 1 / 8 := lt_of_le_of_lt hcoord hy
      rw [abs_lt] at this; linarith
    have hy_norm_gt : 3 / 8 < ‖y‖ := by
      have h := abs_coord_le_norm y 0
      linarith [le_abs_self (y 0)]
    have hy1_abs : |y idx1| < 1 / 8 := by
      have hcoord := abs_coord_le_norm (y - (1 / 2 : ℝ) • e0) idx1
      have hval : (y - (1 / 2 : ℝ) • e0) idx1 = y idx1 := by
        simp only [e0, idx1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisFirst_succ,
          mul_zero, sub_zero]
      rw [hval] at hcoord
      exact lt_of_le_of_lt hcoord hy
    have hz1_gt : 3 / 8 < z idx1 := by
      have hcoord := abs_coord_le_norm (z - (1 / 2 : ℝ) • e1) idx1
      have hval : (z - (1 / 2 : ℝ) • e1) idx1 = z idx1 - 1 / 2 := by
        simp only [e1, idx1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisSecond_one, mul_one]
      rw [hval] at hcoord
      have : |z idx1 - 1 / 2| < 1 / 8 := lt_of_le_of_lt hcoord hz
      rw [abs_lt] at this; linarith
    have hy_ne0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
    have hperp_ne0 : orthoProjPerp y z ≠ 0 := by
      intro h0
      have h1 : (orthoProjPerp y z) idx1 = 0 := by rw [h0]; simp
      unfold orthoProjPerp at h1
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1
      have hy2_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (by linarith)
      have heq : z idx1 * ‖y‖ ^ 2 = inner ℝ y z * y idx1 := by
        have := sub_eq_zero.mp h1
        rw [this]; field_simp [hy2_pos.ne']
      have habs_eq : |z idx1| * ‖y‖ ^ 2 = |inner ℝ y z| * |y idx1| := by
        have := congr_arg abs heq
        rwa [abs_mul, abs_of_pos hy2_pos, abs_mul] at this
      have hcs : |inner ℝ y z| ≤ ‖y‖ * ‖z‖ := abs_real_inner_le_norm y z
      have hupper : |inner ℝ y z| * |y idx1| ≤ ‖y‖ * (5 / 8) * (1 / 8) := by
        nlinarith [abs_nonneg (inner ℝ y z), abs_nonneg (y idx1), norm_nonneg y, norm_nonneg z]
      have hlower : ‖y‖ * (3 / 8) * (3 / 8) < |z idx1| * ‖y‖ ^ 2 := by
        rw [abs_of_pos (by linarith : 0 < z idx1)]
        nlinarith
      nlinarith
    exact ⟨hy_norm, hz_norm58.trans (by norm_num), hy_ne0, hperp_ne0⟩
  have hpos_prod : 0 < volume (B0 ×ˢ B1) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos
      (Metric.measure_ball_pos volume _ (by norm_num)).ne'
      (Metric.measure_ball_pos volume _ (by norm_num)).ne'
  exact ENNReal.toReal_pos (hpos_prod.trans_le (measure_mono hsub)).ne'
    (volume_rotDomain_lt_top (n + 2)).ne

theorem rotUnit_orthonormal {d : ℕ} {p : Space d × Space d} (hp : p ∈ rotDomain d) :
    ‖rotUnitFirst p‖ = 1 ∧ ‖rotUnitSecond p‖ = 1 ∧ inner ℝ (rotUnitFirst p) (rotUnitSecond p) = 0 := by
  rcases hp with ⟨_, _, hy_ne, hw_ne⟩
  have hy_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hy_ne
  have hw_pos : 0 < ‖orthoProjPerp p.1 p.2‖ := norm_pos_iff.mpr hw_ne
  refine ⟨?_, ?_, ?_⟩
  · unfold rotUnitFirst
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
  · unfold rotUnitSecond
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  · unfold rotUnitFirst rotUnitSecond orthoProjPerp
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hy2_ne : ‖p.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hy_pos.ne'
    rw [div_mul_cancel₀ _ hy2_ne, sub_self, mul_zero, mul_zero]

theorem norm_rot2D {d : ℕ} {p : Space d × Space d} (hp : p ∈ rotDomain d) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) := by
  rcases rotUnit_orthonormal hp with ⟨hu0, hu1, hperp⟩
  have hsq : ‖rot2D p x0 x1‖ ^ 2 = x0 ^ 2 + x1 ^ 2 := by
    unfold rot2D
    rw [norm_add_sq_real, norm_smul, norm_smul, hu0, hu1, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hperp]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem dist_rot2D {d : ℕ} {p : Space d × Space d} (hp : p ∈ rotDomain d) (a0 a1 b0 b1 : ℝ) :
    dist (rot2D p a0 a1) (rot2D p b0 b1) = Real.sqrt ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : rot2D p a0 a1 - rot2D p b0 b1 = rot2D p (a0 - b0) (a1 - b1) := by
    unfold rot2D
    rw [sub_smul, sub_smul]
    abel
  rw [hsub, norm_rot2D hp]

theorem orthoProjPerp_map {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) (y z : Space d) :
    orthoProjPerp (U y) (U z) = U (orthoProjPerp y z) := by
  unfold orthoProjPerp
  rw [U.inner_map_map, U.norm_map, map_sub, map_smul]

theorem rot2D_map {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) (p : Space d × Space d) (x0 x1 : ℝ) :
    rot2D (U p.1, U p.2) x0 x1 = U (rot2D p x0 x1) := by
  unfold rot2D rotUnitFirst rotUnitSecond
  simp only [U.norm_map, orthoProjPerp_map, map_add, map_smul]

theorem preimage_prod_rotDomain {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) :
    (Prod.map U U) ⁻¹' rotDomain d = rotDomain d := by
  ext ⟨y, z⟩
  have h0 : ∀ v : Space d, U v = 0 ↔ v = 0 := fun v => by
    rw [← norm_eq_zero, U.norm_map, norm_eq_zero]
  simp only [mem_preimage, Prod.map_apply, rotDomain, mem_ofPred_eq, U.norm_map,
    orthoProjPerp_map, ne_eq, h0]

/-- **Two-Vector Plane Frame Rotational Average Theorem in `ℝ^d`** (`d ≥ 2`):
`∫ p in rotDomain d, cos ⟨ξ, rot2D p x₀ x₁⟩ = Ω_d(‖ξ‖ √(x₀² + x₁²)) * (volume (rotDomain d)).toReal`. -/
theorem setIntegral_rotDomain_cos_inner {d : ℕ} (hd : 2 ≤ d) (ξ : Space d) (x0 x1 : ℝ) :
    (∫ p in rotDomain d, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      sphericalOmega d (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume (rotDomain d)).toReal := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [Measure.real]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let B : Set (Space d) := puncturedUnitBall d
    have hB_meas : MeasurableSet B := measurableSet_puncturedUnitBall d
    have hB_lt_top : volume B < ⊤ := volume_puncturedUnitBall_lt_top d
    have hB_pos : 0 < (volume B).toReal := volume_puncturedUnitBall_toReal_pos (by omega : 1 ≤ d)
    let Φ : Space d → ℝ := fun η => ∫ p in rotDomain d, Real.cos (inner ℝ η (rot2D p x0 x1))
    have hΦ_inv : ∀ (U : Space d ≃ₗᵢ[ℝ] Space d) (η : Space d), Φ (U.symm η) = Φ η := by
      intro U η
      let ψ : Space d × Space d → Space d × Space d := Prod.map U U
      have hmp : MeasurePreserving ψ volume volume := by
        rw [Measure.volume_eq_prod]
        exact U.measurePreserving.prod U.measurePreserving
      have hemb : MeasurableEmbedding ψ :=
        (U.toHomeomorph.prodCongr U.toHomeomorph).measurableEmbedding
      dsimp only [Φ]
      have hset := hmp.setIntegral_preimage_emb hemb
        (fun q : Space d × Space d => Real.cos (inner ℝ η (rot2D q x0 x1))) (rotDomain d)
      rw [preimage_prod_rotDomain U] at hset
      rw [← hset]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_rotDomain d) fun p _ => ?_
      change Real.cos (inner ℝ (U.symm η) (rot2D p x0 x1)) =
        Real.cos (inner ℝ η (rot2D (U p.1, U p.2) x0 x1))
      rw [rot2D_map U p x0 x1, ← U.inner_map_map (U.symm η) (rot2D p x0 x1), U.apply_symm_apply]
    have hΦ_ball : ∀ y ∈ B, Φ ξ = Φ (‖ξ‖ • (‖y‖⁻¹ • y)) := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
      have ha : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
      have hb : ‖‖y‖⁻¹ • y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
      rcases exists_linearIsometryEquiv_unit_to_unit ha hb with ⟨U, hU⟩
      have hsymm : U.symm (‖ξ‖ • (‖y‖⁻¹ • y)) = ξ := by
        rw [map_smul, ← hU, U.symm_apply_apply, smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
      rw [← hΦ_inv U (‖ξ‖ • (‖y‖⁻¹ • y)), hsymm]
    let G : Space d × (Space d × Space d) → ℝ :=
      fun yp => Real.cos (inner ℝ (‖ξ‖ • (‖yp.1‖⁻¹ • yp.1)) (rot2D yp.2 x0 x1))
    have hG_meas : Measurable G := by
      refine Real.continuous_cos.measurable.comp ?_
      have hm1 : Measurable (fun yp : Space d × (Space d × Space d) => ‖ξ‖ • (‖yp.1‖⁻¹ • yp.1)) :=
        ((continuous_norm.comp continuous_fst).measurable.inv.smul measurable_fst).const_smul ‖ξ‖
      have hm2 : Measurable (fun yp : Space d × (Space d × Space d) => rot2D yp.2 x0 x1) :=
        (measurable_rot2D d x0 x1).comp measurable_snd
      exact continuous_inner.measurable.comp (hm1.prodMk hm2)
    have hprod_lt_top : (volume.prod volume) (B ×ˢ rotDomain d) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hB_lt_top (volume_rotDomain_lt_top d)
    have hG_int : IntegrableOn G (B ×ˢ rotDomain d) (volume.prod volume) := by
      refine Measure.integrableOn_of_bounded hprod_lt_top.ne hG_meas.aestronglyMeasurable
        (M := 1) (Filter.Eventually.of_forall fun _ => ?_)
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hG_swap_int : IntegrableOn (fun py : (Space d × Space d) × Space d => G py.swap)
        (rotDomain d ×ˢ B) (volume.prod volume) := by
      have hswap_lt : (volume.prod volume) (rotDomain d ×ˢ B) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (volume_rotDomain_lt_top d) hB_lt_top
      refine Measure.integrableOn_of_bounded hswap_lt.ne
        (hG_meas.comp measurable_swap).aestronglyMeasurable
        (M := 1) (Filter.Eventually.of_forall fun _ => ?_)
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have h_avg1 :
        (∫ yp in B ×ˢ rotDomain d, G yp ∂(volume.prod volume)) =
          Φ ξ * (volume B).toReal := by
      rw [MeasureTheory.setIntegral_prod G hG_int]
      have hcongr : EqOn (fun y : Space d => ∫ p in rotDomain d, G (y, p))
          (fun _ => Φ ξ) B := fun y hy => (hΦ_ball y hy).symm
      rw [MeasureTheory.setIntegral_congr_fun hB_meas hcongr,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    have h_avg2 :
        (∫ yp in B ×ˢ rotDomain d, G yp ∂(volume.prod volume)) =
          (sphericalOmega d (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume (rotDomain d)).toReal) *
            (volume B).toReal := by
      rw [← MeasureTheory.setIntegral_prod_swap B (rotDomain d) G,
        MeasureTheory.setIntegral_prod _ hG_swap_int]
      have hcongr : EqOn (fun p : Space d × Space d => ∫ y in B, G (Prod.swap (p, y)))
          (fun _ => sphericalOmega d (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume B).toReal)
          (rotDomain d) := by
        intro p hp
        have hin : ∀ y : Space d, G (y, p) =
            Real.cos (inner ℝ (‖ξ‖ • rot2D p x0 x1) (‖y‖⁻¹ • y)) := by
          intro y
          dsimp only [G]
          congr 1
          rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm,
            real_inner_smul_left, real_inner_smul_right]
        simp_rw [Prod.swap_prod_mk, hin]
        rw [setIntegral_puncturedUnitBall_cos_unit hd (‖ξ‖ • rot2D p x0 x1), norm_smul,
          norm_rot2D hp, Real.norm_eq_abs, abs_of_pos hξ_pos]
      rw [MeasureTheory.setIntegral_congr_fun (measurableSet_rotDomain d) hcongr,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      ring
    exact mul_right_cancel₀ hB_pos.ne' (h_avg1.symm.trans h_avg2)

/-! ## Section 5: Bridge to `TorusSpectralDual` and Multi-Rung Radial Ladder Synthesis -/

/-- Canonical `O(d)`-invariant `PlanarRotationFrame d (Space d × Space d)` for all `d ≥ 2`,
equipping `ℝ^d` with the spherical Bessel kernel `sphericalOmega d`. -/
def isotropicPlanarRotationFrame (d : ℕ) (hd : 2 ≤ d) :
    TorusSpectralDual.PlanarRotationFrame d (Space d × Space d) where
  domain := rotDomain d
  rot2D := rot2D
  kernel := sphericalOmega d
  measurableSet_domain := measurableSet_rotDomain d
  volume_domain_lt_top := volume_rotDomain_lt_top d
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos hd
  measurable_rot2D := measurable_rot2D d
  rot2D_sub p a0 a1 b0 b1 := by unfold rot2D; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rot2D hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner hd
  abs_kernel_le_one := abs_sphericalOmega_le_one d

/-- **Automatic Multi-Rung Radial Scale-Derivative Ladder Transfer** (`d ≥ 2`):
If `∑' n, w_n n * Ω_d(ρ * t_n n) = 0` on a thickened band `(1 - η, 1 + η)` (`η < 1 / 2`), then
`∑' n, w_n n * Ω_{d - 2k}(ρ * t_n n) = 0` on `(1 - η, 1 + η)` for every rung `k` with
`2 * k ≤ d - 2`. -/
theorem tsum_sphericalOmega_ladder_band {ι : Type*} {w_n t_n : ι → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n) (hη_lt : η < 1 / 2)
    {d : ℕ} (hd : 2 ≤ d)
    (h_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : ι, w_n n * sphericalOmega d (ρ * t_n n)) = 0) :
    ∀ k : ℕ, 2 * k ≤ d - 2 → ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : ι, w_n n * sphericalOmega (d - 2 * k) (ρ * t_n n)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro _ ρ hρ
    simpa using h_band ρ hρ
  | succ k ih =>
    intro hk
    have hdk4 : 4 ≤ d - 2 * k := by omega
    have hprev := ih (by omega)
    have hc : (((d - 2 * k - 2 : ℕ) : ℝ)) ≠ 0 := by
      have : 0 < d - 2 * k - 2 := by omega
      positivity
    have hnext := TorusSpectralDual.tsum_scale_deriv_transfer_band
      hw_nn hw_sum t_n hc
      (abs_sphericalOmega_le_one (d - 2 * k))
      (abs_sphericalOmega_le_one (d - 2 * k - 2))
      (continuous_sphericalOmega (d - 2 * k))
      (continuous_sphericalOmega (d - 2 * k - 2))
      (fun t _ hne => hasDerivAt_sphericalOmega_scale hdk4 t hne)
      hη_lt hprev
    have hsub : d - 2 * k - 2 = d - 2 * (k + 1) := by omega
    rwa [hsub] at hnext

private theorem sphericalLadder_terms_bdd {d : ℕ} (rungs : List (ℝ × ℕ)) :
    ∀ p ∈ rungs.map (fun q => (q.1, sphericalOmega (d - 2 * q.2))), ∀ x, |p.2 x| ≤ 1 := by
  intro p hp x
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact abs_sphericalOmega_le_one (d - 2 * q.2) x

private theorem sphericalLadder_terms_zero {d : ℕ} (hd : 2 ≤ d)
    (rungs : List (ℝ × ℕ)) (hrungs : ∀ q ∈ rungs, 2 * q.2 ≤ d - 2)
    {w_n t_n : (Fin d → ℤ) → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (h_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin d → ℤ, w_n n * sphericalOmega d (ρ * t_n n)) = 0) :
    ∀ p ∈ rungs.map (fun q => (q.1, sphericalOmega (d - 2 * q.2))),
      (∑' n : Fin d → ℤ, w_n n * p.2 (t_n n)) = 0 := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  simpa using tsum_sphericalOmega_ladder_band hw_nn hw_sum hη_lt hd h_band q.2 (hrungs q hq) 1 h1_mem

/-- **Isotropic Radial-Ladder Compact Volume Bound in `ℝ^d`** (`d ≥ 2`). -/
theorem compact_volume_le_of_sphericalLadder {d : ℕ} (hd : 2 ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (rungs : List (ℝ × ℕ)) (hrungs : ∀ q ∈ rungs, 2 * q.2 ≤ d - 2)
    (cuts : List TorusSpectralDual.PlanarHypermetricCut)
    (h_zero : 1 ≤ TorusSpectralDual.radialDualProfile B
      (rungs.map fun q => (q.1, sphericalOmega (d - 2 * q.2))) (sphericalOmega d) cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ TorusSpectralDual.radialDualProfile B
      (rungs.map fun q => (q.1, sphericalOmega (d - 2 * q.2))) (sphericalOmega d) cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set (Space d)}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube d L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ d :=
  TorusSpectralDual.compact_volume_le_of_radialDual
    (isotropicPlanarRotationFrame d hd) hB
    (rungs.map fun q => (q.1, sphericalOmega (d - 2 * q.2)))
    (sphericalLadder_terms_bdd rungs)
    (fun hw_nn hw_sum hη_pos hη_lt h_band =>
      sphericalLadder_terms_zero hd rungs hrungs hw_nn hw_sum hη_pos hη_lt h_band)
    cuts h_zero h_pos hL hK_comp hK_cube hK_avoid

/-- **Isotropic Radial-Ladder Upper Cube Density Bound in `ℝ^d`** (`d ≥ 2`). -/
theorem upperCubeDensity_le_of_sphericalLadder {d : ℕ} (hd : 2 ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (rungs : List (ℝ × ℕ)) (hrungs : ∀ q ∈ rungs, 2 * q.2 ≤ d - 2)
    (cuts : List TorusSpectralDual.PlanarHypermetricCut)
    (h_zero : 1 ≤ TorusSpectralDual.radialDualProfile B
      (rungs.map fun q => (q.1, sphericalOmega (d - 2 * q.2))) (sphericalOmega d) cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ TorusSpectralDual.radialDualProfile B
      (rungs.map fun q => (q.1, sphericalOmega (d - 2 * q.2))) (sphericalOmega d) cuts t)
    {A : Set (Space d)} (hA_meas : NullMeasurableSet A volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TorusSpectralDual.upperCubeDensity_le_of_radialDual
    (isotropicPlanarRotationFrame d hd) hB
    (rungs.map fun q => (q.1, sphericalOmega (d - 2 * q.2)))
    (sphericalLadder_terms_bdd rungs)
    (fun hw_nn hw_sum hη_pos hη_lt h_band =>
      sphericalLadder_terms_zero hd rungs hrungs hw_nn hw_sum hη_pos hη_lt h_band)
    cuts h_zero h_pos hA_meas hA_avoid

/-- **Isotropic Radial-Ladder Supreme Density Bound (`m₁(ℝ^d) ≤ B`)** for all `d ≥ 2`. -/
theorem unitDistanceSupremeDensity_le_of_sphericalLadder {d : ℕ} (hd : 2 ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (rungs : List (ℝ × ℕ)) (hrungs : ∀ q ∈ rungs, 2 * q.2 ≤ d - 2)
    (cuts : List TorusSpectralDual.PlanarHypermetricCut)
    (h_zero : 1 ≤ TorusSpectralDual.radialDualProfile B
      (rungs.map fun q => (q.1, sphericalOmega (d - 2 * q.2))) (sphericalOmega d) cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ TorusSpectralDual.radialDualProfile B
      (rungs.map fun q => (q.1, sphericalOmega (d - 2 * q.2))) (sphericalOmega d) cuts t) :
    unitDistanceSupremeDensity d ≤ B :=
  TorusSpectralDual.unitDistanceSupremeDensity_le_of_radialDual
    (isotropicPlanarRotationFrame d hd) hB
    (rungs.map fun q => (q.1, sphericalOmega (d - 2 * q.2)))
    (sphericalLadder_terms_bdd rungs)
    (fun hw_nn hw_sum hη_pos hη_lt h_band =>
      sphericalLadder_terms_zero hd rungs hrungs hw_nn hw_sum hη_pos hη_lt h_band)
    cuts h_zero h_pos

end

end TruthMines.Core.Geometry.SphericalRotationalAverage

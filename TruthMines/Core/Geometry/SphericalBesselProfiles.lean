module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TruthMines.Core.Geometry.SphericalRotationalAverage

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical Bessel Radial Profiles, Bochner Positivity, and Odd-Dimensional Closed Forms

Extends `TruthMines.Core.Geometry.SphericalRotationalAverage` with reusable analytic properties
of `sphericalOmega d` (`d ≥ 2`) and explicit odd-dimensional trigonometric profiles:

1. **Bochner Positive Semidefiniteness**: `sphericalOmega_matrix_posSemidef` establishes
   `0 ≤ ∑ i, ∑ j, z i * z j * sphericalOmega d (r * dist (pts i) (pts j))` for all `d ≥ 2`, `r ≥ 0`.
2. **Derivative Steps, Three-Term Differences, and Taylor Envelopes**:
   * `hasDerivAt_sphericalOmega_step`, `hasDerivAt_sphericalOmega_ne_zero`, and `sphericalOmega_sub_eq`.
   * `sphericalOmega_quadratic_quartic_bounds`: universal quadratic-quartic sandwich for all `d ≥ 2`.
   * `abs_taylor1_of_deriv2_le` and `abs_sphericalOmega_taylor1_sub_le`: uniform second-order
     Taylor remainder bounds from `|Ω_d''| ≤ 1 / d`.
3. **Ultraspherical Integral & Odd-Dimensional Closed Forms**:
   * `sphericalOmega_eq_ultraspherical_integral` (`u = cos θ` substitution for all odd `d = 2k + 3`).
   * Closed-form `(sin x, cos x)` identities and asymptotic tail bounds for `d ∈ {3, 5, 7, 9, 11}`.
4. **Alternating Trigonometric Taylor Polynomials**:
   * Global alternating lower/upper polynomial envelopes for `Real.sin` and `Real.cos` through
     degree `12`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Geometry.SphericalBesselProfiles

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.Core.Geometry.EuclideanPeriodization
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-! ## Section 1: Bochner Positive Semidefiniteness -/

/-- **Bochner Positive Semidefiniteness of `Ω_d(r · dist(·, ·))` on `ℝ^d`** (`d ≥ 2`):
for any frequency scale `r ≥ 0`, finite point configuration `pts : Fin m → Space d`, and real
weights `z : Fin m → ℝ`,
`0 ≤ ∑ i, ∑ j, z i * z j * sphericalOmega d (r * dist (pts i) (pts j))`. -/
theorem sphericalOmega_matrix_posSemidef {d m : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 ≤ r)
    (pts : Fin m → Space d) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      z i * z j * sphericalOmega d (r * dist (pts i) (pts j)) := by
  let B : Set (Space d) := puncturedUnitBall d
  let V : ℝ := (volume B).toReal
  have hV_pos : 0 < V := volume_puncturedUnitBall_toReal_pos (by omega)
  have hpair : ∀ i j : Fin m,
      (∫ y in B,
        z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y))) =
        (z i * z j * sphericalOmega d (r * dist (pts i) (pts j))) * V := by
    intro i j
    rw [MeasureTheory.integral_const_mul, setIntegral_puncturedUnitBall_cos_unit hd, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr, ← dist_eq_norm]
    dsimp only [V]
    ring
  have hint_pair : ∀ i j : Fin m,
      IntegrableOn
        (fun y : Space d => z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y)))
        B volume := by
    intro i j
    have hm : Measurable (fun y : Space d =>
        z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y))) :=
      measurable_const.mul (Real.continuous_cos.measurable.comp
        (continuous_inner.measurable.comp
          (measurable_const.prodMk ((continuous_norm.measurable.inv).smul measurable_id))))
    refine Measure.integrableOn_of_bounded (volume_puncturedUnitBall_lt_top d).ne
      hm.aestronglyMeasurable (M := |z i * z j|) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsum_int :
      (∫ y in B,
        ∑ i : Fin m, ∑ j : Fin m,
          z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y))) =
        (∑ i : Fin m, ∑ j : Fin m,
          z i * z j * sphericalOmega d (r * dist (pts i) (pts j))) * V := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hint_pair i j]
    simp_rw [MeasureTheory.integral_finsetSum _ fun j _ => hint_pair _ j, hpair,
      ← Finset.sum_mul]
  have hpoint_nn : ∀ y : Space d,
      0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y)) := by
    intro y
    let θ : Fin m → ℝ := fun i => inner ℝ (r • pts i) (‖y‖⁻¹ • y)
    have hcos : ∀ i j : Fin m,
        Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y)) =
          Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j) := by
      intro i j
      have hsub : inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y) = θ i - θ j := by
        dsimp only [θ]
        rw [smul_sub, inner_sub_left]
      rw [hsub, Real.cos_sub]
    have hsq :
        (∑ i : Fin m, ∑ j : Fin m,
          z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y))) =
          (∑ i : Fin m, z i * Real.cos (θ i)) ^ 2 +
            (∑ i : Fin m, z i * Real.sin (θ i)) ^ 2 := by
      simp_rw [hcos, sq, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsq]
    positivity
  have hint_nn :
      0 ≤ (∑ i : Fin m, ∑ j : Fin m,
        z i * z j * sphericalOmega d (r * dist (pts i) (pts j))) * V := by
    rw [← hsum_int]
    exact MeasureTheory.setIntegral_nonneg (measurableSet_puncturedUnitBall d)
      fun y _ => hpoint_nn y
  exact nonneg_of_mul_nonneg_left hint_nn hV_pos

/-! ## Section 2: Alternating Trigonometric Taylor Polynomial Envelopes -/

private theorem mono_nonneg_from_zero {g g' : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hg0 : g 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 z, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Icc 0 z, 0 ≤ g' t) :
    0 ≤ g z := by
  have hmono : MonotoneOn g (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hnn t (interior_subset ht))
  rw [← hg0]
  exact hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz

theorem one_sub_sq_div_two_le_cos (z : ℝ) : 1 - z ^ 2 / 2 ≤ Real.cos z := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    rwa [Real.cos_neg, neg_sq] at h
  · have h := mono_nonneg_from_zero (g := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (g' := fun t => t - Real.sin t) hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
          have hd := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
          convert hd using 1; push_cast; ring
        convert (Real.hasDerivAt_cos t).sub hp using 1; ring)
      (fun t ht => by
        by_cases ht1 : 1 < t
        · linarith [Real.sin_le_one t]
        · push Not at ht1; linarith [Real.sin_le ht.1])
    linarith

theorem sin_ge_deg3 {z : ℝ} (hz : 0 ≤ z) : z - z ^ 3 / 6 ≤ Real.sin z := by
  have h := mono_nonneg_from_zero (g := fun t => Real.sin t - (t - t ^ 3 / 6))
    (g' := fun t => Real.cos t - (1 - t ^ 2 / 2)) hz (by simp)
    (fun t _ => by
      have hp : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        have hd := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)
        convert hd using 1; push_cast; ring
      exact (Real.hasDerivAt_sin t).sub hp)
    (fun t _ => by linarith [one_sub_sq_div_two_le_cos t])
  linarith

theorem cos_le_one_sub_sq_add_pow_four (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    rwa [Real.cos_neg, h2, h4] at h
  · have h := mono_nonneg_from_zero (g := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (g' := fun t => Real.sin t - (t - t ^ 3 / 6)) hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
          have hd := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)
          convert hd using 1; push_cast; ring
        convert hp.sub (Real.hasDerivAt_cos t) using 1; ring)
      (fun t ht => by linarith [sin_ge_deg3 ht.1])
    linarith

theorem sin_le_deg5 {z : ℝ} (hz : 0 ≤ z) : Real.sin z ≤ z - z ^ 3 / 6 + z ^ 5 / 120 := by
  have h := mono_nonneg_from_zero (g := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (g' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) hz (by simp)
    (fun t _ => by
      have hp : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        have hd := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)
        convert hd using 1; push_cast; ring
      exact hp.sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [cos_le_one_sub_sq_add_pow_four t])
  linarith

theorem cos_ge_deg6 (z : ℝ) :
    1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 ≤ Real.cos z := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    have h6 : (-z) ^ 6 = z ^ 6 := by ring
    rwa [Real.cos_neg, h2, h4, h6] at h
  · have h := mono_nonneg_from_zero
      (g := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (g' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120)) t := by
          have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
          convert hd using 1; push_cast; ring
        convert (Real.hasDerivAt_cos t).sub hp using 1; ring)
      (fun t ht => by linarith [sin_le_deg5 ht.1])
    linarith

theorem sin_ge_deg7 {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 ≤ Real.sin z := by
  have h := mono_nonneg_from_zero
    (g := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (g' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) hz (by simp)
    (fun t _ => by
      have hp : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        have hd := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)
        convert hd using 1; push_cast; ring
      exact (Real.hasDerivAt_sin t).sub hp)
    (fun t _ => by linarith [cos_ge_deg6 t])
  linarith

theorem cos_le_deg8 (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    have h6 : (-z) ^ 6 = z ^ 6 := by ring
    have h8 : (-z) ^ 8 = z ^ 8 := by ring
    rwa [Real.cos_neg, h2, h4, h6, h8] at h
  · have h := mono_nonneg_from_zero
      (g := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
      (g' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt
            (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t := by
          have hd := ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)
          convert hd using 1; push_cast; ring
        convert hp.sub (Real.hasDerivAt_cos t) using 1; ring)
      (fun t ht => by linarith [sin_ge_deg7 ht.1])
    linarith

theorem sin_le_deg9 {z : ℝ} (hz : 0 ≤ z) :
    Real.sin z ≤ z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 := by
  have h := mono_nonneg_from_zero
    (g := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (g' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    hz (by simp)
    (fun t _ => by
      have hp : HasDerivAt
          (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) t := by
        have hd := ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)
        convert hd using 1; push_cast; ring
      exact hp.sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [cos_le_deg8 t])
  linarith

theorem cos_ge_deg10 (z : ℝ) :
    1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800 ≤
      Real.cos z := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    have h6 : (-z) ^ 6 = z ^ 6 := by ring
    have h8 : (-z) ^ 8 = z ^ 8 := by ring
    have h10 : (-z) ^ 10 = z ^ 10 := by ring
    rwa [Real.cos_neg, h2, h4, h6, h8, h10] at h
  · have h := mono_nonneg_from_zero
      (g := fun t => Real.cos t -
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
      (g' := fun t =>
        (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
      hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt
            (fun u : ℝ =>
              1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880)) t := by
          have hd := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)
          convert hd using 1; push_cast; ring
        convert (Real.hasDerivAt_cos t).sub hp using 1; ring)
      (fun t ht => by linarith [sin_le_deg9 ht.1])
    linarith

theorem sin_ge_deg11 {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 - z ^ 11 / 39916800 ≤
      Real.sin z := by
  have h := mono_nonneg_from_zero
    (g := fun t => Real.sin t -
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
    (g' := fun t => Real.cos t -
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    hz (by simp)
    (fun t _ => by
      have hp : HasDerivAt
          (fun u : ℝ =>
            u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) t := by
        have hd := (((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800)
        convert hd using 1; push_cast; ring
      exact (Real.hasDerivAt_sin t).sub hp)
    (fun t _ => by linarith [cos_ge_deg10 t])
  linarith

theorem cos_le_deg12 (z : ℝ) :
    Real.cos z ≤
      1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800 +
        z ^ 12 / 479001600 := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    have h6 : (-z) ^ 6 = z ^ 6 := by ring
    have h8 : (-z) ^ 8 = z ^ 8 := by ring
    have h10 : (-z) ^ 10 = z ^ 10 := by ring
    have h12 : (-z) ^ 12 = z ^ 12 := by ring
    rwa [Real.cos_neg, h2, h4, h6, h8, h10, h12] at h
  · have h := mono_nonneg_from_zero
      (g := fun t =>
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 +
          t ^ 12 / 479001600) - Real.cos t)
      (g' := fun t => Real.sin t -
        (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
      hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt
            (fun u : ℝ =>
              1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800 +
                u ^ 12 / 479001600)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
              t ^ 11 / 39916800)) t := by
          have hd := ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).add
            ((hasDerivAt_pow 12 t).div_const 479001600)
          convert hd using 1; push_cast; ring
        convert hp.sub (Real.hasDerivAt_cos t) using 1; ring)
      (fun t ht => by linarith [sin_ge_deg11 ht.1])
    linarith

/-! ## Section 3: Dimension-Generic Derivatives, Quadratic-Quartic & Taylor Bounds -/

/-- Direct step derivative for every dimension `d ≥ 2`:
`Ω_d'(x) = -(x / d) * Ω_{d + 2}(x)`. -/
theorem hasDerivAt_sphericalOmega_step {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    HasDerivAt (sphericalOmega d) (-(x / (d : ℝ)) * sphericalOmega (d + 2) x) x := by
  refine (hasDerivAt_sphericalOmega d x).congr_deriv ?_
  have hmul := mul_sphericalOmega_add_two hd x
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  field_simp [hd_ne]
  linarith

/-- Nonzero ladder derivative (`d ≥ 4`, `x ≠ 0`):
`Ω_d'(x) = (d - 2) * (Ω_{d - 2}(x) - Ω_d(x)) / x`. -/
theorem hasDerivAt_sphericalOmega_ne_zero {d : ℕ} (hd : 4 ≤ d) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sphericalOmega d)
      (((d - 2 : ℕ) : ℝ) * (sphericalOmega (d - 2) x - sphericalOmega d x) / x) x := by
  refine (hasDerivAt_sphericalOmega d x).congr_deriv ?_
  have hmul := mul_sphericalOmegaDeriv hd x
  field_simp [hx]
  linarith

/-- Three-term difference identity (`d ≥ 4`):
`Ω_{d - 2}(x) - Ω_d(x) = -(x² / (d * (d - 2))) * Ω_{d + 2}(x)`. -/
theorem sphericalOmega_sub_eq {d : ℕ} (hd : 4 ≤ d) (x : ℝ) :
    sphericalOmega (d - 2) x - sphericalOmega d x =
      -(x ^ 2 / ((d : ℝ) * ((d - 2 : ℕ) : ℝ))) * sphericalOmega (d + 2) x := by
  have h := sq_mul_sphericalOmega_add_two hd x
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hd2_ne : ((d - 2 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < d - 2 := by omega
    positivity
  field_simp [hd_ne, hd2_ne]
  linarith

/-- Universal quadratic-quartic sandwich for `sphericalOmega d` (`d ≥ 2`, all `x ∈ ℝ`):
`1 - x² / (2 d) ≤ Ω_d(x) ≤ 1 - x² / (2 d) + x⁴ / (8 d (d + 2))`. -/
theorem sphericalOmega_quadratic_quartic_bounds {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    1 - x ^ 2 / (2 * (d : ℝ)) ≤ sphericalOmega d x ∧
      sphericalOmega d x ≤
        1 - x ^ 2 / (2 * (d : ℝ)) + x ^ 4 / (8 * (d : ℝ) * ((d + 2 : ℕ) : ℝ)) := by
  let n : ℕ := d - 2
  have hn_add : n + 2 = d := by omega
  have hW_pos : 0 < wallisIntegral n := wallisIntegral_pos n
  have hW_ne : wallisIntegral n ≠ 0 := hW_pos.ne'
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hd2_ne : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcm0 : wallisCosMoment 0 n = wallisIntegral n := wallisCosMoment_zero n
  have hcm1 : wallisCosMoment 1 n = (1 / (d : ℝ)) * wallisIntegral n := by
    have h := wallisCosMoment_succ 0 n
    simp only [Nat.mul_zero, Nat.zero_add, hcm0, hn_add] at h
    convert h using 2
    norm_num
  have hcm2 : wallisCosMoment 2 n =
      (3 / ((d : ℝ) * ((d + 2 : ℕ) : ℝ))) * wallisIntegral n := by
    have h := wallisCosMoment_succ 1 n
    have hidx : 2 * 1 + n + 2 = d + 2 := by omega
    rw [hidx, hcm1] at h
    rw [h]
    field_simp [hd_ne, hd2_ne]
    push_cast
    ring
  have hlo_eval :
      (∫ θ in (0 : ℝ)..Real.pi, (1 - (x * Real.cos θ) ^ 2 / 2) * (Real.sin θ) ^ n) =
        (1 - x ^ 2 / (2 * (d : ℝ))) * wallisIntegral n := by
    have hcongr :
        (∫ θ in (0 : ℝ)..Real.pi, (1 - (x * Real.cos θ) ^ 2 / 2) * (Real.sin θ) ^ n) =
          ∫ θ in (0 : ℝ)..Real.pi,
            ((Real.sin θ) ^ n - (x ^ 2 / 2) * ((Real.cos θ) ^ 2 * (Real.sin θ) ^ n)) := by
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hcongr, intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    change wallisIntegral n - (x ^ 2 / 2) * wallisCosMoment 1 n = _
    rw [hcm1]
    field_simp [hd_ne]
  have hhi_eval :
      (∫ θ in (0 : ℝ)..Real.pi,
          (1 - (x * Real.cos θ) ^ 2 / 2 + (x * Real.cos θ) ^ 4 / 24) * (Real.sin θ) ^ n) =
        (1 - x ^ 2 / (2 * (d : ℝ)) + x ^ 4 / (8 * (d : ℝ) * ((d + 2 : ℕ) : ℝ))) *
          wallisIntegral n := by
    have hcongr :
        (∫ θ in (0 : ℝ)..Real.pi,
            (1 - (x * Real.cos θ) ^ 2 / 2 + (x * Real.cos θ) ^ 4 / 24) * (Real.sin θ) ^ n) =
          ∫ θ in (0 : ℝ)..Real.pi,
            (((Real.sin θ) ^ n - (x ^ 2 / 2) * ((Real.cos θ) ^ 2 * (Real.sin θ) ^ n)) +
              (x ^ 4 / 24) * ((Real.cos θ) ^ 4 * (Real.sin θ) ^ n)) := by
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hcongr, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change (wallisIntegral n - (x ^ 2 / 2) * wallisCosMoment 1 n) +
        (x ^ 4 / 24) * wallisCosMoment 2 n = _
    rw [hcm1, hcm2]
    field_simp [hd_ne, hd2_ne]
    ring
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  unfold sphericalOmega
  change 1 - x ^ 2 / (2 * (d : ℝ)) ≤
      (1 / wallisIntegral n) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n ∧
    (1 / wallisIntegral n) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n ≤
      1 - x ^ 2 / (2 * (d : ℝ)) + x ^ 4 / (8 * (d : ℝ) * ((d + 2 : ℕ) : ℝ))
  constructor
  · have hmono :
        (∫ θ in (0 : ℝ)..Real.pi, (1 - (x * Real.cos θ) ^ 2 / 2) * (Real.sin θ) ^ n) ≤
          ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n := by
      refine intervalIntegral.integral_mono_on hpi
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ hθ => ?_
      have hsn : 0 ≤ (Real.sin θ) ^ n :=
        pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) n
      exact mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x * Real.cos θ)) hsn
    have hmul := mul_le_mul_of_nonneg_left (hlo_eval ▸ hmono) (one_div_nonneg.mpr hW_pos.le)
    have hlhs : (1 / wallisIntegral n) * ((1 - x ^ 2 / (2 * (d : ℝ))) * wallisIntegral n) =
        1 - x ^ 2 / (2 * (d : ℝ)) := by field_simp [hW_ne]
    rwa [hlhs] at hmul
  · have hmono :
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ n) ≤
          ∫ θ in (0 : ℝ)..Real.pi,
            (1 - (x * Real.cos θ) ^ 2 / 2 + (x * Real.cos θ) ^ 4 / 24) * (Real.sin θ) ^ n := by
      refine intervalIntegral.integral_mono_on hpi
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ hθ => ?_
      have hsn : 0 ≤ (Real.sin θ) ^ n :=
        pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) n
      exact mul_le_mul_of_nonneg_right (cos_le_one_sub_sq_add_pow_four (x * Real.cos θ)) hsn
    have hmul := mul_le_mul_of_nonneg_left (hhi_eval ▸ hmono) (one_div_nonneg.mpr hW_pos.le)
    have hrhs : (1 / wallisIntegral n) *
        ((1 - x ^ 2 / (2 * (d : ℝ)) + x ^ 4 / (8 * (d : ℝ) * ((d + 2 : ℕ) : ℝ))) *
          wallisIntegral n) =
        1 - x ^ 2 / (2 * (d : ℝ)) + x ^ 4 / (8 * (d : ℝ) * ((d + 2 : ℕ) : ℝ)) := by
      field_simp [hW_ne]
    rwa [hrhs] at hmul

/-- General second-order Taylor remainder bound on `[y_lo, ∞)` from a uniform bound `|f'' z| ≤ M`:
`|f y - f y₀ - f' y₀ * (y - y₀)| ≤ (M / 2) * (y - y₀) ^ 2`. -/
theorem abs_taylor1_of_deriv2_le {f f' f'' : ℝ → ℝ} {y_lo y₀ y M : ℝ}
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y)
    (hdf : ∀ z : ℝ, y_lo ≤ z → HasDerivAt f (f' z) z)
    (hdf' : ∀ z : ℝ, y_lo ≤ z → HasDerivAt f' (f'' z) z)
    (hbnd : ∀ z : ℝ, y_lo ≤ z → |f'' z| ≤ M) :
    |f y - f y₀ - f' y₀ * (y - y₀)| ≤ (M / 2) * (y - y₀) ^ 2 := by
  let δ : ℝ := |y - y₀|
  have hδ_nn : 0 ≤ δ := abs_nonneg _
  let s : ℝ := if y₀ ≤ y then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul_δ : s * δ = y - y₀ := by
    dsimp [s, δ]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), one_mul]
    · push Not at h
      rw [abs_of_neg (sub_neg.mpr h)]
      ring
  have hz_mem : ∀ u ∈ Set.Icc (0 : ℝ) δ, y_lo ≤ y₀ + s * u := by
    intro u hu
    dsimp [s, δ] at *
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hu
      linarith [hu.1, hu.2]
    · push Not at h
      rw [abs_of_neg (sub_neg.mpr h)] at hu
      linarith [hu.1, hu.2]
  let G : ℝ → ℝ := fun u => f (y₀ + s * u) - f y₀ - f' y₀ * (s * u)
  let G' : ℝ → ℝ := fun u => s * (f' (y₀ + s * u) - f' y₀)
  have hGd : ∀ u ∈ Set.Icc (0 : ℝ) δ, HasDerivAt G (G' u) u := by
    intro u hu
    have hlin : HasDerivAt (fun v : ℝ => y₀ + s * v) s u := by
      have h := (hasDerivAt_const u y₀).add ((hasDerivAt_id' u).const_mul s)
      convert h using 1; ring
    have hf_u : HasDerivAt (f ∘ fun v : ℝ => y₀ + s * v) (f' (y₀ + s * u) * s) u :=
      (hdf (y₀ + s * u) (hz_mem u hu)).comp u hlin
    change HasDerivAt (fun v : ℝ => f (y₀ + s * v)) _ u at hf_u
    have hsub := (hf_u.sub (hasDerivAt_const u (f y₀))).sub
      (((hasDerivAt_id' u).const_mul s).const_mul (f' y₀))
    convert hsub using 1; dsimp [G']; ring
  have hG'd : ∀ u ∈ Set.Icc (0 : ℝ) δ, HasDerivAt G' (f'' (y₀ + s * u)) u := by
    intro u hu
    have hlin : HasDerivAt (fun v : ℝ => y₀ + s * v) s u := by
      have h := (hasDerivAt_const u y₀).add ((hasDerivAt_id' u).const_mul s)
      convert h using 1; ring
    have hf'_u : HasDerivAt (f' ∘ fun v : ℝ => y₀ + s * v) (f'' (y₀ + s * u) * s) u :=
      (hdf' (y₀ + s * u) (hz_mem u hu)).comp u hlin
    change HasDerivAt (fun v : ℝ => f' (y₀ + s * v)) _ u at hf'_u
    have hmul := (hf'_u.sub (hasDerivAt_const u (f' y₀))).const_mul s
    convert hmul using 1
    calc f'' (y₀ + s * u) = s ^ 2 * f'' (y₀ + s * u) := by rw [hs_sq, one_mul]
      _ = s * (f'' (y₀ + s * u) * s - 0) := by ring
  have hG'_ub : ∀ u ∈ Set.Icc (0 : ℝ) δ, G' u ≤ M * u := by
    intro u hu
    have h := mono_nonneg_from_zero (g := fun v => M * v - G' v)
      (g' := fun v => M - f'' (y₀ + s * v)) hu.1 (by simp [G'])
      (fun v hv => by
        have hm : HasDerivAt (fun w : ℝ => M * w) M v := by
          simpa using (hasDerivAt_id' v).const_mul M
        exact hm.sub (hG'd v ⟨hv.1, hv.2.trans hu.2⟩))
      (fun v hv => by
        have hb := (abs_le.mp (hbnd (y₀ + s * v) (hz_mem v ⟨hv.1, hv.2.trans hu.2⟩))).2
        linarith)
    linarith
  have hG'_lb : ∀ u ∈ Set.Icc (0 : ℝ) δ, -M * u ≤ G' u := by
    intro u hu
    have h := mono_nonneg_from_zero (g := fun v => G' v + M * v)
      (g' := fun v => f'' (y₀ + s * v) + M) hu.1 (by simp [G'])
      (fun v hv => by
        have hm : HasDerivAt (fun w : ℝ => M * w) M v := by
          simpa using (hasDerivAt_id' v).const_mul M
        exact (hG'd v ⟨hv.1, hv.2.trans hu.2⟩).add hm)
      (fun v hv => by
        have hb := (abs_le.mp (hbnd (y₀ + s * v) (hz_mem v ⟨hv.1, hv.2.trans hu.2⟩))).1
        linarith)
    linarith
  have hG_ub : G δ ≤ (M / 2) * δ ^ 2 := by
    have h := mono_nonneg_from_zero (g := fun v => (M / 2) * v ^ 2 - G v)
      (g' := fun v => M * v - G' v) hδ_nn (by simp [G])
      (fun v hv => by
        have hm : HasDerivAt (fun w : ℝ => (M / 2) * w ^ 2) (M * v) v := by
          have hd := (hasDerivAt_pow 2 v).const_mul (M / 2)
          convert hd using 1; push_cast; ring
        exact hm.sub (hGd v hv))
      (fun v hv => by linarith [hG'_ub v hv])
    linarith
  have hG_lb : -((M / 2) * δ ^ 2) ≤ G δ := by
    have h := mono_nonneg_from_zero (g := fun v => G v + (M / 2) * v ^ 2)
      (g' := fun v => G' v + M * v) hδ_nn (by simp [G])
      (fun v hv => by
        have hm : HasDerivAt (fun w : ℝ => (M / 2) * w ^ 2) (M * v) v := by
          have hd := (hasDerivAt_pow 2 v).const_mul (M / 2)
          convert hd using 1; push_cast; ring
        exact (hGd v hv).add hm)
      (fun v hv => by linarith [hG'_lb v hv])
    linarith
  have hGδ_eq : G δ = f y - f y₀ - f' y₀ * (y - y₀) := by
    dsimp [G]
    rw [hs_mul_δ]
    have hy_eq : y₀ + (y - y₀) = y := by ring
    rw [hy_eq]
  have hδ_sq : δ ^ 2 = (y - y₀) ^ 2 := sq_abs (y - y₀)
  rw [← hGδ_eq, ← hδ_sq]
  exact abs_le.mpr ⟨hG_lb, hG_ub⟩

/-- Global second-order Taylor remainder bound for `sphericalOmega d` (`d ≥ 2`, all `y₀, y ∈ ℝ`):
`|Ω_d(y) - Ω_d(y₀) - Ω_d'(y₀) * (y - y₀)| ≤ (y - y₀)² / (2 d)`. -/
theorem abs_sphericalOmega_taylor1_sub_le {d : ℕ} (hd : 2 ≤ d) (y₀ y : ℝ) :
    |sphericalOmega d y - sphericalOmega d y₀ - sphericalOmegaDeriv d y₀ * (y - y₀)| ≤
      (y - y₀) ^ 2 / (2 * (d : ℝ)) := by
  have h := abs_taylor1_of_deriv2_le
    (f := sphericalOmega d) (f' := sphericalOmegaDeriv d) (f'' := sphericalOmegaDeriv2 d)
    (y_lo := min y₀ y) (M := 1 / (d : ℝ))
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_sphericalOmega d z)
    (fun z _ => hasDerivAt_sphericalOmegaDeriv d z)
    (fun z _ => abs_sphericalOmegaDeriv2_le hd z)
  have hm : ((1 / (d : ℝ)) / 2) * (y - y₀) ^ 2 = (y - y₀) ^ 2 / (2 * (d : ℝ)) := by ring
  rwa [hm] at h

/-- Nonzero-center form of `abs_sphericalOmega_taylor1_sub_le` (`d ≥ 4`, `y₀ ≠ 0`). -/
theorem abs_sphericalOmega_taylor1_sub_le_of_ne_zero {d : ℕ} (hd : 4 ≤ d) {y₀ : ℝ}
    (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |sphericalOmega d y - sphericalOmega d y₀ -
        (((d - 2 : ℕ) : ℝ) * (sphericalOmega (d - 2) y₀ - sphericalOmega d y₀) / y₀) *
          (y - y₀)| ≤
      (y - y₀) ^ 2 / (2 * (d : ℝ)) := by
  have hderiv :
      sphericalOmegaDeriv d y₀ =
        ((d - 2 : ℕ) : ℝ) * (sphericalOmega (d - 2) y₀ - sphericalOmega d y₀) / y₀ := by
    have hmul := mul_sphericalOmegaDeriv hd y₀
    field_simp [hy₀]
    linarith
  rw [← hderiv]
  exact abs_sphericalOmega_taylor1_sub_le (by omega) y₀ y

/-! ## Section 4: Ultraspherical Integral Representation & Odd-Dimensional Closed Forms -/

/-- Exact 1D ultraspherical integral representation of `sphericalOmega (2 * k + 3)` for every
`k : ℕ` and `x ∈ ℝ`, obtained from the Wallis integral definition via `u = cos θ`. -/
theorem sphericalOmega_eq_ultraspherical_integral (k : ℕ) (x : ℝ) :
    sphericalOmega (2 * k + 3) x =
      (1 / wallisIntegral (2 * k + 1)) *
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k * Real.cos (x * u) := by
  unfold sphericalOmega
  have hsub_nat : 2 * k + 3 - 2 = 2 * k + 1 := by omega
  rw [hsub_nat]
  congr 1
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := Real.pi) (b := 0)
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (g := fun u => (1 - u ^ 2) ^ k * Real.cos (x * u))
    (fun θ _ => Real.hasDerivAt_cos θ)
    Real.continuous_sin.neg.continuousOn
    (by fun_prop)
  rw [Real.cos_pi, Real.cos_zero] at hsub
  rw [← hsub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h1c : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  simp only [Function.comp_apply]
  rw [h1c, ← pow_mul, pow_succ]
  ring

theorem sphericalOmega_3_eq_sinc (x : ℝ) : sphericalOmega 3 x = Real.sinc x := by
  rw [sphericalOmega_three]
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx, Real.sinc_of_ne_zero hx]

theorem mul_sphericalOmegaDeriv_3 (x : ℝ) :
    x * sphericalOmegaDeriv 3 x = Real.cos x - Real.sinc x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have h_ev : (fun u : ℝ => Real.sin u / u) =ᶠ[nhds x] sphericalOmega 3 := by
      filter_upwards [isOpen_ne.mem_nhds hx] with u hu
      rw [sphericalOmega_3_eq_sinc, Real.sinc_of_ne_zero hu]
    have hd_quot : HasDerivAt (fun u : ℝ => Real.sin u / u)
        ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx
    have hd_eq : sphericalOmegaDeriv 3 x = (Real.cos x * x - Real.sin x * 1) / x ^ 2 :=
      (hasDerivAt_sphericalOmega 3 x).unique (hd_quot.congr_of_eventuallyEq h_ev.symm)
    rw [hd_eq, Real.sinc_of_ne_zero hx]
    field_simp [hx]

theorem hasDerivAt_sinc_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.sinc ((Real.cos x - Real.sinc x) / x) x := by
  have hfun : Real.sinc = sphericalOmega 3 := funext fun u => (sphericalOmega_3_eq_sinc u).symm
  rw [hfun]
  refine (hasDerivAt_sphericalOmega 3 x).congr_deriv ?_
  have hmul := mul_sphericalOmegaDeriv_3 x
  rw [← hfun]
  field_simp [hx]
  linarith

theorem hasDerivAt_sinc_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.sinc (s * t))
      ((Real.cos (ρ * t) - Real.sinc (ρ * t)) / ρ) ρ := by
  have hfun : (fun s : ℝ => Real.sinc (s * t)) = fun s : ℝ => sphericalOmega 3 (s * t) := by
    funext s; exact (sphericalOmega_3_eq_sinc (s * t)).symm
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  refine ((hasDerivAt_sphericalOmega 3 (ρ * t)).comp ρ hlin).congr_deriv ?_
  have hmul := mul_sphericalOmegaDeriv_3 (ρ * t)
  field_simp [hρ]
  linarith

theorem abs_sinc_le_inv {x : ℝ} (hx : 0 < x) : |Real.sinc x| ≤ 1 / x := by
  rw [Real.sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hx.le

theorem abs_sinc_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |Real.sinc y - Real.sinc y₀ - ((Real.cos y₀ - Real.sinc y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 6 := by
  have hderiv : sphericalOmegaDeriv 3 y₀ = (Real.cos y₀ - Real.sinc y₀) / y₀ := by
    have hmul := mul_sphericalOmegaDeriv_3 y₀
    field_simp [hy₀]
    linarith
  have h := abs_sphericalOmega_taylor1_sub_le (d := 3) (by omega) y₀ y
  rw [sphericalOmega_3_eq_sinc, sphericalOmega_3_eq_sinc, hderiv] at h
  norm_num at h
  exact h

theorem sphericalOmega_5_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 5 x = 3 * (Real.sin x - x * Real.cos x) / x ^ 3 := by
  have h1 := mul_sphericalOmega_add_two (d := 3) (by omega) x
  have h2 := mul_sphericalOmegaDeriv_3 x
  have hsq : x ^ 2 * sphericalOmega 5 x = 3 * (Real.sinc x - Real.cos x) := by
    calc x ^ 2 * sphericalOmega 5 x
      _ = x * (x * sphericalOmega 5 x) := by ring
      _ = x * (-(3 : ℝ) * sphericalOmegaDeriv 3 x) := by rw [h1]; norm_num
      _ = -(3 : ℝ) * (x * sphericalOmegaDeriv 3 x) := by ring
      _ = 3 * (Real.sinc x - Real.cos x) := by rw [h2]; ring
  rw [Real.sinc_of_ne_zero hx] at hsq
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hsq]
  field_simp [hx]

theorem sphericalOmega_7_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 7 x =
      15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 5 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 5) (by omega) x
  rw [sphericalOmega_5_eq hx, sphericalOmega_3_eq_sinc, Real.sinc_of_ne_zero hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

theorem sphericalOmega_9_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 9 x =
      105 * ((15 - 6 * x ^ 2) * Real.sin x - x * (15 - x ^ 2) * Real.cos x) / x ^ 7 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 7) (by omega) x
  rw [sphericalOmega_7_eq hx, sphericalOmega_5_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

theorem sphericalOmega_11_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 11 x =
      945 * ((105 - 45 * x ^ 2 + x ^ 4) * Real.sin x -
        x * (105 - 10 * x ^ 2) * Real.cos x) / x ^ 9 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 9) (by omega) x
  rw [sphericalOmega_9_eq hx, sphericalOmega_7_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

theorem abs_sphericalOmega_5_le_tail {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 5 x| ≤ 3 * (x + 1) / x ^ 3 := by
  rw [sphericalOmega_5_eq hx.ne', abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (pow_pos hx 3)]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hx 3).le
  have h1 : |Real.sin x - x * Real.cos x| ≤ |Real.sin x| + |x * Real.cos x| := abs_sub _ _
  have h2 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have h3 : |x * Real.cos x| ≤ x := by
    rw [abs_mul, abs_of_pos hx]
    exact mul_le_of_le_one_right hx.le (Real.abs_cos_le_one x)
  linarith

theorem abs_sphericalOmega_7_le_tail {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 7 x| ≤ 15 * (x ^ 2 + 3 * x + 3) / x ^ 5 := by
  rw [sphericalOmega_7_eq hx.ne', abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15),
    abs_of_pos (pow_pos hx 5)]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hx 5).le
  have h1 : |(3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x| ≤
      |(3 - x ^ 2) * Real.sin x| + |3 * x * Real.cos x| := abs_sub _ _
  have h2 : |(3 - x ^ 2) * Real.sin x| ≤ x ^ 2 + 3 := by
    rw [abs_mul]
    have ha : |3 - x ^ 2| ≤ x ^ 2 + 3 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    have hb : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    nlinarith [abs_nonneg (3 - x ^ 2)]
  have h3 : |3 * x * Real.cos x| ≤ 3 * x := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hx]
    exact mul_le_of_le_one_right (by linarith) (Real.abs_cos_le_one x)
  linarith

theorem abs_sphericalOmega_9_le_tail {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 9 x| ≤ 105 * (x ^ 3 + 6 * x ^ 2 + 15 * x + 15) / x ^ 7 := by
  rw [sphericalOmega_9_eq hx.ne', abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105),
    abs_of_pos (pow_pos hx 7)]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hx 7).le
  have h1 := abs_sub ((15 - 6 * x ^ 2) * Real.sin x) (x * (15 - x ^ 2) * Real.cos x)
  have h2 : |(15 - 6 * x ^ 2) * Real.sin x| ≤ 6 * x ^ 2 + 15 := by
    rw [abs_mul]
    have ha : |15 - 6 * x ^ 2| ≤ 6 * x ^ 2 + 15 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    have hb : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    nlinarith [abs_nonneg (15 - 6 * x ^ 2)]
  have h3 : |x * (15 - x ^ 2) * Real.cos x| ≤ x ^ 3 + 15 * x := by
    rw [abs_mul, abs_mul, abs_of_pos hx]
    have ha : |15 - x ^ 2| ≤ x ^ 2 + 15 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    have hxa : x * |15 - x ^ 2| ≤ x ^ 3 + 15 * x := by
      nlinarith [mul_le_mul_of_nonneg_left ha hx.le]
    have hb : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    exact (mul_le_of_le_one_right (mul_nonneg hx.le (abs_nonneg _)) hb).trans hxa
  linarith

theorem abs_sphericalOmega_11_le_tail {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 11 x| ≤
      945 * (x ^ 4 + 10 * x ^ 3 + 45 * x ^ 2 + 105 * x + 105) / x ^ 9 := by
  rw [sphericalOmega_11_eq hx.ne', abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 945),
    abs_of_pos (pow_pos hx 9)]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hx 9).le
  have h1 := abs_sub ((105 - 45 * x ^ 2 + x ^ 4) * Real.sin x)
    (x * (105 - 10 * x ^ 2) * Real.cos x)
  have h2 : |(105 - 45 * x ^ 2 + x ^ 4) * Real.sin x| ≤ x ^ 4 + 45 * x ^ 2 + 105 := by
    rw [abs_mul]
    have ha : |105 - 45 * x ^ 2 + x ^ 4| ≤ x ^ 4 + 45 * x ^ 2 + 105 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    have hb : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    nlinarith [abs_nonneg (105 - 45 * x ^ 2 + x ^ 4)]
  have h3 : |x * (105 - 10 * x ^ 2) * Real.cos x| ≤ 10 * x ^ 3 + 105 * x := by
    rw [abs_mul, abs_mul, abs_of_pos hx]
    have ha : |105 - 10 * x ^ 2| ≤ 10 * x ^ 2 + 105 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    have hxa : x * |105 - 10 * x ^ 2| ≤ 10 * x ^ 3 + 105 * x := by
      nlinarith [mul_le_mul_of_nonneg_left ha hx.le]
    have hb : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    exact (mul_le_of_le_one_right (mul_nonneg hx.le (abs_nonneg _)) hb).trans hxa
  linarith

end

end TruthMines.Core.Geometry.SphericalBesselProfiles

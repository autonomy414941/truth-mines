import TruthMines.UnitDistanceDensity16D.SphericalTwelveProfile

/-!
# Fourteen-Dimensional Spherical Bessel Profile `Ω₁₄` and Analytic Envelopes

Builds the fourteen-dimensional radial Fourier profile `omega14` (`Ω₁₄(x) = 46080 J₆(x) / x⁶`) on
top of `TruthMines.UnitDistanceDensity16D.SphericalTwelveProfile`:

1. **Smooth Entire Definition & Integral Representation**:
   `omega14 x = J₀(x) + (12 / 7) J₂(x) + (15 / 14) J₄(x) + (10 / 21) J₆(x) + (1 / 7) J₈(x) + (2 / 77) J₁₀(x) + (1 / 462) J₁₂(x)`
   `= (1024 / (231π)) ∫₀^π cos(x cos θ) sin¹² θ dθ`.
2. **Exact Bessel Recurrences & Scale-Derivative Rung**:
   `x² Ω₁₄(x) = 120 (Ω₁₂(x) - Ω₁₀(x))`, `x⁶ Ω₁₄(x) = 46080 J₆(x)`,
   `x Ω₁₄'(x) = 12 (Ω₁₂(x) - Ω₁₄(x))`,
   `x² Ω₁₄''(x) = 120 Ω₁₀(x) - 276 Ω₁₂(x) + 156 Ω₁₄(x)`.
3. **Alternating Power Series, Near-Origin Quadratic Bound, Sextic Tail Bound, and Taylor Envelopes**:
   `|omega14 x - omega14Series M x| ≤ 720 (x² / 4)^M / (M! (M + 6)!)`,
   `|omega14 x - 1| ≤ x² / 28`, `|omega14 x| ≤ 46080 / x⁶` (`x ≥ 4`),
   and global `(1 / 4) (y - y₀)²` plus `[16, ∞)` decaying `(2 / y_lo²) (y - y₀)²` Taylor bounds.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

/-- Fourteen-dimensional spherical radial Fourier profile
`Ω₁₄(x) = J₀(x) + (12/7) J₂(x) + (15/14) J₄(x) + (10/21) J₆(x) + (1/7) J₈(x) + (2/77) J₁₀(x) + (1/462) J₁₂(x)`. -/
def omega14 (x : ℝ) : ℝ :=
  besselJ 0 x + (12 / 7 : ℝ) * besselJ 2 x + (15 / 14 : ℝ) * besselJ 4 x +
    (10 / 21 : ℝ) * besselJ 6 x + (1 / 7 : ℝ) * besselJ 8 x + (2 / 77 : ℝ) * besselJ 10 x +
    (1 / 462 : ℝ) * besselJ 12 x

/-- First derivative of `omega14`. -/
def omega14Deriv (x : ℝ) : ℝ :=
  -(1 / 7 : ℝ) * besselJ 1 x - (9 / 28 : ℝ) * besselJ 3 x - (25 / 84 : ℝ) * besselJ 5 x -
    (1 / 6 : ℝ) * besselJ 7 x - (9 / 154 : ℝ) * besselJ 9 x - (1 / 84 : ℝ) * besselJ 11 x -
    (1 / 924 : ℝ) * besselJ 13 x

/-- Second derivative of `omega14`. -/
def omega14Deriv2 (x : ℝ) : ℝ :=
  -(1 / 14 : ℝ) * besselJ 0 x - (5 / 56 : ℝ) * besselJ 2 x + (1 / 84 : ℝ) * besselJ 4 x +
    (11 / 168 : ℝ) * besselJ 6 x + (25 / 462 : ℝ) * besselJ 8 x + (43 / 1848 : ℝ) * besselJ 10 x +
    (5 / 924 : ℝ) * besselJ 12 x + (1 / 1848 : ℝ) * besselJ 14 x

@[simp] theorem omega14_zero : omega14 0 = 1 := by
  unfold omega14
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3,
      besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9,
      besselJ_succ_at_zero 11]
  ring

theorem continuous_omega14 : Continuous omega14 := by
  unfold omega14
  have c0 := continuous_besselJ 0
  have c2 := continuous_besselJ 2
  have c4 := continuous_besselJ 4
  have c6 := continuous_besselJ 6
  have c8 := continuous_besselJ 8
  have c10 := continuous_besselJ 10
  have c12 := continuous_besselJ 12
  fun_prop

/-- Exact spherical integral representation of `Ω₁₄`:
`omega14 x = (1024 / (231 * π)) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)^12`. -/
theorem omega14_eq_integral (x : ℝ) :
    omega14 x =
      (1024 / (231 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 12 := by
  have hswap := integral_cos_mul_sin_pow_two_mul 6 x
  change (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 12) =
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 12 at hswap
  rw [hswap]
  unfold omega14
  have hj0 := besselJ_two_mul_eq_integral 0 x
  have hj2 := besselJ_two_mul_eq_integral 1 x
  have hj4 := besselJ_two_mul_eq_integral 2 x
  have hj6 := besselJ_two_mul_eq_integral 3 x
  have hj8 := besselJ_two_mul_eq_integral 4 x
  have hj10 := besselJ_two_mul_eq_integral 5 x
  have hj12 := besselJ_two_mul_eq_integral 6 x
  simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    at hj0 hj2 hj4 hj6 hj8 hj10 hj12
  change besselJ 0 x + (12 / 7 : ℝ) * besselJ 2 x + (15 / 14 : ℝ) * besselJ 4 x +
    (10 / 21 : ℝ) * besselJ 6 x + (1 / 7 : ℝ) * besselJ 8 x + (2 / 77 : ℝ) * besselJ 10 x +
    (1 / 462 : ℝ) * besselJ 12 x = _
  rw [hj0, hj2, hj4, hj6, hj8, hj10, hj12]
  have hi0 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi4 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi6 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi8 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi10 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi12 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcomb :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (12 / 7 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (15 / 14 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (10 / 21 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (1 / 7 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (2 / 77 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (1 / 462 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) =
      (1024 / 231 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 12 := by
    rw [← intervalIntegral.integral_const_mul (12 / 7 : ℝ),
        ← intervalIntegral.integral_const_mul (15 / 14 : ℝ),
        ← intervalIntegral.integral_const_mul (10 / 21 : ℝ),
        ← intervalIntegral.integral_const_mul (1 / 7 : ℝ),
        ← intervalIntegral.integral_const_mul (2 / 77 : ℝ),
        ← intervalIntegral.integral_const_mul (1 / 462 : ℝ),
        ← intervalIntegral.integral_add hi0 (hi2.const_mul (12 / 7 : ℝ)),
        ← intervalIntegral.integral_add (hi0.add (hi2.const_mul (12 / 7 : ℝ)))
          (hi4.const_mul (15 / 14 : ℝ)),
        ← intervalIntegral.integral_add
          ((hi0.add (hi2.const_mul (12 / 7 : ℝ))).add (hi4.const_mul (15 / 14 : ℝ)))
          (hi6.const_mul (10 / 21 : ℝ)),
        ← intervalIntegral.integral_add
          (((hi0.add (hi2.const_mul (12 / 7 : ℝ))).add (hi4.const_mul (15 / 14 : ℝ))).add
            (hi6.const_mul (10 / 21 : ℝ)))
          (hi8.const_mul (1 / 7 : ℝ)),
        ← intervalIntegral.integral_add
          ((((hi0.add (hi2.const_mul (12 / 7 : ℝ))).add (hi4.const_mul (15 / 14 : ℝ))).add
            (hi6.const_mul (10 / 21 : ℝ))).add (hi8.const_mul (1 / 7 : ℝ)))
          (hi10.const_mul (2 / 77 : ℝ)),
        ← intervalIntegral.integral_add
          (((((hi0.add (hi2.const_mul (12 / 7 : ℝ))).add (hi4.const_mul (15 / 14 : ℝ))).add
            (hi6.const_mul (10 / 21 : ℝ))).add (hi8.const_mul (1 / 7 : ℝ))).add
            (hi10.const_mul (2 / 77 : ℝ)))
          (hi12.const_mul (1 / 462 : ℝ)),
        ← intervalIntegral.integral_const_mul (1024 / 231 : ℝ)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hc2 : Real.cos (((2 * 1 : ℕ) : ℝ) * θ) = 2 * (Real.cos θ) ^ 2 - 1 := by
      have : ((2 * 1 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
      rw [this, Real.cos_two_mul]
    have hc4 : Real.cos (((2 * 2 : ℕ) : ℝ) * θ) = 8 * (Real.cos θ) ^ 4 - 8 * (Real.cos θ) ^ 2 + 1 := by
      have : ((2 * 2 : ℕ) : ℝ) * θ = 2 * (2 * θ) := by push_cast; ring
      rw [this, Real.cos_two_mul, Real.cos_two_mul]; ring
    have hc6 : Real.cos (((2 * 3 : ℕ) : ℝ) * θ) =
        32 * (Real.cos θ) ^ 6 - 48 * (Real.cos θ) ^ 4 + 18 * (Real.cos θ) ^ 2 - 1 := by
      have harg : ((2 * 3 : ℕ) : ℝ) * θ = 2 * (2 * θ) + 2 * θ := by push_cast; ring
      have hs2 : (Real.sin (2 * θ)) ^ 2 = 1 - (Real.cos (2 * θ)) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (2 * θ)]
      rw [harg, Real.cos_add, Real.cos_two_mul (2 * θ), Real.sin_two_mul (2 * θ)]
      have hmul : 2 * Real.sin (2 * θ) * Real.cos (2 * θ) * Real.sin (2 * θ) =
          2 * Real.cos (2 * θ) * (Real.sin (2 * θ)) ^ 2 := by ring
      rw [hmul, hs2, Real.cos_two_mul θ]; ring
    have hc8 : Real.cos (((2 * 4 : ℕ) : ℝ) * θ) =
        128 * (Real.cos θ) ^ 8 - 256 * (Real.cos θ) ^ 6 + 160 * (Real.cos θ) ^ 4 -
          32 * (Real.cos θ) ^ 2 + 1 := by
      have harg : ((2 * 4 : ℕ) : ℝ) * θ = 2 * (((2 * 2 : ℕ) : ℝ) * θ) := by push_cast; ring
      rw [harg, Real.cos_two_mul, hc4]; ring
    have hc10 : Real.cos (((2 * 5 : ℕ) : ℝ) * θ) =
        512 * (Real.cos θ) ^ 10 - 1280 * (Real.cos θ) ^ 8 + 1120 * (Real.cos θ) ^ 6 -
          400 * (Real.cos θ) ^ 4 + 50 * (Real.cos θ) ^ 2 - 1 := by
      have harg : ((2 * 5 : ℕ) : ℝ) * θ = (((2 * 4 : ℕ) : ℝ) * θ) + 2 * θ := by push_cast; ring
      have hs4 : Real.sin (((2 * 4 : ℕ) : ℝ) * θ) * Real.sin (2 * θ) =
          4 * (Real.cos (2 * θ)) * (2 * (Real.cos (2 * θ)) ^ 2 - 1) * (1 - (Real.cos (2 * θ)) ^ 2) := by
        have h8 : ((2 * 4 : ℕ) : ℝ) * θ = 2 * (2 * (2 * θ)) := by push_cast; ring
        have hs22 : (Real.sin (2 * θ)) ^ 2 = 1 - (Real.cos (2 * θ)) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (2 * θ)]
        rw [h8, Real.sin_two_mul (2 * (2 * θ)), Real.sin_two_mul (2 * θ), Real.cos_two_mul (2 * θ)]
        calc 2 * (2 * Real.sin (2 * θ) * Real.cos (2 * θ)) * (2 * Real.cos (2 * θ) ^ 2 - 1) * Real.sin (2 * θ)
          _ = 4 * Real.cos (2 * θ) * (2 * Real.cos (2 * θ) ^ 2 - 1) * (Real.sin (2 * θ)) ^ 2 := by ring
          _ = 4 * Real.cos (2 * θ) * (2 * Real.cos (2 * θ) ^ 2 - 1) * (1 - Real.cos (2 * θ) ^ 2) := by rw [hs22]
      rw [harg, Real.cos_add, hs4, hc8, Real.cos_two_mul θ]
      ring
    have hc12 : Real.cos (((2 * 6 : ℕ) : ℝ) * θ) =
        2 * (Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) ^ 2 - 1 := by
      have harg : ((2 * 6 : ℕ) : ℝ) * θ = 2 * (((2 * 3 : ℕ) : ℝ) * θ) := by push_cast; ring
      rw [harg, Real.cos_two_mul]
    rw [hc12, hc2, hc4, hc6, hc8, hc10]
    ring
  calc (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (12 / 7 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (15 / 14 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (10 / 21 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (1 / 7 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (2 / 77 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (1 / 462 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ))
    _ = (1 / Real.pi) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
          (12 / 7 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
          (15 / 14 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
          (10 / 21 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
          (1 / 7 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
          (2 / 77 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
          (1 / 462 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ))) := by ring
    _ = (1 / Real.pi) * ((1024 / 231 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 12) := by rw [hcomb]
    _ = (1024 / (231 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 12 := by ring

theorem omega14_neg (x : ℝ) : omega14 (-x) = omega14 x := by
  rw [omega14_eq_integral (-x), omega14_eq_integral x]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [neg_mul, Real.cos_neg]

theorem abs_omega14_le_one (x : ℝ) : |omega14 x| ≤ 1 := by
  rw [omega14_eq_integral]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 1024 / (231 * Real.pi) := by positivity
  rw [abs_mul, abs_of_pos hc_pos]
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 12) (μ := volume) hpi.le
  have hi_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 12|) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_dom : IntervalIntegrable (fun θ => (Real.sin θ) ^ 12) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hpi.le hi_abs hi_dom fun θ _ => by
    have hnn : 0 ≤ (Real.sin θ) ^ 12 := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)
  have hwallis := integral_sin_pow_two_mul 6
  norm_num [Nat.factorial] at hwallis
  calc (1024 / (231 * Real.pi)) *
        |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 12|
    _ ≤ (1024 / (231 * Real.pi)) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 12) :=
        mul_le_mul_of_nonneg_left (habs.trans hmono) hc_pos.le
    _ = 1 := by rw [hwallis]; field_simp [hpi.ne']; ring

theorem sq_mul_omega14_eq_sub (x : ℝ) :
    x ^ 2 * omega14 x = 120 * (omega12 x - omega10 x) := by
  have r0 := mul_besselJ_add_eq 0 x
  have r2 := mul_besselJ_add_eq 2 x
  have r4 := mul_besselJ_add_eq 4 x
  have r6 := mul_besselJ_add_eq 6 x
  have r8 := mul_besselJ_add_eq 8 x
  have r10 := mul_besselJ_add_eq 10 x
  push_cast at r0 r2 r4 r6 r8 r10
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  push_cast at r1 r3 r5 r7 r9
  unfold omega14 omega12 omega10
  linarith

theorem pow_six_mul_omega14_eq_besselJ_six (x : ℝ) :
    x ^ 6 * omega14 x = 46080 * besselJ 6 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 5]
  · apply mul_left_cancel₀ hx
    have h14 := sq_mul_omega14_eq_sub x
    have h12 := pow_five_mul_omega12_eq_besselJ_five x
    have h10 := pow_four_mul_omega10_eq_besselJ_four x
    have r4 := mul_besselJ_add_eq 4 x
    push_cast at r4
    calc x * (x ^ 6 * omega14 x)
      _ = x ^ 5 * (x ^ 2 * omega14 x) := by ring
      _ = x ^ 5 * (120 * (omega12 x - omega10 x)) := by rw [h14]
      _ = 120 * (x ^ 5 * omega12 x) - 120 * x * (x ^ 4 * omega10 x) := by ring
      _ = 120 * (3840 * besselJ 5 x) - 120 * x * (384 * besselJ 4 x) := by rw [h12, h10]
      _ = 46080 * (2 * 5 * besselJ 5 x) - 46080 * x * besselJ 4 x := by ring
      _ = 46080 * (x * (besselJ 4 x + besselJ 6 x)) - 46080 * x * besselJ 4 x := by rw [← r4]
      _ = x * (46080 * besselJ 6 x) := by ring

theorem hasDerivAt_omega14 (x : ℝ) : HasDerivAt omega14 (omega14Deriv x) x := by
  unfold omega14 omega14Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  have h6 := hasDerivAt_besselJ_succ 5 x
  have h8 := hasDerivAt_besselJ_succ 7 x
  have h10 := hasDerivAt_besselJ_succ 9 x
  have h12 := hasDerivAt_besselJ_succ 11 x
  refine ((((((h0.add (h2.const_mul (12 / 7 : ℝ))).add (h4.const_mul (15 / 14 : ℝ))).add
    (h6.const_mul (10 / 21 : ℝ))).add (h8.const_mul (1 / 7 : ℝ))).add
    (h10.const_mul (2 / 77 : ℝ))).add (h12.const_mul (1 / 462 : ℝ))).congr_deriv ?_
  ring

theorem mul_omega14Deriv_eq (x : ℝ) :
    x * omega14Deriv x = 12 * (omega12 x - omega14 x) := by
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  have r11 := mul_besselJ_add_eq 11 x
  push_cast at r1 r3 r5 r7 r9 r11
  unfold omega14Deriv omega14 omega12
  linarith

theorem hasDerivAt_omega14_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega14 (s * t))
      (12 * (omega12 (ρ * t) - omega14 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega14 (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  have hid := mul_omega14Deriv_eq (ρ * t)
  have hrew : omega14Deriv (ρ * t) * t = (ρ * t * omega14Deriv (ρ * t)) / ρ := by
    field_simp [hρ]
  rw [hrew, hid]

theorem hasDerivAt_omega14Deriv (x : ℝ) : HasDerivAt omega14Deriv (omega14Deriv2 x) x := by
  unfold omega14Deriv omega14Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  have h7 := hasDerivAt_besselJ_succ 6 x
  have h9 := hasDerivAt_besselJ_succ 8 x
  have h11 := hasDerivAt_besselJ_succ 10 x
  have h13 := hasDerivAt_besselJ_succ 12 x
  refine (((((((h1.const_mul (-(1 / 7 : ℝ))).sub (h3.const_mul (9 / 28 : ℝ))).sub
    (h5.const_mul (25 / 84 : ℝ))).sub (h7.const_mul (1 / 6 : ℝ))).sub
    (h9.const_mul (9 / 154 : ℝ))).sub (h11.const_mul (1 / 84 : ℝ))).sub
    (h13.const_mul (1 / 924 : ℝ))).congr_deriv ?_
  ring

theorem sq_mul_omega14Deriv2_eq (x : ℝ) :
    x ^ 2 * omega14Deriv2 x = 120 * omega10 x - 276 * omega12 x + 156 * omega14 x := by
  have r0 := mul_besselJ_add_eq 0 x
  have r1 := mul_besselJ_add_eq 1 x
  have r2 := mul_besselJ_add_eq 2 x
  have r3 := mul_besselJ_add_eq 3 x
  have r4 := mul_besselJ_add_eq 4 x
  have r5 := mul_besselJ_add_eq 5 x
  have r6 := mul_besselJ_add_eq 6 x
  have r7 := mul_besselJ_add_eq 7 x
  have r8 := mul_besselJ_add_eq 8 x
  have r9 := mul_besselJ_add_eq 9 x
  have r10 := mul_besselJ_add_eq 10 x
  have r11 := mul_besselJ_add_eq 11 x
  have r12 := mul_besselJ_add_eq 12 x
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have rx12 : x * (x * (besselJ 12 x + besselJ 14 x)) = x * (2 * 13 * besselJ 13 x) := by rw [r12]
  unfold omega14Deriv2 omega14 omega12 omega10
  linarith

theorem integral_cos_pow_two_mul_mul_sin_pow_twelve (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 12) =
      (10395 * Real.pi / 64) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 6).factorial : ℝ))) := by
  have hfn : (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 12) =
      fun θ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 10 -
        (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 10 := by
    ext θ
    have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpow12 : (Real.sin θ) ^ 12 = (Real.sin θ) ^ 10 * (Real.sin θ) ^ 2 := by ring
    have hpowc : (Real.cos θ) ^ (2 * (m + 1)) = (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hpow12, hsc, hpowc]; ring
  have hc1 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 10) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 10) := by fun_prop
  rw [hfn, intervalIntegral.integral_sub
    (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
    integral_cos_pow_two_mul_mul_sin_pow_ten m,
    integral_cos_pow_two_mul_mul_sin_pow_ten (m + 1)]
  have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h2m2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      show m + 1 + 5 = (m + 5) + 1 by omega,
      Nat.factorial_succ (m + 5), Nat.factorial_succ (m + 4),
      Nat.factorial_succ (m + 3), Nat.factorial_succ (m + 2),
      Nat.factorial_succ (m + 1), Nat.factorial_succ m,
      pow_succ (4 : ℝ) m]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm3 : ((m + 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm4 : ((m + 3 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm5 : ((m + 4 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm6 : ((m + 5 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp [hmf, hm1, hm2, hm3, hm4, hm5, hm6, h4m]
  ring

/-- `M`-term alternating Taylor polynomial of `Ω₁₄(x)`:
`∑_{m < M} (-1)^m * 720 * (x² / 4)^m / (m! (m + 6)!)`. -/
def omega14Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 720 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 6).factorial : ℝ))

theorem abs_omega14_sub_series_le (M : ℕ) (x : ℝ) :
    |omega14 x - omega14Series M x| ≤
      720 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 6).factorial : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 1024 / (231 * Real.pi) := by positivity
  have hcont_poly : Continuous (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 12) := by
    unfold cosTaylor
    refine Continuous.mul ?_ (Real.continuous_sin.pow 12)
    refine continuous_finsetSum _ fun m _ => ?_
    fun_prop
  have hint_om : IntervalIntegrable
      (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 12) volume 0 Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 12)).intervalIntegrable 0 Real.pi
  have hint_poly : IntervalIntegrable
      (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 12) volume 0 Real.pi :=
    hcont_poly.intervalIntegrable 0 Real.pi
  have hser_eq : omega14Series M x =
      (1024 / (231 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 12 := by
    have hsum_fn : (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 12) =
        fun θ => ∑ m ∈ Finset.range M,
          ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 12) := by
      ext θ; unfold cosTaylor; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    rw [hsum_fn, intervalIntegral.integral_finsetSum]
    · unfold omega14Series
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_pow_twelve m]
      have h2mf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm6f : ((m + 6).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_mul x 2 m, div_pow]
      field_simp [hpi.ne', h2mf, hmf, hm6f, h4m]; ring
    · intro m _
      exact (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 12)).const_mul
        _).intervalIntegrable 0 Real.pi
  rw [omega14_eq_integral, hser_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_om hint_poly,
      abs_mul, abs_of_pos hc_pos]
  have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 12 -
      cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 12) hpi.le
  have hint_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 12 -
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 12|) volume 0 Real.pi :=
    (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 12)).sub hcont_poly).abs.intervalIntegrable 0 Real.pi
  have hint_dom : IntervalIntegrable
      (fun θ => (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 12)) volume 0 Real.pi :=
    (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 12)).const_mul _).intervalIntegrable
      0 Real.pi
  have hmono := intervalIntegral.integral_mono_on hpi.le hint_abs hint_dom fun θ _ => by
    have hs12 : 0 ≤ (Real.sin θ) ^ 12 := by positivity
    rw [← sub_mul, abs_mul, abs_of_nonneg hs12]
    have hb := abs_cos_sub_cosTaylor_le M (x * Real.cos θ)
    rw [mul_pow] at hb
    calc |Real.cos (x * Real.cos θ) - cosTaylor M (x * Real.cos θ)| * (Real.sin θ) ^ 12
      _ ≤ (x ^ (2 * M) * (Real.cos θ) ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            (Real.sin θ) ^ 12 := mul_le_mul_of_nonneg_right hb hs12
      _ = (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 12) := by ring
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_pow_twelve M] at hmono
  calc (1024 / (231 * Real.pi)) * |∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 12 -
          cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 12)|
    _ ≤ (1024 / (231 * Real.pi)) * ((x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
          ((10395 * Real.pi / 64) * ((2 * M).factorial : ℝ) /
            (4 ^ M * ((M.factorial : ℝ) * ((M + 6).factorial : ℝ))))) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) hc_pos.le
    _ = 720 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 6).factorial : ℝ)) := by
        have h2mf : ((2 * M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm6f : ((M + 6).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4m : (4 : ℝ) ^ M ≠ 0 := by positivity
        rw [pow_mul x 2 M, div_pow]
        field_simp [hpi.ne', h2mf, hmf, hm6f, h4m]; ring

theorem abs_omega14_sub_one_le (x : ℝ) : |omega14 x - 1| ≤ x ^ 2 / 28 := by
  have h := abs_omega14_sub_series_le 1 x
  have hser : omega14Series 1 x = 1 := by unfold omega14Series; norm_num [Nat.factorial]
  have hrem : 720 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((7 : ℕ).factorial : ℝ)) =
      x ^ 2 / 28 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

/-- Pure rational sextic tail bound `|Ω₁₄(x)| ≤ 46080 / x⁶` for all `x ≥ 4`. -/
theorem abs_omega14_le_div_pow_six {x : ℝ} (hx : 4 ≤ x) :
    |omega14 x| ≤ 46080 / x ^ 6 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx6_pos : 0 < x ^ 6 := pow_pos hx_pos 6
  have heq : omega14 x = 46080 * besselJ 6 x / x ^ 6 := by
    rw [eq_div_iff hx6_pos.ne', mul_comm, pow_six_mul_omega14_eq_besselJ_six]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 46080), abs_of_pos hx6_pos]
  calc 46080 * |besselJ 6 x| / x ^ 6
    _ ≤ 46080 * 1 / x ^ 6 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 6 x) (by norm_num))
          hx6_pos.le
    _ = 46080 / x ^ 6 := by ring

theorem abs_omega14Deriv2_le_half (x : ℝ) : |omega14Deriv2 x| ≤ 1 / 2 := by
  unfold omega14Deriv2
  have h0 := abs_besselJ_le_one 0 x
  have h2 := abs_besselJ_le_one 2 x
  have h4 := abs_besselJ_le_one 4 x
  have h6 := abs_besselJ_le_one 6 x
  have h8 := abs_besselJ_le_one 8 x
  have h10 := abs_besselJ_le_one 10 x
  have h12 := abs_besselJ_le_one 12 x
  have h14 := abs_besselJ_le_one 14 x
  rw [abs_le] at h0 h2 h4 h6 h8 h10 h12 h14 ⊢
  constructor <;> linarith

/-- Decaying `[16, ∞)` second-derivative bound `|Ω₁₄''(x)| ≤ 4 / x²`. -/
theorem abs_omega14Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega14Deriv2 x| ≤ 4 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hom10 : |omega10 x| ≤ 3 / 512 := by
    refine (abs_omega10_le_div_pow_four hx4).trans ?_
    have hx2_ge : (256 : ℝ) ≤ x ^ 2 := by nlinarith
    have : (65536 : ℝ) ≤ x ^ 4 := by nlinarith
    calc 384 / x ^ 4 ≤ 384 / 65536 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 3 / 512 := by norm_num
  have hom12 : |omega12 x| ≤ 15 / 4096 := by
    refine (abs_omega12_le_div_pow_five hx4).trans ?_
    have hx2_ge : (256 : ℝ) ≤ x ^ 2 := by nlinarith
    have hx4_ge : (65536 : ℝ) ≤ x ^ 4 := by nlinarith
    have : (1048576 : ℝ) ≤ x ^ 5 := by nlinarith
    calc 3840 / x ^ 5 ≤ 3840 / 1048576 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 15 / 4096 := by norm_num
  have hom14 : |omega14 x| ≤ 45 / 16384 := by
    refine (abs_omega14_le_div_pow_six hx4).trans ?_
    have hx2_ge : (256 : ℝ) ≤ x ^ 2 := by nlinarith
    have hx4_ge : (65536 : ℝ) ≤ x ^ 4 := by nlinarith
    have : (16777216 : ℝ) ≤ x ^ 6 := by nlinarith
    calc 46080 / x ^ 6 ≤ 46080 / 16777216 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 45 / 16384 := by norm_num
  have heq : omega14Deriv2 x = (120 * omega10 x - 276 * omega12 x + 156 * omega14 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega14Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom10 hom12 hom14 ⊢
  constructor <;> linarith

theorem abs_omega14_taylor_first_sub_le (y₀ y : ℝ) :
    |omega14 y - (omega14 y₀ + omega14Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega14 z)
    (fun z _ => hasDerivAt_omega14Deriv z)
    (fun z _ => abs_omega14Deriv2_le_half z)
  linarith

theorem abs_omega14_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega14 y - (omega14 y₀ + omega14Deriv y₀ * (y - y₀))| ≤
      (2 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 4 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega14 z)
    (fun z _ => hasDerivAt_omega14Deriv z)
    (fun z hz => (abs_omega14Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (4 / y_lo ^ 2) / 2 = 2 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity16D

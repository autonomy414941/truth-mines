import TruthMines.UnitDistanceDensity18D.SphericalSixteenProfile

/-!
# Eighteen-Dimensional Spherical Bessel Profile `Ω₁₈` and Analytic Envelopes

Builds the eighteen-dimensional radial Fourier profile `omega18` (`Ω₁₈(x) = 10321920 J₈(x) / x⁸`)
on top of `TruthMines.UnitDistanceDensity18D.SphericalSixteenProfile`:

1. **Smooth Entire Definition & Integral Representation**:
   `omega18 x = J₀(x) + (16 / 9) J₂(x) + (56 / 45) J₄(x) + (112 / 165) J₆(x) + (28 / 99) J₈(x) + (112 / 1287) J₁₀(x) + (8 / 429) J₁₂(x) + (16 / 6435) J₁₄(x) + (1 / 6435) J₁₆(x)`
   `= (32768 / (6435π)) ∫₀^π cos(x cos θ) sin¹⁶ θ dθ`.
2. **Exact Bessel Recurrences & Scale-Derivative Rung**:
   `x² Ω₁₈(x) = 224 (Ω₁₆(x) - Ω₁₄(x))`, `x⁸ Ω₁₈(x) = 10321920 J₈(x)`,
   `x Ω₁₈'(x) = 16 (Ω₁₆(x) - Ω₁₈(x))`,
   `x² Ω₁₈''(x) = 224 Ω₁₄(x) - 496 Ω₁₆(x) + 272 Ω₁₈(x)`.
3. **Alternating Power Series, Near-Origin Quadratic Bound, Octic Tail Bound, and Taylor Envelopes**:
   `|omega18 x - omega18Series M x| ≤ 40320 (x² / 4)^M / (M! (M + 8)!)`,
   `|omega18 x - 1| ≤ x² / 36`, `|omega18 x| ≤ 10321920 / x⁸` (`x ≥ 4`),
   and global `(1 / 4) (y - y₀)²` plus `[16, ∞)` decaying `(2 / y_lo²) (y - y₀)²` Taylor bounds.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

/-- Eighteen-dimensional spherical radial Fourier profile
`Ω₁₈(x) = J₀(x) + (16/9) J₂(x) + (56/45) J₄(x) + (112/165) J₆(x) + (28/99) J₈(x) + (112/1287) J₁₀(x) + (8/429) J₁₂(x) + (16/6435) J₁₄(x) + (1/6435) J₁₆(x)`. -/
def omega18 (x : ℝ) : ℝ :=
  besselJ 0 x + (16 / 9 : ℝ) * besselJ 2 x + (56 / 45 : ℝ) * besselJ 4 x +
    (112 / 165 : ℝ) * besselJ 6 x + (28 / 99 : ℝ) * besselJ 8 x + (112 / 1287 : ℝ) * besselJ 10 x +
    (8 / 429 : ℝ) * besselJ 12 x + (16 / 6435 : ℝ) * besselJ 14 x + (1 / 6435 : ℝ) * besselJ 16 x

/-- First derivative of `omega18`. -/
def omega18Deriv (x : ℝ) : ℝ :=
  -(1 / 9 : ℝ) * besselJ 1 x - (4 / 15 : ℝ) * besselJ 3 x - (28 / 99 : ℝ) * besselJ 5 x -
    (98 / 495 : ℝ) * besselJ 7 x - (14 / 143 : ℝ) * besselJ 9 x - (4 / 117 : ℝ) * besselJ 11 x -
    (4 / 495 : ℝ) * besselJ 13 x - (1 / 858 : ℝ) * besselJ 15 x - (1 / 12870 : ℝ) * besselJ 17 x

/-- Second derivative of `omega18`. -/
def omega18Deriv2 (x : ℝ) : ℝ :=
  -(1 / 18 : ℝ) * besselJ 0 x - (7 / 90 : ℝ) * besselJ 2 x - (4 / 495 : ℝ) * besselJ 4 x +
    (7 / 165 : ℝ) * besselJ 6 x + (322 / 6435 : ℝ) * besselJ 8 x +
    (41 / 1287 : ℝ) * besselJ 10 x + (28 / 2145 : ℝ) * besselJ 12 x +
    (89 / 25740 : ℝ) * besselJ 14 x + (7 / 12870 : ℝ) * besselJ 16 x +
    (1 / 25740 : ℝ) * besselJ 18 x

@[simp] theorem omega18_zero : omega18 0 = 1 := by
  unfold omega18
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3,
      besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9,
      besselJ_succ_at_zero 11, besselJ_succ_at_zero 13, besselJ_succ_at_zero 15]
  ring

theorem continuous_omega18 : Continuous omega18 := by
  unfold omega18
  have c0 := continuous_besselJ 0
  have c2 := continuous_besselJ 2
  have c4 := continuous_besselJ 4
  have c6 := continuous_besselJ 6
  have c8 := continuous_besselJ 8
  have c10 := continuous_besselJ 10
  have c12 := continuous_besselJ 12
  have c14 := continuous_besselJ 14
  have c16 := continuous_besselJ 16
  fun_prop

/-- Exact spherical integral representation of `Ω₁₈`:
`omega18 x = (32768 / (6435 * π)) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)^16`. -/
theorem omega18_eq_integral (x : ℝ) :
    omega18 x =
      (32768 / (6435 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 16 := by
  have hswap := integral_cos_mul_sin_pow_two_mul 8 x
  change (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 16) =
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 16 at hswap
  rw [hswap]
  unfold omega18
  have hj0 := besselJ_two_mul_eq_integral 0 x
  have hj2 := besselJ_two_mul_eq_integral 1 x
  have hj4 := besselJ_two_mul_eq_integral 2 x
  have hj6 := besselJ_two_mul_eq_integral 3 x
  have hj8 := besselJ_two_mul_eq_integral 4 x
  have hj10 := besselJ_two_mul_eq_integral 5 x
  have hj12 := besselJ_two_mul_eq_integral 6 x
  have hj14 := besselJ_two_mul_eq_integral 7 x
  have hj16 := besselJ_two_mul_eq_integral 8 x
  simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    at hj0 hj2 hj4 hj6 hj8 hj10 hj12 hj14 hj16
  change besselJ 0 x + (16 / 9 : ℝ) * besselJ 2 x + (56 / 45 : ℝ) * besselJ 4 x +
    (112 / 165 : ℝ) * besselJ 6 x + (28 / 99 : ℝ) * besselJ 8 x + (112 / 1287 : ℝ) * besselJ 10 x +
    (8 / 429 : ℝ) * besselJ 12 x + (16 / 6435 : ℝ) * besselJ 14 x + (1 / 6435 : ℝ) * besselJ 16 x = _
  rw [hj0, hj2, hj4, hj6, hj8, hj10, hj12, hj14, hj16]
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
  have hi14 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi16 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 8 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcomb :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (16 / 9 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (56 / 45 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (112 / 165 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (28 / 99 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (112 / 1287 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (8 / 429 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
        (16 / 6435 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) +
        (1 / 6435 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 8 : ℕ) : ℝ) * θ)) =
      (32768 / 6435 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 16 := by
    rw [← intervalIntegral.integral_const_mul (16 / 9 : ℝ),
        ← intervalIntegral.integral_const_mul (56 / 45 : ℝ),
        ← intervalIntegral.integral_const_mul (112 / 165 : ℝ),
        ← intervalIntegral.integral_const_mul (28 / 99 : ℝ),
        ← intervalIntegral.integral_const_mul (112 / 1287 : ℝ),
        ← intervalIntegral.integral_const_mul (8 / 429 : ℝ),
        ← intervalIntegral.integral_const_mul (16 / 6435 : ℝ),
        ← intervalIntegral.integral_const_mul (1 / 6435 : ℝ),
        ← intervalIntegral.integral_add hi0 (hi2.const_mul (16 / 9 : ℝ)),
        ← intervalIntegral.integral_add (hi0.add (hi2.const_mul (16 / 9 : ℝ)))
          (hi4.const_mul (56 / 45 : ℝ)),
        ← intervalIntegral.integral_add
          ((hi0.add (hi2.const_mul (16 / 9 : ℝ))).add (hi4.const_mul (56 / 45 : ℝ)))
          (hi6.const_mul (112 / 165 : ℝ)),
        ← intervalIntegral.integral_add
          (((hi0.add (hi2.const_mul (16 / 9 : ℝ))).add (hi4.const_mul (56 / 45 : ℝ))).add
            (hi6.const_mul (112 / 165 : ℝ)))
          (hi8.const_mul (28 / 99 : ℝ)),
        ← intervalIntegral.integral_add
          ((((hi0.add (hi2.const_mul (16 / 9 : ℝ))).add (hi4.const_mul (56 / 45 : ℝ))).add
            (hi6.const_mul (112 / 165 : ℝ))).add (hi8.const_mul (28 / 99 : ℝ)))
          (hi10.const_mul (112 / 1287 : ℝ)),
        ← intervalIntegral.integral_add
          (((((hi0.add (hi2.const_mul (16 / 9 : ℝ))).add (hi4.const_mul (56 / 45 : ℝ))).add
            (hi6.const_mul (112 / 165 : ℝ))).add (hi8.const_mul (28 / 99 : ℝ))).add
            (hi10.const_mul (112 / 1287 : ℝ)))
          (hi12.const_mul (8 / 429 : ℝ)),
        ← intervalIntegral.integral_add
          ((((((hi0.add (hi2.const_mul (16 / 9 : ℝ))).add (hi4.const_mul (56 / 45 : ℝ))).add
            (hi6.const_mul (112 / 165 : ℝ))).add (hi8.const_mul (28 / 99 : ℝ))).add
            (hi10.const_mul (112 / 1287 : ℝ))).add (hi12.const_mul (8 / 429 : ℝ)))
          (hi14.const_mul (16 / 6435 : ℝ)),
        ← intervalIntegral.integral_add
          (((((((hi0.add (hi2.const_mul (16 / 9 : ℝ))).add (hi4.const_mul (56 / 45 : ℝ))).add
            (hi6.const_mul (112 / 165 : ℝ))).add (hi8.const_mul (28 / 99 : ℝ))).add
            (hi10.const_mul (112 / 1287 : ℝ))).add (hi12.const_mul (8 / 429 : ℝ))).add
            (hi14.const_mul (16 / 6435 : ℝ)))
          (hi16.const_mul (1 / 6435 : ℝ)),
        ← intervalIntegral.integral_const_mul (32768 / 6435 : ℝ)]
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
        2 * Real.cos (((2 * 4 : ℕ) : ℝ) * θ) * Real.cos (2 * θ) -
          Real.cos (((2 * 3 : ℕ) : ℝ) * θ) := by
      have h10 : ((2 * 5 : ℕ) : ℝ) * θ = (((2 * 4 : ℕ) : ℝ) * θ) + 2 * θ := by push_cast; ring
      have h6 : ((2 * 3 : ℕ) : ℝ) * θ = (((2 * 4 : ℕ) : ℝ) * θ) - 2 * θ := by push_cast; ring
      rw [h10, h6, Real.cos_add, Real.cos_sub]; ring
    have hc12 : Real.cos (((2 * 6 : ℕ) : ℝ) * θ) =
        2 * (Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) ^ 2 - 1 := by
      have harg : ((2 * 6 : ℕ) : ℝ) * θ = 2 * (((2 * 3 : ℕ) : ℝ) * θ) := by push_cast; ring
      rw [harg, Real.cos_two_mul]
    have hc14 : Real.cos (((2 * 7 : ℕ) : ℝ) * θ) =
        2 * Real.cos (((2 * 6 : ℕ) : ℝ) * θ) * Real.cos (2 * θ) -
          Real.cos (((2 * 5 : ℕ) : ℝ) * θ) := by
      have h14 : ((2 * 7 : ℕ) : ℝ) * θ = (((2 * 6 : ℕ) : ℝ) * θ) + 2 * θ := by push_cast; ring
      have h10 : ((2 * 5 : ℕ) : ℝ) * θ = (((2 * 6 : ℕ) : ℝ) * θ) - 2 * θ := by push_cast; ring
      rw [h14, h10, Real.cos_add, Real.cos_sub]; ring
    have hc16 : Real.cos (((2 * 8 : ℕ) : ℝ) * θ) =
        2 * (Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) ^ 2 - 1 := by
      have harg : ((2 * 8 : ℕ) : ℝ) * θ = 2 * (((2 * 4 : ℕ) : ℝ) * θ) := by push_cast; ring
      rw [harg, Real.cos_two_mul]
    rw [hc16, hc14, hc12, hc10, hc2, hc4, hc6, hc8, Real.cos_two_mul θ]
    ring
  calc (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (16 / 9 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (56 / 45 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (112 / 165 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (28 / 99 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (112 / 1287 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (8 / 429 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
        (16 / 6435 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) +
        (1 / 6435 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 8 : ℕ) : ℝ) * θ))
    _ = (1 / Real.pi) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
          (16 / 9 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
          (56 / 45 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
          (112 / 165 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
          (28 / 99 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
          (112 / 1287 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
          (8 / 429 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
          (16 / 6435 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) +
          (1 / 6435 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 8 : ℕ) : ℝ) * θ))) := by ring
    _ = (1 / Real.pi) * ((32768 / 6435 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 16) := by rw [hcomb]
    _ = (32768 / (6435 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 16 := by ring

theorem omega18_neg (x : ℝ) : omega18 (-x) = omega18 x := by
  rw [omega18_eq_integral (-x), omega18_eq_integral x]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [neg_mul, Real.cos_neg]

theorem abs_omega18_le_one (x : ℝ) : |omega18 x| ≤ 1 := by
  rw [omega18_eq_integral]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 32768 / (6435 * Real.pi) := by positivity
  rw [abs_mul, abs_of_pos hc_pos]
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 16) (μ := volume) hpi.le
  have hi_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 16|) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_dom : IntervalIntegrable (fun θ => (Real.sin θ) ^ 16) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hpi.le hi_abs hi_dom fun θ _ => by
    have hnn : 0 ≤ (Real.sin θ) ^ 16 := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)
  have hwallis := integral_sin_pow_two_mul 8
  norm_num [Nat.factorial] at hwallis
  calc (32768 / (6435 * Real.pi)) *
        |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 16|
    _ ≤ (32768 / (6435 * Real.pi)) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 16) :=
        mul_le_mul_of_nonneg_left (habs.trans hmono) hc_pos.le
    _ = 1 := by rw [hwallis]; field_simp [hpi.ne']; ring

theorem sq_mul_omega18_eq_sub (x : ℝ) :
    x ^ 2 * omega18 x = 224 * (omega16 x - omega14 x) := by
  have r0 := mul_besselJ_add_eq 0 x
  have r2 := mul_besselJ_add_eq 2 x
  have r4 := mul_besselJ_add_eq 4 x
  have r6 := mul_besselJ_add_eq 6 x
  have r8 := mul_besselJ_add_eq 8 x
  have r10 := mul_besselJ_add_eq 10 x
  have r12 := mul_besselJ_add_eq 12 x
  have r14 := mul_besselJ_add_eq 14 x
  push_cast at r0 r2 r4 r6 r8 r10 r12 r14
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have rx12 : x * (x * (besselJ 12 x + besselJ 14 x)) = x * (2 * 13 * besselJ 13 x) := by rw [r12]
  have rx14 : x * (x * (besselJ 14 x + besselJ 16 x)) = x * (2 * 15 * besselJ 15 x) := by rw [r14]
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  have r11 := mul_besselJ_add_eq 11 x
  have r13 := mul_besselJ_add_eq 13 x
  push_cast at r1 r3 r5 r7 r9 r11 r13
  unfold omega18 omega16 omega14
  linarith

theorem pow_eight_mul_omega18_eq_besselJ_eight (x : ℝ) :
    x ^ 8 * omega18 x = 10321920 * besselJ 8 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 7]
  · apply mul_left_cancel₀ hx
    have h18 := sq_mul_omega18_eq_sub x
    have h16 := pow_seven_mul_omega16_eq_besselJ_seven x
    have h14 := pow_six_mul_omega14_eq_besselJ_six x
    have r6 := mul_besselJ_add_eq 6 x
    push_cast at r6
    calc x * (x ^ 8 * omega18 x)
      _ = x ^ 7 * (x ^ 2 * omega18 x) := by ring
      _ = x ^ 7 * (224 * (omega16 x - omega14 x)) := by rw [h18]
      _ = 224 * (x ^ 7 * omega16 x) - 224 * x * (x ^ 6 * omega14 x) := by ring
      _ = 224 * (645120 * besselJ 7 x) - 224 * x * (46080 * besselJ 6 x) := by rw [h16, h14]
      _ = 10321920 * (2 * 7 * besselJ 7 x) - 10321920 * x * besselJ 6 x := by ring
      _ = 10321920 * (x * (besselJ 6 x + besselJ 8 x)) - 10321920 * x * besselJ 6 x := by rw [← r6]
      _ = x * (10321920 * besselJ 8 x) := by ring

theorem hasDerivAt_omega18 (x : ℝ) : HasDerivAt omega18 (omega18Deriv x) x := by
  unfold omega18 omega18Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  have h6 := hasDerivAt_besselJ_succ 5 x
  have h8 := hasDerivAt_besselJ_succ 7 x
  have h10 := hasDerivAt_besselJ_succ 9 x
  have h12 := hasDerivAt_besselJ_succ 11 x
  have h14 := hasDerivAt_besselJ_succ 13 x
  have h16 := hasDerivAt_besselJ_succ 15 x
  refine ((((((((h0.add (h2.const_mul (16 / 9 : ℝ))).add (h4.const_mul (56 / 45 : ℝ))).add
    (h6.const_mul (112 / 165 : ℝ))).add (h8.const_mul (28 / 99 : ℝ))).add
    (h10.const_mul (112 / 1287 : ℝ))).add (h12.const_mul (8 / 429 : ℝ))).add
    (h14.const_mul (16 / 6435 : ℝ))).add (h16.const_mul (1 / 6435 : ℝ))).congr_deriv ?_
  ring

theorem mul_omega18Deriv_eq (x : ℝ) :
    x * omega18Deriv x = 16 * (omega16 x - omega18 x) := by
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  have r11 := mul_besselJ_add_eq 11 x
  have r13 := mul_besselJ_add_eq 13 x
  have r15 := mul_besselJ_add_eq 15 x
  push_cast at r1 r3 r5 r7 r9 r11 r13 r15
  unfold omega18Deriv omega18 omega16
  linarith

theorem hasDerivAt_omega18_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega18 (s * t))
      (16 * (omega16 (ρ * t) - omega18 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega18 (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  have hid := mul_omega18Deriv_eq (ρ * t)
  have hrew : omega18Deriv (ρ * t) * t = (ρ * t * omega18Deriv (ρ * t)) / ρ := by
    field_simp [hρ]
  rw [hrew, hid]

theorem hasDerivAt_omega18Deriv (x : ℝ) : HasDerivAt omega18Deriv (omega18Deriv2 x) x := by
  unfold omega18Deriv omega18Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  have h7 := hasDerivAt_besselJ_succ 6 x
  have h9 := hasDerivAt_besselJ_succ 8 x
  have h11 := hasDerivAt_besselJ_succ 10 x
  have h13 := hasDerivAt_besselJ_succ 12 x
  have h15 := hasDerivAt_besselJ_succ 14 x
  have h17 := hasDerivAt_besselJ_succ 16 x
  refine (((((((((h1.const_mul (-(1 / 9 : ℝ))).sub (h3.const_mul (4 / 15 : ℝ))).sub
    (h5.const_mul (28 / 99 : ℝ))).sub (h7.const_mul (98 / 495 : ℝ))).sub
    (h9.const_mul (14 / 143 : ℝ))).sub (h11.const_mul (4 / 117 : ℝ))).sub
    (h13.const_mul (4 / 495 : ℝ))).sub (h15.const_mul (1 / 858 : ℝ))).sub
    (h17.const_mul (1 / 12870 : ℝ))).congr_deriv ?_
  ring

theorem sq_mul_omega18Deriv2_eq (x : ℝ) :
    x ^ 2 * omega18Deriv2 x = 224 * omega14 x - 496 * omega16 x + 272 * omega18 x := by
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
  have r13 := mul_besselJ_add_eq 13 x
  have r14 := mul_besselJ_add_eq 14 x
  have r15 := mul_besselJ_add_eq 15 x
  have r16 := mul_besselJ_add_eq 16 x
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have rx12 : x * (x * (besselJ 12 x + besselJ 14 x)) = x * (2 * 13 * besselJ 13 x) := by rw [r12]
  have rx14 : x * (x * (besselJ 14 x + besselJ 16 x)) = x * (2 * 15 * besselJ 15 x) := by rw [r14]
  have rx16 : x * (x * (besselJ 16 x + besselJ 18 x)) = x * (2 * 17 * besselJ 17 x) := by rw [r16]
  unfold omega18Deriv2 omega18 omega16 omega14
  linarith

theorem integral_cos_pow_two_mul_mul_sin_pow_sixteen (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 16) =
      (2027025 * Real.pi / 256) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 8).factorial : ℝ))) := by
  have hfn : (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 16) =
      fun θ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 14 -
        (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 14 := by
    ext θ
    have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpow16 : (Real.sin θ) ^ 16 = (Real.sin θ) ^ 14 * (Real.sin θ) ^ 2 := by ring
    have hpowc : (Real.cos θ) ^ (2 * (m + 1)) = (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hpow16, hsc, hpowc]; ring
  have hc1 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 14) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 14) := by fun_prop
  rw [hfn, intervalIntegral.integral_sub
    (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
    integral_cos_pow_two_mul_mul_sin_pow_fourteen m,
    integral_cos_pow_two_mul_mul_sin_pow_fourteen (m + 1)]
  have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h2m2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      show m + 1 + 7 = (m + 7) + 1 by omega,
      Nat.factorial_succ (m + 7), Nat.factorial_succ (m + 6),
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
  have hm7 : ((m + 6 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm8 : ((m + 7 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp [hmf, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, h4m]
  ring

/-- `M`-term alternating Taylor polynomial of `Ω₁₈(x)`:
`∑_{m < M} (-1)^m * 40320 * (x² / 4)^m / (m! (m + 8)!)`. -/
def omega18Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 40320 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 8).factorial : ℝ))

theorem abs_omega18_sub_series_le (M : ℕ) (x : ℝ) :
    |omega18 x - omega18Series M x| ≤
      40320 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 8).factorial : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 32768 / (6435 * Real.pi) := by positivity
  have hcont_poly : Continuous (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 16) := by
    unfold cosTaylor
    refine Continuous.mul ?_ (Real.continuous_sin.pow 16)
    refine continuous_finsetSum _ fun m _ => ?_
    fun_prop
  have hint_om : IntervalIntegrable
      (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 16) volume 0 Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 16)).intervalIntegrable 0 Real.pi
  have hint_poly : IntervalIntegrable
      (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 16) volume 0 Real.pi :=
    hcont_poly.intervalIntegrable 0 Real.pi
  have hser_eq : omega18Series M x =
      (32768 / (6435 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 16 := by
    have hsum_fn : (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 16) =
        fun θ => ∑ m ∈ Finset.range M,
          ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 16) := by
      ext θ; unfold cosTaylor; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    rw [hsum_fn, intervalIntegral.integral_finsetSum]
    · unfold omega18Series
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_pow_sixteen m]
      have h2mf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm8f : ((m + 8).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_mul x 2 m, div_pow]
      field_simp [hpi.ne', h2mf, hmf, hm8f, h4m]; ring
    · intro m _
      exact (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 16)).const_mul
        _).intervalIntegrable 0 Real.pi
  rw [omega18_eq_integral, hser_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_om hint_poly,
      abs_mul, abs_of_pos hc_pos]
  have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 16 -
      cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 16) hpi.le
  have hint_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 16 -
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 16|) volume 0 Real.pi :=
    (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 16)).sub hcont_poly).abs.intervalIntegrable 0 Real.pi
  have hint_dom : IntervalIntegrable
      (fun θ => (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 16)) volume 0 Real.pi :=
    (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 16)).const_mul _).intervalIntegrable
      0 Real.pi
  have hmono := intervalIntegral.integral_mono_on hpi.le hint_abs hint_dom fun θ _ => by
    have hs16 : 0 ≤ (Real.sin θ) ^ 16 := by positivity
    rw [← sub_mul, abs_mul, abs_of_nonneg hs16]
    have hb := abs_cos_sub_cosTaylor_le M (x * Real.cos θ)
    rw [mul_pow] at hb
    calc |Real.cos (x * Real.cos θ) - cosTaylor M (x * Real.cos θ)| * (Real.sin θ) ^ 16
      _ ≤ (x ^ (2 * M) * (Real.cos θ) ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            (Real.sin θ) ^ 16 := mul_le_mul_of_nonneg_right hb hs16
      _ = (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 16) := by ring
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_pow_sixteen M] at hmono
  calc (32768 / (6435 * Real.pi)) * |∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 16 -
          cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 16)|
    _ ≤ (32768 / (6435 * Real.pi)) * ((x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
          ((2027025 * Real.pi / 256) * ((2 * M).factorial : ℝ) /
            (4 ^ M * ((M.factorial : ℝ) * ((M + 8).factorial : ℝ))))) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) hc_pos.le
    _ = 40320 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 8).factorial : ℝ)) := by
        have h2mf : ((2 * M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm8f : ((M + 8).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4m : (4 : ℝ) ^ M ≠ 0 := by positivity
        rw [pow_mul x 2 M, div_pow]
        field_simp [hpi.ne', h2mf, hmf, hm8f, h4m]; ring

theorem abs_omega18_sub_one_le (x : ℝ) : |omega18 x - 1| ≤ x ^ 2 / 36 := by
  have h := abs_omega18_sub_series_le 1 x
  have hser : omega18Series 1 x = 1 := by unfold omega18Series; norm_num [Nat.factorial]
  have hrem : 40320 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((9 : ℕ).factorial : ℝ)) =
      x ^ 2 / 36 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

/-- Pure rational octic tail bound `|Ω₁₈(x)| ≤ 10321920 / x⁸` for all `x ≥ 4`. -/
theorem abs_omega18_le_div_pow_eight {x : ℝ} (hx : 4 ≤ x) :
    |omega18 x| ≤ 10321920 / x ^ 8 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx8_pos : 0 < x ^ 8 := pow_pos hx_pos 8
  have heq : omega18 x = 10321920 * besselJ 8 x / x ^ 8 := by
    rw [eq_div_iff hx8_pos.ne', mul_comm, pow_eight_mul_omega18_eq_besselJ_eight]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10321920), abs_of_pos hx8_pos]
  calc 10321920 * |besselJ 8 x| / x ^ 8
    _ ≤ 10321920 * 1 / x ^ 8 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 8 x) (by norm_num))
          hx8_pos.le
    _ = 10321920 / x ^ 8 := by ring

theorem abs_omega18Deriv2_le_half (x : ℝ) : |omega18Deriv2 x| ≤ 1 / 2 := by
  unfold omega18Deriv2
  have h0 := abs_besselJ_le_one 0 x
  have h2 := abs_besselJ_le_one 2 x
  have h4 := abs_besselJ_le_one 4 x
  have h6 := abs_besselJ_le_one 6 x
  have h8 := abs_besselJ_le_one 8 x
  have h10 := abs_besselJ_le_one 10 x
  have h12 := abs_besselJ_le_one 12 x
  have h14 := abs_besselJ_le_one 14 x
  have h16 := abs_besselJ_le_one 16 x
  have h18 := abs_besselJ_le_one 18 x
  rw [abs_le] at h0 h2 h4 h6 h8 h10 h12 h14 h16 h18 ⊢
  constructor <;> linarith

/-- Decaying `[16, ∞)` second-derivative bound `|Ω₁₈''(x)| ≤ 4 / x²`. -/
theorem abs_omega18Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega18Deriv2 x| ≤ 4 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hom14 : |omega14 x| ≤ 45 / 16384 := by
    refine (abs_omega14_le_div_pow_six hx4).trans ?_
    have : (16777216 : ℝ) ≤ x ^ 6 := by
      calc (16777216 : ℝ) = 16 ^ 6 := by norm_num
        _ ≤ x ^ 6 := pow_le_pow_left₀ (by norm_num) hx 6
    calc 46080 / x ^ 6 ≤ 46080 / 16777216 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 45 / 16384 := by norm_num
  have hom16 : |omega16 x| ≤ 315 / 131072 := by
    refine (abs_omega16_le_div_pow_seven hx4).trans ?_
    have : (268435456 : ℝ) ≤ x ^ 7 := by
      calc (268435456 : ℝ) = 16 ^ 7 := by norm_num
        _ ≤ x ^ 7 := pow_le_pow_left₀ (by norm_num) hx 7
    calc 645120 / x ^ 7 ≤ 645120 / 268435456 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 315 / 131072 := by norm_num
  have hom18 : |omega18 x| ≤ 315 / 131072 := by
    refine (abs_omega18_le_div_pow_eight hx4).trans ?_
    have : (4294967296 : ℝ) ≤ x ^ 8 := by
      calc (4294967296 : ℝ) = 16 ^ 8 := by norm_num
        _ ≤ x ^ 8 := pow_le_pow_left₀ (by norm_num) hx 8
    calc 10321920 / x ^ 8 ≤ 10321920 / 4294967296 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 315 / 131072 := by norm_num
  have heq : omega18Deriv2 x = (224 * omega14 x - 496 * omega16 x + 272 * omega18 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega18Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom14 hom16 hom18 ⊢
  constructor <;> linarith

theorem abs_omega18_taylor_first_sub_le (y₀ y : ℝ) :
    |omega18 y - (omega18 y₀ + omega18Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega18 z)
    (fun z _ => hasDerivAt_omega18Deriv z)
    (fun z _ => abs_omega18Deriv2_le_half z)
  linarith

theorem abs_omega18_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega18 y - (omega18 y₀ + omega18Deriv y₀ * (y - y₀))| ≤
      (2 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 4 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega18 z)
    (fun z _ => hasDerivAt_omega18Deriv z)
    (fun z hz => (abs_omega18Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (4 / y_lo ^ 2) / 2 = 2 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity18D

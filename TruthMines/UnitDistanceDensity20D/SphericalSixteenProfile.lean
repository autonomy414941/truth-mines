import TruthMines.UnitDistanceDensity20D.SphericalFourteenProfile

/-!
# Sixteen-Dimensional Spherical Bessel Profile `Ω₁₆` and Analytic Envelopes

Builds the sixteen-dimensional radial Fourier profile `omega16` (`Ω₁₆(x) = 645120 J₇(x) / x⁷`) on
top of `TruthMines.UnitDistanceDensity20D.SphericalFourteenProfile`:

1. **Smooth Entire Definition & Integral Representation**:
   `omega16 x = J₀(x) + (7 / 4) J₂(x) + (7 / 6) J₄(x) + (7 / 12) J₆(x) + (7 / 33) J₈(x) + (7 / 132) J₁₀(x) + (7 / 858) J₁₂(x) + (1 / 1716) J₁₄(x)`
   `= (2048 / (429π)) ∫₀^π cos(x cos θ) sin¹⁴ θ dθ`.
2. **Exact Bessel Recurrences & Scale-Derivative Rung**:
   `x² Ω₁₆(x) = 168 (Ω₁₄(x) - Ω₁₂(x))`, `x⁷ Ω₁₆(x) = 645120 J₇(x)`,
   `x Ω₁₆'(x) = 14 (Ω₁₄(x) - Ω₁₆(x))`,
   `x² Ω₁₆''(x) = 168 Ω₁₂(x) - 378 Ω₁₄(x) + 210 Ω₁₆(x)`.
3. **Alternating Power Series, Near-Origin Quadratic Bound, Septic Tail Bound, and Taylor Envelopes**:
   `|omega16 x - omega16Series M x| ≤ 5040 (x² / 4)^M / (M! (M + 7)!)`,
   `|omega16 x - 1| ≤ x² / 32`, `|omega16 x| ≤ 645120 / x⁷` (`x ≥ 4`),
   and global `(1 / 4) (y - y₀)²` plus `[16, ∞)` decaying `(2 / y_lo²) (y - y₀)²` Taylor bounds.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

/-- Sixteen-dimensional spherical radial Fourier profile
`Ω₁₆(x) = J₀(x) + (7/4) J₂(x) + (7/6) J₄(x) + (7/12) J₆(x) + (7/33) J₈(x) + (7/132) J₁₀(x) + (7/858) J₁₂(x) + (1/1716) J₁₄(x)`. -/
def omega16 (x : ℝ) : ℝ :=
  besselJ 0 x + (7 / 4 : ℝ) * besselJ 2 x + (7 / 6 : ℝ) * besselJ 4 x +
    (7 / 12 : ℝ) * besselJ 6 x + (7 / 33 : ℝ) * besselJ 8 x + (7 / 132 : ℝ) * besselJ 10 x +
    (7 / 858 : ℝ) * besselJ 12 x + (1 / 1716 : ℝ) * besselJ 14 x

/-- First derivative of `omega16`. -/
def omega16Deriv (x : ℝ) : ℝ :=
  -(1 / 8 : ℝ) * besselJ 1 x - (7 / 24 : ℝ) * besselJ 3 x - (7 / 24 : ℝ) * besselJ 5 x -
    (49 / 264 : ℝ) * besselJ 7 x - (7 / 88 : ℝ) * besselJ 9 x - (7 / 312 : ℝ) * besselJ 11 x -
    (1 / 264 : ℝ) * besselJ 13 x - (1 / 3432 : ℝ) * besselJ 15 x

/-- Second derivative of `omega16` (note the `J₄` term cancels identically). -/
def omega16Deriv2 (x : ℝ) : ℝ :=
  -(1 / 16 : ℝ) * besselJ 0 x - (1 / 12 : ℝ) * besselJ 2 x +
    (7 / 132 : ℝ) * besselJ 6 x + (7 / 132 : ℝ) * besselJ 8 x +
    (49 / 1716 : ℝ) * besselJ 10 x + (4 / 429 : ℝ) * besselJ 12 x +
    (1 / 572 : ℝ) * besselJ 14 x + (1 / 6864 : ℝ) * besselJ 16 x

@[simp] theorem omega16_zero : omega16 0 = 1 := by
  unfold omega16
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3,
      besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9,
      besselJ_succ_at_zero 11, besselJ_succ_at_zero 13]
  ring

theorem continuous_omega16 : Continuous omega16 := by
  unfold omega16
  have c0 := continuous_besselJ 0
  have c2 := continuous_besselJ 2
  have c4 := continuous_besselJ 4
  have c6 := continuous_besselJ 6
  have c8 := continuous_besselJ 8
  have c10 := continuous_besselJ 10
  have c12 := continuous_besselJ 12
  have c14 := continuous_besselJ 14
  fun_prop

/-- Exact spherical integral representation of `Ω₁₆`:
`omega16 x = (2048 / (429 * π)) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)^14`. -/
theorem omega16_eq_integral (x : ℝ) :
    omega16 x =
      (2048 / (429 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 14 := by
  have hswap := integral_cos_mul_sin_pow_two_mul 7 x
  change (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 14) =
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 14 at hswap
  rw [hswap]
  unfold omega16
  have hj0 := besselJ_two_mul_eq_integral 0 x
  have hj2 := besselJ_two_mul_eq_integral 1 x
  have hj4 := besselJ_two_mul_eq_integral 2 x
  have hj6 := besselJ_two_mul_eq_integral 3 x
  have hj8 := besselJ_two_mul_eq_integral 4 x
  have hj10 := besselJ_two_mul_eq_integral 5 x
  have hj12 := besselJ_two_mul_eq_integral 6 x
  have hj14 := besselJ_two_mul_eq_integral 7 x
  simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    at hj0 hj2 hj4 hj6 hj8 hj10 hj12 hj14
  change besselJ 0 x + (7 / 4 : ℝ) * besselJ 2 x + (7 / 6 : ℝ) * besselJ 4 x +
    (7 / 12 : ℝ) * besselJ 6 x + (7 / 33 : ℝ) * besselJ 8 x + (7 / 132 : ℝ) * besselJ 10 x +
    (7 / 858 : ℝ) * besselJ 12 x + (1 / 1716 : ℝ) * besselJ 14 x = _
  rw [hj0, hj2, hj4, hj6, hj8, hj10, hj12, hj14]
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
  have hcomb :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (7 / 4 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (7 / 6 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (7 / 12 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (7 / 33 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (7 / 132 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (7 / 858 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
        (1 / 1716 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) =
      (2048 / 429 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 14 := by
    rw [← intervalIntegral.integral_const_mul (7 / 4 : ℝ),
        ← intervalIntegral.integral_const_mul (7 / 6 : ℝ),
        ← intervalIntegral.integral_const_mul (7 / 12 : ℝ),
        ← intervalIntegral.integral_const_mul (7 / 33 : ℝ),
        ← intervalIntegral.integral_const_mul (7 / 132 : ℝ),
        ← intervalIntegral.integral_const_mul (7 / 858 : ℝ),
        ← intervalIntegral.integral_const_mul (1 / 1716 : ℝ),
        ← intervalIntegral.integral_add hi0 (hi2.const_mul (7 / 4 : ℝ)),
        ← intervalIntegral.integral_add (hi0.add (hi2.const_mul (7 / 4 : ℝ)))
          (hi4.const_mul (7 / 6 : ℝ)),
        ← intervalIntegral.integral_add
          ((hi0.add (hi2.const_mul (7 / 4 : ℝ))).add (hi4.const_mul (7 / 6 : ℝ)))
          (hi6.const_mul (7 / 12 : ℝ)),
        ← intervalIntegral.integral_add
          (((hi0.add (hi2.const_mul (7 / 4 : ℝ))).add (hi4.const_mul (7 / 6 : ℝ))).add
            (hi6.const_mul (7 / 12 : ℝ)))
          (hi8.const_mul (7 / 33 : ℝ)),
        ← intervalIntegral.integral_add
          ((((hi0.add (hi2.const_mul (7 / 4 : ℝ))).add (hi4.const_mul (7 / 6 : ℝ))).add
            (hi6.const_mul (7 / 12 : ℝ))).add (hi8.const_mul (7 / 33 : ℝ)))
          (hi10.const_mul (7 / 132 : ℝ)),
        ← intervalIntegral.integral_add
          (((((hi0.add (hi2.const_mul (7 / 4 : ℝ))).add (hi4.const_mul (7 / 6 : ℝ))).add
            (hi6.const_mul (7 / 12 : ℝ))).add (hi8.const_mul (7 / 33 : ℝ))).add
            (hi10.const_mul (7 / 132 : ℝ)))
          (hi12.const_mul (7 / 858 : ℝ)),
        ← intervalIntegral.integral_add
          ((((((hi0.add (hi2.const_mul (7 / 4 : ℝ))).add (hi4.const_mul (7 / 6 : ℝ))).add
            (hi6.const_mul (7 / 12 : ℝ))).add (hi8.const_mul (7 / 33 : ℝ))).add
            (hi10.const_mul (7 / 132 : ℝ))).add (hi12.const_mul (7 / 858 : ℝ)))
          (hi14.const_mul (1 / 1716 : ℝ)),
        ← intervalIntegral.integral_const_mul (2048 / 429 : ℝ)]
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
    rw [hc14, hc12, hc10, hc2, hc4, hc6, hc8, Real.cos_two_mul θ]
    ring
  calc (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (7 / 4 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (7 / 6 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (7 / 12 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (7 / 33 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (7 / 132 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (7 / 858 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
        (1 / 1716 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ))
    _ = (1 / Real.pi) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
          (7 / 4 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
          (7 / 6 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
          (7 / 12 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
          (7 / 33 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
          (7 / 132 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
          (7 / 858 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
          (1 / 1716 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ))) := by ring
    _ = (1 / Real.pi) * ((2048 / 429 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 14) := by rw [hcomb]
    _ = (2048 / (429 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 14 := by ring

theorem omega16_neg (x : ℝ) : omega16 (-x) = omega16 x := by
  rw [omega16_eq_integral (-x), omega16_eq_integral x]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [neg_mul, Real.cos_neg]

theorem abs_omega16_le_one (x : ℝ) : |omega16 x| ≤ 1 := by
  rw [omega16_eq_integral]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 2048 / (429 * Real.pi) := by positivity
  rw [abs_mul, abs_of_pos hc_pos]
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 14) (μ := volume) hpi.le
  have hi_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 14|) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_dom : IntervalIntegrable (fun θ => (Real.sin θ) ^ 14) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hpi.le hi_abs hi_dom fun θ _ => by
    have hnn : 0 ≤ (Real.sin θ) ^ 14 := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)
  have hwallis := integral_sin_pow_two_mul 7
  norm_num [Nat.factorial] at hwallis
  calc (2048 / (429 * Real.pi)) *
        |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 14|
    _ ≤ (2048 / (429 * Real.pi)) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 14) :=
        mul_le_mul_of_nonneg_left (habs.trans hmono) hc_pos.le
    _ = 1 := by rw [hwallis]; field_simp [hpi.ne']; ring

theorem sq_mul_omega16_eq_sub (x : ℝ) :
    x ^ 2 * omega16 x = 168 * (omega14 x - omega12 x) := by
  have r0 := mul_besselJ_add_eq 0 x
  have r2 := mul_besselJ_add_eq 2 x
  have r4 := mul_besselJ_add_eq 4 x
  have r6 := mul_besselJ_add_eq 6 x
  have r8 := mul_besselJ_add_eq 8 x
  have r10 := mul_besselJ_add_eq 10 x
  have r12 := mul_besselJ_add_eq 12 x
  push_cast at r0 r2 r4 r6 r8 r10 r12
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have rx12 : x * (x * (besselJ 12 x + besselJ 14 x)) = x * (2 * 13 * besselJ 13 x) := by rw [r12]
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  have r11 := mul_besselJ_add_eq 11 x
  push_cast at r1 r3 r5 r7 r9 r11
  unfold omega16 omega14 omega12
  linarith

theorem pow_seven_mul_omega16_eq_besselJ_seven (x : ℝ) :
    x ^ 7 * omega16 x = 645120 * besselJ 7 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 6]
  · apply mul_left_cancel₀ hx
    have h16 := sq_mul_omega16_eq_sub x
    have h14 := pow_six_mul_omega14_eq_besselJ_six x
    have h12 := pow_five_mul_omega12_eq_besselJ_five x
    have r5 := mul_besselJ_add_eq 5 x
    push_cast at r5
    calc x * (x ^ 7 * omega16 x)
      _ = x ^ 6 * (x ^ 2 * omega16 x) := by ring
      _ = x ^ 6 * (168 * (omega14 x - omega12 x)) := by rw [h16]
      _ = 168 * (x ^ 6 * omega14 x) - 168 * x * (x ^ 5 * omega12 x) := by ring
      _ = 168 * (46080 * besselJ 6 x) - 168 * x * (3840 * besselJ 5 x) := by rw [h14, h12]
      _ = 645120 * (2 * 6 * besselJ 6 x) - 645120 * x * besselJ 5 x := by ring
      _ = 645120 * (x * (besselJ 5 x + besselJ 7 x)) - 645120 * x * besselJ 5 x := by rw [← r5]
      _ = x * (645120 * besselJ 7 x) := by ring

theorem hasDerivAt_omega16 (x : ℝ) : HasDerivAt omega16 (omega16Deriv x) x := by
  unfold omega16 omega16Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  have h6 := hasDerivAt_besselJ_succ 5 x
  have h8 := hasDerivAt_besselJ_succ 7 x
  have h10 := hasDerivAt_besselJ_succ 9 x
  have h12 := hasDerivAt_besselJ_succ 11 x
  have h14 := hasDerivAt_besselJ_succ 13 x
  refine (((((((h0.add (h2.const_mul (7 / 4 : ℝ))).add (h4.const_mul (7 / 6 : ℝ))).add
    (h6.const_mul (7 / 12 : ℝ))).add (h8.const_mul (7 / 33 : ℝ))).add
    (h10.const_mul (7 / 132 : ℝ))).add (h12.const_mul (7 / 858 : ℝ))).add
    (h14.const_mul (1 / 1716 : ℝ))).congr_deriv ?_
  ring

theorem mul_omega16Deriv_eq (x : ℝ) :
    x * omega16Deriv x = 14 * (omega14 x - omega16 x) := by
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  have r11 := mul_besselJ_add_eq 11 x
  have r13 := mul_besselJ_add_eq 13 x
  push_cast at r1 r3 r5 r7 r9 r11 r13
  unfold omega16Deriv omega16 omega14
  linarith

theorem hasDerivAt_omega16_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega16 (s * t))
      (14 * (omega14 (ρ * t) - omega16 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega16 (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  have hid := mul_omega16Deriv_eq (ρ * t)
  have hrew : omega16Deriv (ρ * t) * t = (ρ * t * omega16Deriv (ρ * t)) / ρ := by
    field_simp [hρ]
  rw [hrew, hid]

theorem hasDerivAt_omega16Deriv (x : ℝ) : HasDerivAt omega16Deriv (omega16Deriv2 x) x := by
  unfold omega16Deriv omega16Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  have h7 := hasDerivAt_besselJ_succ 6 x
  have h9 := hasDerivAt_besselJ_succ 8 x
  have h11 := hasDerivAt_besselJ_succ 10 x
  have h13 := hasDerivAt_besselJ_succ 12 x
  have h15 := hasDerivAt_besselJ_succ 14 x
  refine ((((((((h1.const_mul (-(1 / 8 : ℝ))).sub (h3.const_mul (7 / 24 : ℝ))).sub
    (h5.const_mul (7 / 24 : ℝ))).sub (h7.const_mul (49 / 264 : ℝ))).sub
    (h9.const_mul (7 / 88 : ℝ))).sub (h11.const_mul (7 / 312 : ℝ))).sub
    (h13.const_mul (1 / 264 : ℝ))).sub (h15.const_mul (1 / 3432 : ℝ))).congr_deriv ?_
  ring

theorem sq_mul_omega16Deriv2_eq (x : ℝ) :
    x ^ 2 * omega16Deriv2 x = 168 * omega12 x - 378 * omega14 x + 210 * omega16 x := by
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
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have rx12 : x * (x * (besselJ 12 x + besselJ 14 x)) = x * (2 * 13 * besselJ 13 x) := by rw [r12]
  have rx14 : x * (x * (besselJ 14 x + besselJ 16 x)) = x * (2 * 15 * besselJ 15 x) := by rw [r14]
  unfold omega16Deriv2 omega16 omega14 omega12
  linarith

theorem integral_cos_pow_two_mul_mul_sin_pow_fourteen (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 14) =
      (135135 * Real.pi / 128) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 7).factorial : ℝ))) := by
  have hfn : (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 14) =
      fun θ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 12 -
        (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 12 := by
    ext θ
    have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpow14 : (Real.sin θ) ^ 14 = (Real.sin θ) ^ 12 * (Real.sin θ) ^ 2 := by ring
    have hpowc : (Real.cos θ) ^ (2 * (m + 1)) = (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hpow14, hsc, hpowc]; ring
  have hc1 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 12) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 12) := by fun_prop
  rw [hfn, intervalIntegral.integral_sub
    (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
    integral_cos_pow_two_mul_mul_sin_pow_twelve m,
    integral_cos_pow_two_mul_mul_sin_pow_twelve (m + 1)]
  have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h2m2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      show m + 1 + 6 = (m + 6) + 1 by omega,
      Nat.factorial_succ (m + 6), Nat.factorial_succ (m + 5),
      Nat.factorial_succ (m + 4), Nat.factorial_succ (m + 3),
      Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m,
      pow_succ (4 : ℝ) m]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm3 : ((m + 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm4 : ((m + 3 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm5 : ((m + 4 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm6 : ((m + 5 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm7 : ((m + 6 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp [hmf, hm1, hm2, hm3, hm4, hm5, hm6, hm7, h4m]
  ring

/-- `M`-term alternating Taylor polynomial of `Ω₁₆(x)`:
`∑_{m < M} (-1)^m * 5040 * (x² / 4)^m / (m! (m + 7)!)`. -/
def omega16Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 5040 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 7).factorial : ℝ))

theorem abs_omega16_sub_series_le (M : ℕ) (x : ℝ) :
    |omega16 x - omega16Series M x| ≤
      5040 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 7).factorial : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 2048 / (429 * Real.pi) := by positivity
  have hcont_poly : Continuous (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 14) := by
    unfold cosTaylor
    refine Continuous.mul ?_ (Real.continuous_sin.pow 14)
    refine continuous_finsetSum _ fun m _ => ?_
    fun_prop
  have hint_om : IntervalIntegrable
      (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 14) volume 0 Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 14)).intervalIntegrable 0 Real.pi
  have hint_poly : IntervalIntegrable
      (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 14) volume 0 Real.pi :=
    hcont_poly.intervalIntegrable 0 Real.pi
  have hser_eq : omega16Series M x =
      (2048 / (429 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 14 := by
    have hsum_fn : (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 14) =
        fun θ => ∑ m ∈ Finset.range M,
          ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 14) := by
      ext θ; unfold cosTaylor; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    rw [hsum_fn, intervalIntegral.integral_finsetSum]
    · unfold omega16Series
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_pow_fourteen m]
      have h2mf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm7f : ((m + 7).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_mul x 2 m, div_pow]
      field_simp [hpi.ne', h2mf, hmf, hm7f, h4m]; ring
    · intro m _
      exact (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 14)).const_mul
        _).intervalIntegrable 0 Real.pi
  rw [omega16_eq_integral, hser_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_om hint_poly,
      abs_mul, abs_of_pos hc_pos]
  have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 14 -
      cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 14) hpi.le
  have hint_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 14 -
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 14|) volume 0 Real.pi :=
    (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 14)).sub hcont_poly).abs.intervalIntegrable 0 Real.pi
  have hint_dom : IntervalIntegrable
      (fun θ => (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 14)) volume 0 Real.pi :=
    (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 14)).const_mul _).intervalIntegrable
      0 Real.pi
  have hmono := intervalIntegral.integral_mono_on hpi.le hint_abs hint_dom fun θ _ => by
    have hs14 : 0 ≤ (Real.sin θ) ^ 14 := by positivity
    rw [← sub_mul, abs_mul, abs_of_nonneg hs14]
    have hb := abs_cos_sub_cosTaylor_le M (x * Real.cos θ)
    rw [mul_pow] at hb
    calc |Real.cos (x * Real.cos θ) - cosTaylor M (x * Real.cos θ)| * (Real.sin θ) ^ 14
      _ ≤ (x ^ (2 * M) * (Real.cos θ) ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            (Real.sin θ) ^ 14 := mul_le_mul_of_nonneg_right hb hs14
      _ = (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 14) := by ring
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_pow_fourteen M] at hmono
  calc (2048 / (429 * Real.pi)) * |∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 14 -
          cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 14)|
    _ ≤ (2048 / (429 * Real.pi)) * ((x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
          ((135135 * Real.pi / 128) * ((2 * M).factorial : ℝ) /
            (4 ^ M * ((M.factorial : ℝ) * ((M + 7).factorial : ℝ))))) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) hc_pos.le
    _ = 5040 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 7).factorial : ℝ)) := by
        have h2mf : ((2 * M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm7f : ((M + 7).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4m : (4 : ℝ) ^ M ≠ 0 := by positivity
        rw [pow_mul x 2 M, div_pow]
        field_simp [hpi.ne', h2mf, hmf, hm7f, h4m]; ring

theorem abs_omega16_sub_one_le (x : ℝ) : |omega16 x - 1| ≤ x ^ 2 / 32 := by
  have h := abs_omega16_sub_series_le 1 x
  have hser : omega16Series 1 x = 1 := by unfold omega16Series; norm_num [Nat.factorial]
  have hrem : 5040 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((8 : ℕ).factorial : ℝ)) =
      x ^ 2 / 32 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

/-- Pure rational septic tail bound `|Ω₁₆(x)| ≤ 645120 / x⁷` for all `x ≥ 4`. -/
theorem abs_omega16_le_div_pow_seven {x : ℝ} (hx : 4 ≤ x) :
    |omega16 x| ≤ 645120 / x ^ 7 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx7_pos : 0 < x ^ 7 := pow_pos hx_pos 7
  have heq : omega16 x = 645120 * besselJ 7 x / x ^ 7 := by
    rw [eq_div_iff hx7_pos.ne', mul_comm, pow_seven_mul_omega16_eq_besselJ_seven]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 645120), abs_of_pos hx7_pos]
  calc 645120 * |besselJ 7 x| / x ^ 7
    _ ≤ 645120 * 1 / x ^ 7 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 7 x) (by norm_num))
          hx7_pos.le
    _ = 645120 / x ^ 7 := by ring

theorem abs_omega16Deriv2_le_half (x : ℝ) : |omega16Deriv2 x| ≤ 1 / 2 := by
  unfold omega16Deriv2
  have h0 := abs_besselJ_le_one 0 x
  have h2 := abs_besselJ_le_one 2 x
  have h6 := abs_besselJ_le_one 6 x
  have h8 := abs_besselJ_le_one 8 x
  have h10 := abs_besselJ_le_one 10 x
  have h12 := abs_besselJ_le_one 12 x
  have h14 := abs_besselJ_le_one 14 x
  have h16 := abs_besselJ_le_one 16 x
  rw [abs_le] at h0 h2 h6 h8 h10 h12 h14 h16 ⊢
  constructor <;> linarith

/-- Decaying `[16, ∞)` second-derivative bound `|Ω₁₆''(x)| ≤ 4 / x²`. -/
theorem abs_omega16Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega16Deriv2 x| ≤ 4 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hom12 : |omega12 x| ≤ 15 / 4096 := by
    refine (abs_omega12_le_div_pow_five hx4).trans ?_
    have : (1048576 : ℝ) ≤ x ^ 5 := by
      calc (1048576 : ℝ) = 16 ^ 5 := by norm_num
        _ ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
    calc 3840 / x ^ 5 ≤ 3840 / 1048576 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 15 / 4096 := by norm_num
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
  have heq : omega16Deriv2 x = (168 * omega12 x - 378 * omega14 x + 210 * omega16 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega16Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom12 hom14 hom16 ⊢
  constructor <;> linarith

theorem abs_omega16_taylor_first_sub_le (y₀ y : ℝ) :
    |omega16 y - (omega16 y₀ + omega16Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega16 z)
    (fun z _ => hasDerivAt_omega16Deriv z)
    (fun z _ => abs_omega16Deriv2_le_half z)
  linarith

theorem abs_omega16_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega16 y - (omega16 y₀ + omega16Deriv y₀ * (y - y₀))| ≤
      (2 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 4 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega16 z)
    (fun z _ => hasDerivAt_omega16Deriv z)
    (fun z hz => (abs_omega16Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (4 / y_lo ^ 2) / 2 = 2 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity20D

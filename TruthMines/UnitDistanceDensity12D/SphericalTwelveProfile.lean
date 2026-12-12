import TruthMines.UnitDistanceDensity12D.SphericalProfiles

/-!
# Twelve-Dimensional Spherical Bessel Profile `Ω₁₂` and Analytic Envelopes

Builds the twelve-dimensional radial Fourier profile `omega12` (`Ω₁₂(x) = 3840 J₅(x) / x⁵`) on top
of `TruthMines.UnitDistanceDensity12D.SphericalProfiles`:

1. **Smooth Entire Definition & Integral Representation**:
   `omega12 x = J₀(x) + (5 / 3) J₂(x) + (20 / 21) J₄(x) + (5 / 14) J₆(x) + (5 / 63) J₈(x) + (1 / 126) J₁₀(x)`
   `= (256 / (63π)) ∫₀^π cos(x cos θ) sin¹⁰ θ dθ`.
2. **Exact Bessel Recurrences & Scale-Derivative Rung**:
   `x² Ω₁₂(x) = 80 (Ω₁₀(x) - Ω₈(x))`, `x⁵ Ω₁₂(x) = 3840 J₅(x)`,
   `x Ω₁₂'(x) = 10 (Ω₁₀(x) - Ω₁₂(x))`,
   `x² Ω₁₂''(x) = 80 Ω₈(x) - 190 Ω₁₀(x) + 110 Ω₁₂(x)`.
3. **Alternating Power Series, Near-Origin Quadratic Bound, Quintic Tail Bound, and Taylor Envelopes**:
   `|omega12 x - omega12Series M x| ≤ 120 (x² / 4)^M / (M! (M + 5)!)`,
   `|omega12 x - 1| ≤ x² / 24`, `|omega12 x| ≤ 3840 / x⁵` (`x ≥ 4`),
   and global `(1 / 4) (y - y₀)²` plus `[16, ∞)` decaying `(1 / y_lo²) (y - y₀)²` Taylor bounds.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

/-- Twelve-dimensional spherical radial Fourier profile
`Ω₁₂(x) = J₀(x) + (5/3) J₂(x) + (20/21) J₄(x) + (5/14) J₆(x) + (5/63) J₈(x) + (1/126) J₁₀(x)`. -/
def omega12 (x : ℝ) : ℝ :=
  besselJ 0 x + (5 / 3 : ℝ) * besselJ 2 x + (20 / 21 : ℝ) * besselJ 4 x +
    (5 / 14 : ℝ) * besselJ 6 x + (5 / 63 : ℝ) * besselJ 8 x + (1 / 126 : ℝ) * besselJ 10 x

/-- First derivative of `omega12`. -/
def omega12Deriv (x : ℝ) : ℝ :=
  -(1 / 6 : ℝ) * besselJ 1 x - (5 / 14 : ℝ) * besselJ 3 x - (25 / 84 : ℝ) * besselJ 5 x -
    (5 / 36 : ℝ) * besselJ 7 x - (1 / 28 : ℝ) * besselJ 9 x - (1 / 252 : ℝ) * besselJ 11 x

/-- Second derivative of `omega12`. -/
def omega12Deriv2 (x : ℝ) : ℝ :=
  -(1 / 12 : ℝ) * besselJ 0 x - (2 / 21 : ℝ) * besselJ 2 x + (5 / 168 : ℝ) * besselJ 4 x +
    (5 / 63 : ℝ) * besselJ 6 x + (13 / 252 : ℝ) * besselJ 8 x + (1 / 63 : ℝ) * besselJ 10 x +
    (1 / 504 : ℝ) * besselJ 12 x

@[simp] theorem omega12_zero : omega12 0 = 1 := by
  unfold omega12
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3,
      besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9]
  ring

theorem continuous_omega12 : Continuous omega12 := by
  unfold omega12
  have c0 := continuous_besselJ 0
  have c2 := continuous_besselJ 2
  have c4 := continuous_besselJ 4
  have c6 := continuous_besselJ 6
  have c8 := continuous_besselJ 8
  have c10 := continuous_besselJ 10
  fun_prop

/-- Exact spherical integral representation of `Ω₁₂`:
`omega12 x = (256 / (63 * π)) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)^10`. -/
theorem omega12_eq_integral (x : ℝ) :
    omega12 x =
      (256 / (63 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 10 := by
  have hswap := integral_cos_mul_sin_pow_two_mul 5 x
  change (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 10) =
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 10 at hswap
  rw [hswap]
  unfold omega12
  have hj0 := besselJ_two_mul_eq_integral 0 x
  have hj2 := besselJ_two_mul_eq_integral 1 x
  have hj4 := besselJ_two_mul_eq_integral 2 x
  have hj6 := besselJ_two_mul_eq_integral 3 x
  have hj8 := besselJ_two_mul_eq_integral 4 x
  have hj10 := besselJ_two_mul_eq_integral 5 x
  simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    at hj0 hj2 hj4 hj6 hj8 hj10
  change besselJ 0 x + (5 / 3 : ℝ) * besselJ 2 x + (20 / 21 : ℝ) * besselJ 4 x +
    (5 / 14 : ℝ) * besselJ 6 x + (5 / 63 : ℝ) * besselJ 8 x + (1 / 126 : ℝ) * besselJ 10 x = _
  rw [hj0, hj2, hj4, hj6, hj8, hj10]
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
  have hcomb :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (5 / 3 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (20 / 21 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (5 / 14 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (5 / 63 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (1 / 126 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) =
      (256 / 63 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 10 := by
    rw [← intervalIntegral.integral_const_mul (5 / 3 : ℝ),
        ← intervalIntegral.integral_const_mul (20 / 21 : ℝ),
        ← intervalIntegral.integral_const_mul (5 / 14 : ℝ),
        ← intervalIntegral.integral_const_mul (5 / 63 : ℝ),
        ← intervalIntegral.integral_const_mul (1 / 126 : ℝ),
        ← intervalIntegral.integral_add hi0 (hi2.const_mul (5 / 3 : ℝ)),
        ← intervalIntegral.integral_add (hi0.add (hi2.const_mul (5 / 3 : ℝ)))
          (hi4.const_mul (20 / 21 : ℝ)),
        ← intervalIntegral.integral_add
          ((hi0.add (hi2.const_mul (5 / 3 : ℝ))).add (hi4.const_mul (20 / 21 : ℝ)))
          (hi6.const_mul (5 / 14 : ℝ)),
        ← intervalIntegral.integral_add
          (((hi0.add (hi2.const_mul (5 / 3 : ℝ))).add (hi4.const_mul (20 / 21 : ℝ))).add
            (hi6.const_mul (5 / 14 : ℝ)))
          (hi8.const_mul (5 / 63 : ℝ)),
        ← intervalIntegral.integral_add
          ((((hi0.add (hi2.const_mul (5 / 3 : ℝ))).add (hi4.const_mul (20 / 21 : ℝ))).add
            (hi6.const_mul (5 / 14 : ℝ))).add (hi8.const_mul (5 / 63 : ℝ)))
          (hi10.const_mul (1 / 126 : ℝ)),
        ← intervalIntegral.integral_const_mul (256 / 63 : ℝ)]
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
    rw [hc2, hc4, hc6, hc8, hc10]
    ring
  calc (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (5 / 3 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (20 / 21 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (5 / 14 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (5 / 63 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (1 / 126 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ))
    _ = (1 / Real.pi) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
          (5 / 3 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
          (20 / 21 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
          (5 / 14 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
          (5 / 63 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
          (1 / 126 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ))) := by ring
    _ = (1 / Real.pi) * ((256 / 63 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 10) := by rw [hcomb]
    _ = (256 / (63 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 10 := by ring

theorem omega12_neg (x : ℝ) : omega12 (-x) = omega12 x := by
  rw [omega12_eq_integral (-x), omega12_eq_integral x]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [neg_mul, Real.cos_neg]

theorem abs_omega12_le_one (x : ℝ) : |omega12 x| ≤ 1 := by
  rw [omega12_eq_integral]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 256 / (63 * Real.pi) := by positivity
  rw [abs_mul, abs_of_pos hc_pos]
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 10) (μ := volume) hpi.le
  have hi_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 10|) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_dom : IntervalIntegrable (fun θ => (Real.sin θ) ^ 10) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hpi.le hi_abs hi_dom fun θ _ => by
    have hnn : 0 ≤ (Real.sin θ) ^ 10 := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)
  have hwallis := integral_sin_pow_two_mul 5
  norm_num [Nat.factorial] at hwallis
  calc (256 / (63 * Real.pi)) *
        |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 10|
    _ ≤ (256 / (63 * Real.pi)) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 10) :=
        mul_le_mul_of_nonneg_left (habs.trans hmono) hc_pos.le
    _ = 1 := by rw [hwallis]; field_simp [hpi.ne']; ring

theorem sq_mul_omega12_eq_sub (x : ℝ) :
    x ^ 2 * omega12 x = 80 * (omega10 x - omega8 x) := by
  have r0 := mul_besselJ_add_eq 0 x
  have r2 := mul_besselJ_add_eq 2 x
  have r4 := mul_besselJ_add_eq 4 x
  have r6 := mul_besselJ_add_eq 6 x
  have r8 := mul_besselJ_add_eq 8 x
  push_cast at r0 r2 r4 r6 r8
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  push_cast at r1 r3 r5 r7
  unfold omega12 omega10 omega8
  linarith

theorem pow_five_mul_omega12_eq_besselJ_five (x : ℝ) :
    x ^ 5 * omega12 x = 3840 * besselJ 5 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 4]
  · apply mul_left_cancel₀ hx
    have h12 := sq_mul_omega12_eq_sub x
    have h10 := pow_four_mul_omega10_eq_besselJ_four x
    have h8 := cube_mul_omega8_eq_fortyeight_besselJ_three x
    have r3 := mul_besselJ_add_eq 3 x
    push_cast at r3
    calc x * (x ^ 5 * omega12 x)
      _ = x ^ 4 * (x ^ 2 * omega12 x) := by ring
      _ = x ^ 4 * (80 * (omega10 x - omega8 x)) := by rw [h12]
      _ = 80 * (x ^ 4 * omega10 x) - 80 * x * (x ^ 3 * omega8 x) := by ring
      _ = 80 * (384 * besselJ 4 x) - 80 * x * (48 * besselJ 3 x) := by rw [h10, h8]
      _ = 3840 * (2 * 4 * besselJ 4 x) - 3840 * x * besselJ 3 x := by ring
      _ = 3840 * (x * (besselJ 3 x + besselJ 5 x)) - 3840 * x * besselJ 3 x := by rw [← r3]
      _ = x * (3840 * besselJ 5 x) := by ring

theorem hasDerivAt_omega12 (x : ℝ) : HasDerivAt omega12 (omega12Deriv x) x := by
  unfold omega12 omega12Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  have h6 := hasDerivAt_besselJ_succ 5 x
  have h8 := hasDerivAt_besselJ_succ 7 x
  have h10 := hasDerivAt_besselJ_succ 9 x
  refine (((((h0.add (h2.const_mul (5 / 3 : ℝ))).add (h4.const_mul (20 / 21 : ℝ))).add
    (h6.const_mul (5 / 14 : ℝ))).add (h8.const_mul (5 / 63 : ℝ))).add
    (h10.const_mul (1 / 126 : ℝ))).congr_deriv ?_
  ring

theorem mul_omega12Deriv_eq (x : ℝ) :
    x * omega12Deriv x = 10 * (omega10 x - omega12 x) := by
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  push_cast at r1 r3 r5 r7 r9
  unfold omega12Deriv omega12 omega10
  linarith

theorem hasDerivAt_omega12_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega12 (s * t))
      (10 * (omega10 (ρ * t) - omega12 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega12 (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  have hid := mul_omega12Deriv_eq (ρ * t)
  have hrew : omega12Deriv (ρ * t) * t = (ρ * t * omega12Deriv (ρ * t)) / ρ := by
    field_simp [hρ]
  rw [hrew, hid]

theorem hasDerivAt_omega12Deriv (x : ℝ) : HasDerivAt omega12Deriv (omega12Deriv2 x) x := by
  unfold omega12Deriv omega12Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  have h7 := hasDerivAt_besselJ_succ 6 x
  have h9 := hasDerivAt_besselJ_succ 8 x
  have h11 := hasDerivAt_besselJ_succ 10 x
  refine ((((((h1.const_mul (-(1 / 6 : ℝ))).sub (h3.const_mul (5 / 14 : ℝ))).sub
    (h5.const_mul (25 / 84 : ℝ))).sub (h7.const_mul (5 / 36 : ℝ))).sub
    (h9.const_mul (1 / 28 : ℝ))).sub (h11.const_mul (1 / 252 : ℝ))).congr_deriv ?_
  ring

theorem sq_mul_omega12Deriv2_eq (x : ℝ) :
    x ^ 2 * omega12Deriv2 x = 80 * omega8 x - 190 * omega10 x + 110 * omega12 x := by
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
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  unfold omega12Deriv2 omega12 omega10 omega8
  linarith

theorem integral_cos_pow_two_mul_mul_sin_pow_ten (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 10) =
      (945 * Real.pi / 32) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 5).factorial : ℝ))) := by
  have hfn : (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 10) =
      fun θ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 8 -
        (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 8 := by
    ext θ
    have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpow10 : (Real.sin θ) ^ 10 = (Real.sin θ) ^ 8 * (Real.sin θ) ^ 2 := by ring
    have hpowc : (Real.cos θ) ^ (2 * (m + 1)) = (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hpow10, hsc, hpowc]; ring
  have hc1 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 8) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 8) := by fun_prop
  rw [hfn, intervalIntegral.integral_sub
    (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
    integral_cos_pow_two_mul_mul_sin_pow_eight m,
    integral_cos_pow_two_mul_mul_sin_pow_eight (m + 1)]
  have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h2m2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      show m + 1 + 4 = (m + 4) + 1 by omega,
      Nat.factorial_succ (m + 4), Nat.factorial_succ (m + 3),
      Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m,
      pow_succ (4 : ℝ) m]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm3 : ((m + 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm4 : ((m + 3 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm5 : ((m + 4 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp [hmf, hm1, hm2, hm3, hm4, hm5, h4m]
  ring

/-- `M`-term alternating Taylor polynomial of `Ω₁₂(x)`:
`∑_{m < M} (-1)^m * 120 * (x² / 4)^m / (m! (m + 5)!)`. -/
def omega12Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 120 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 5).factorial : ℝ))

theorem abs_omega12_sub_series_le (M : ℕ) (x : ℝ) :
    |omega12 x - omega12Series M x| ≤
      120 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 5).factorial : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 256 / (63 * Real.pi) := by positivity
  have hcont_poly : Continuous (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 10) := by
    unfold cosTaylor
    refine Continuous.mul ?_ (Real.continuous_sin.pow 10)
    refine continuous_finsetSum _ fun m _ => ?_
    fun_prop
  have hint_om : IntervalIntegrable
      (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 10) volume 0 Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 10)).intervalIntegrable 0 Real.pi
  have hint_poly : IntervalIntegrable
      (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 10) volume 0 Real.pi :=
    hcont_poly.intervalIntegrable 0 Real.pi
  have hser_eq : omega12Series M x =
      (256 / (63 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 10 := by
    have hsum_fn : (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 10) =
        fun θ => ∑ m ∈ Finset.range M,
          ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 10) := by
      ext θ; unfold cosTaylor; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    rw [hsum_fn, intervalIntegral.integral_finsetSum]
    · unfold omega12Series
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_pow_ten m]
      have h2mf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm5f : ((m + 5).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_mul x 2 m, div_pow]
      field_simp [hpi.ne', h2mf, hmf, hm5f, h4m]; ring
    · intro m _
      exact (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 10)).const_mul
        _).intervalIntegrable 0 Real.pi
  rw [omega12_eq_integral, hser_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_om hint_poly,
      abs_mul, abs_of_pos hc_pos]
  have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 10 -
      cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 10) hpi.le
  have hint_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 10 -
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 10|) volume 0 Real.pi :=
    (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 10)).sub hcont_poly).abs.intervalIntegrable 0 Real.pi
  have hint_dom : IntervalIntegrable
      (fun θ => (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 10)) volume 0 Real.pi :=
    (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 10)).const_mul _).intervalIntegrable
      0 Real.pi
  have hmono := intervalIntegral.integral_mono_on hpi.le hint_abs hint_dom fun θ _ => by
    have hs10 : 0 ≤ (Real.sin θ) ^ 10 := by positivity
    rw [← sub_mul, abs_mul, abs_of_nonneg hs10]
    have hb := abs_cos_sub_cosTaylor_le M (x * Real.cos θ)
    rw [mul_pow] at hb
    calc |Real.cos (x * Real.cos θ) - cosTaylor M (x * Real.cos θ)| * (Real.sin θ) ^ 10
      _ ≤ (x ^ (2 * M) * (Real.cos θ) ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            (Real.sin θ) ^ 10 := mul_le_mul_of_nonneg_right hb hs10
      _ = (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 10) := by ring
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_pow_ten M] at hmono
  calc (256 / (63 * Real.pi)) * |∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 10 -
          cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 10)|
    _ ≤ (256 / (63 * Real.pi)) * ((x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
          ((945 * Real.pi / 32) * ((2 * M).factorial : ℝ) /
            (4 ^ M * ((M.factorial : ℝ) * ((M + 5).factorial : ℝ))))) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) hc_pos.le
    _ = 120 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 5).factorial : ℝ)) := by
        have h2mf : ((2 * M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm5f : ((M + 5).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4m : (4 : ℝ) ^ M ≠ 0 := by positivity
        rw [pow_mul x 2 M, div_pow]
        field_simp [hpi.ne', h2mf, hmf, hm5f, h4m]; ring

theorem abs_omega12_sub_one_le (x : ℝ) : |omega12 x - 1| ≤ x ^ 2 / 24 := by
  have h := abs_omega12_sub_series_le 1 x
  have hser : omega12Series 1 x = 1 := by unfold omega12Series; norm_num [Nat.factorial]
  have hrem : 120 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((6 : ℕ).factorial : ℝ)) =
      x ^ 2 / 24 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

/-- Pure rational quintic tail bound `|Ω₁₂(x)| ≤ 3840 / x⁵` for all `x ≥ 4`. -/
theorem abs_omega12_le_div_pow_five {x : ℝ} (hx : 4 ≤ x) :
    |omega12 x| ≤ 3840 / x ^ 5 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx5_pos : 0 < x ^ 5 := pow_pos hx_pos 5
  have heq : omega12 x = 3840 * besselJ 5 x / x ^ 5 := by
    rw [eq_div_iff hx5_pos.ne', mul_comm, pow_five_mul_omega12_eq_besselJ_five]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3840), abs_of_pos hx5_pos]
  calc 3840 * |besselJ 5 x| / x ^ 5
    _ ≤ 3840 * 1 / x ^ 5 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 5 x) (by norm_num))
          hx5_pos.le
    _ = 3840 / x ^ 5 := by ring

theorem abs_omega12Deriv2_le_half (x : ℝ) : |omega12Deriv2 x| ≤ 1 / 2 := by
  unfold omega12Deriv2
  have h0 := abs_besselJ_le_one 0 x
  have h2 := abs_besselJ_le_one 2 x
  have h4 := abs_besselJ_le_one 4 x
  have h6 := abs_besselJ_le_one 6 x
  have h8 := abs_besselJ_le_one 8 x
  have h10 := abs_besselJ_le_one 10 x
  have h12 := abs_besselJ_le_one 12 x
  rw [abs_le] at h0 h2 h4 h6 h8 h10 h12 ⊢
  constructor <;> linarith

/-- Tighter `[16, ∞)` second-derivative decay `|Ω₁₂''(x)| ≤ 2 / x²`. -/
theorem abs_omega12Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega12Deriv2 x| ≤ 2 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hom8 : |omega8 x| ≤ 3 / 512 := by
    refine (abs_omega8_le_twentyfour_div_cube hx4).trans ?_
    have : (4096 : ℝ) ≤ x ^ 3 := by nlinarith
    calc 24 / x ^ 3 ≤ 24 / 4096 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 3 / 512 := by norm_num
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
  have heq : omega12Deriv2 x = (80 * omega8 x - 190 * omega10 x + 110 * omega12 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega12Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom8 hom10 hom12 ⊢
  constructor <;> linarith

theorem abs_omega12_taylor_first_sub_le (y₀ y : ℝ) :
    |omega12 y - (omega12 y₀ + omega12Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega12 z)
    (fun z _ => hasDerivAt_omega12Deriv z)
    (fun z _ => abs_omega12Deriv2_le_half z)
  linarith

theorem abs_omega12_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega12 y - (omega12 y₀ + omega12Deriv y₀ * (y - y₀))| ≤
      (1 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 2 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega12 z)
    (fun z _ => hasDerivAt_omega12Deriv z)
    (fun z hz => (abs_omega12Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (2 / y_lo ^ 2) / 2 = 1 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity12D

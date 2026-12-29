module

public import TruthMines.Results.UnitDistanceDensity20D.Spherical20DProfile

/-!
# Twenty-Two-Dimensional Spherical Bessel Profile `Ω_22` and Analytic Envelopes

Builds the twenty-two-dimensional radial Fourier profile `omega22` (`Ω_22(x) = 3715891200 J_10(x) / x^10`)
on top of `TruthMines.UnitDistanceDensity20D.Spherical20DProfile`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity24D

open TruthMines.UnitDistanceDensity10D
  (besselJ_two_mul_eq_integral integral_cos_mul_sin_pow_two_mul abs_taylor_first_of_deriv2_le)
open TruthMines.UnitDistanceDensity18D
  (omega18 pow_8_mul_omega18_eq_besselJ_8 abs_omega18_le_div_pow_8)
open TruthMines.UnitDistanceDensity20D
  (omega20 pow_9_mul_omega20_eq_besselJ_9 integral_cos_pow_2_mul_mul_sin_pow_18
   abs_omega20_le_div_pow_9)

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

def omega22 (x : ℝ) : ℝ :=
  besselJ 0 x +
    (20 / 11 : ℝ) * besselJ 2 x +
    (15 / 11 : ℝ) * besselJ 4 x +
    (120 / 143 : ℝ) * besselJ 6 x +
    (60 / 143 : ℝ) * besselJ 8 x +
    (24 / 143 : ℝ) * besselJ 10 x +
    (15 / 286 : ℝ) * besselJ 12 x +
    (30 / 2431 : ℝ) * besselJ 14 x +
    (5 / 2431 : ℝ) * besselJ 16 x +
    (10 / 46189 : ℝ) * besselJ 18 x +
    (1 / 92378 : ℝ) * besselJ 20 x

def omega22Deriv (x : ℝ) : ℝ :=
  -(1 / 11 : ℝ) * besselJ 1 x - (5 / 22 : ℝ) * besselJ 3 x - (75 / 286 : ℝ) * besselJ 5 x - (30 / 143 : ℝ) * besselJ 7 x - (18 / 143 : ℝ) * besselJ 9 x - (3 / 52 : ℝ) * besselJ 11 x - (15 / 748 : ℝ) * besselJ 13 x - (25 / 4862 : ℝ) * besselJ 15 x - (5 / 5434 : ℝ) * besselJ 17 x - (1 / 9724 : ℝ) * besselJ 19 x - (1 / 184756 : ℝ) * besselJ 21 x

def omega22Deriv2 (x : ℝ) : ℝ :=
  -(1 / 22 : ℝ) * besselJ 0 x - (3 / 44 : ℝ) * besselJ 2 x - (5 / 286 : ℝ) * besselJ 4 x + (15 / 572 : ℝ) * besselJ 6 x + (6 / 143 : ℝ) * besselJ 8 x + (3 / 88 : ℝ) * besselJ 10 x + (183 / 9724 : ℝ) * besselJ 12 x + (145 / 19448 : ℝ) * besselJ 14 x + (15 / 7106 : ℝ) * besselJ 16 x + (151 / 369512 : ℝ) * besselJ 18 x + (9 / 184756 : ℝ) * besselJ 20 x + (1 / 369512 : ℝ) * besselJ 22 x

@[simp] theorem omega22_zero : omega22 0 = 1 := by
  unfold omega22
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3, besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9, besselJ_succ_at_zero 11, besselJ_succ_at_zero 13, besselJ_succ_at_zero 15, besselJ_succ_at_zero 17, besselJ_succ_at_zero 19]
  ring

theorem continuous_omega22 : Continuous omega22 := by
  unfold omega22
  have c0 := continuous_besselJ 0
  have c2 := continuous_besselJ 2
  have c4 := continuous_besselJ 4
  have c6 := continuous_besselJ 6
  have c8 := continuous_besselJ 8
  have c10 := continuous_besselJ 10
  have c12 := continuous_besselJ 12
  have c14 := continuous_besselJ 14
  have c16 := continuous_besselJ 16
  have c18 := continuous_besselJ 18
  have c20 := continuous_besselJ 20
  fun_prop

theorem omega22_eq_integral (x : ℝ) :
    omega22 x =
      (262144 / (46189 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 20 := by
  have hswap := integral_cos_mul_sin_pow_two_mul 10 x
  change (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 20) =
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 20 at hswap
  rw [hswap]
  unfold omega22
  have hj0 := besselJ_two_mul_eq_integral 0 x
  have hj2 := besselJ_two_mul_eq_integral 1 x
  have hj4 := besselJ_two_mul_eq_integral 2 x
  have hj6 := besselJ_two_mul_eq_integral 3 x
  have hj8 := besselJ_two_mul_eq_integral 4 x
  have hj10 := besselJ_two_mul_eq_integral 5 x
  have hj12 := besselJ_two_mul_eq_integral 6 x
  have hj14 := besselJ_two_mul_eq_integral 7 x
  have hj16 := besselJ_two_mul_eq_integral 8 x
  have hj18 := besselJ_two_mul_eq_integral 9 x
  have hj20 := besselJ_two_mul_eq_integral 10 x
  simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    at hj0 hj2 hj4 hj6 hj8 hj10 hj12 hj14 hj16 hj18 hj20
  change besselJ 0 x +
    (20 / 11 : ℝ) * besselJ 2 x +
    (15 / 11 : ℝ) * besselJ 4 x +
    (120 / 143 : ℝ) * besselJ 6 x +
    (60 / 143 : ℝ) * besselJ 8 x +
    (24 / 143 : ℝ) * besselJ 10 x +
    (15 / 286 : ℝ) * besselJ 12 x +
    (30 / 2431 : ℝ) * besselJ 14 x +
    (5 / 2431 : ℝ) * besselJ 16 x +
    (10 / 46189 : ℝ) * besselJ 18 x +
    (1 / 92378 : ℝ) * besselJ 20 x = _
  rw [hj0, hj2, hj4, hj6, hj8, hj10, hj12, hj14, hj16, hj18, hj20]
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
  have hi18 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 9 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi20 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 10 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcomb :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (20 / 11 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (15 / 11 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (120 / 143 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (60 / 143 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (24 / 143 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (15 / 286 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
        (30 / 2431 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) +
        (5 / 2431 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 8 : ℕ) : ℝ) * θ)) +
        (10 / 46189 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 9 : ℕ) : ℝ) * θ)) +
        (1 / 92378 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 10 : ℕ) : ℝ) * θ)) =
      (262144 / 46189 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 20 := by
    rw [← intervalIntegral.integral_const_mul (20 / 11 : ℝ),
        ← intervalIntegral.integral_const_mul (15 / 11 : ℝ),
        ← intervalIntegral.integral_const_mul (120 / 143 : ℝ),
        ← intervalIntegral.integral_const_mul (60 / 143 : ℝ),
        ← intervalIntegral.integral_const_mul (24 / 143 : ℝ),
        ← intervalIntegral.integral_const_mul (15 / 286 : ℝ),
        ← intervalIntegral.integral_const_mul (30 / 2431 : ℝ),
        ← intervalIntegral.integral_const_mul (5 / 2431 : ℝ),
        ← intervalIntegral.integral_const_mul (10 / 46189 : ℝ),
        ← intervalIntegral.integral_const_mul (1 / 92378 : ℝ),
        ← intervalIntegral.integral_add hi0 (hi2.const_mul (20 / 11 : ℝ)),
        ← intervalIntegral.integral_add (hi0.add (hi2.const_mul (20 / 11 : ℝ))) (hi4.const_mul (15 / 11 : ℝ)),
        ← intervalIntegral.integral_add ((hi0.add (hi2.const_mul (20 / 11 : ℝ))).add (hi4.const_mul (15 / 11 : ℝ))) (hi6.const_mul (120 / 143 : ℝ)),
        ← intervalIntegral.integral_add (((hi0.add (hi2.const_mul (20 / 11 : ℝ))).add (hi4.const_mul (15 / 11 : ℝ))).add (hi6.const_mul (120 / 143 : ℝ))) (hi8.const_mul (60 / 143 : ℝ)),
        ← intervalIntegral.integral_add ((((hi0.add (hi2.const_mul (20 / 11 : ℝ))).add (hi4.const_mul (15 / 11 : ℝ))).add (hi6.const_mul (120 / 143 : ℝ))).add (hi8.const_mul (60 / 143 : ℝ))) (hi10.const_mul (24 / 143 : ℝ)),
        ← intervalIntegral.integral_add (((((hi0.add (hi2.const_mul (20 / 11 : ℝ))).add (hi4.const_mul (15 / 11 : ℝ))).add (hi6.const_mul (120 / 143 : ℝ))).add (hi8.const_mul (60 / 143 : ℝ))).add (hi10.const_mul (24 / 143 : ℝ))) (hi12.const_mul (15 / 286 : ℝ)),
        ← intervalIntegral.integral_add ((((((hi0.add (hi2.const_mul (20 / 11 : ℝ))).add (hi4.const_mul (15 / 11 : ℝ))).add (hi6.const_mul (120 / 143 : ℝ))).add (hi8.const_mul (60 / 143 : ℝ))).add (hi10.const_mul (24 / 143 : ℝ))).add (hi12.const_mul (15 / 286 : ℝ))) (hi14.const_mul (30 / 2431 : ℝ)),
        ← intervalIntegral.integral_add (((((((hi0.add (hi2.const_mul (20 / 11 : ℝ))).add (hi4.const_mul (15 / 11 : ℝ))).add (hi6.const_mul (120 / 143 : ℝ))).add (hi8.const_mul (60 / 143 : ℝ))).add (hi10.const_mul (24 / 143 : ℝ))).add (hi12.const_mul (15 / 286 : ℝ))).add (hi14.const_mul (30 / 2431 : ℝ))) (hi16.const_mul (5 / 2431 : ℝ)),
        ← intervalIntegral.integral_add ((((((((hi0.add (hi2.const_mul (20 / 11 : ℝ))).add (hi4.const_mul (15 / 11 : ℝ))).add (hi6.const_mul (120 / 143 : ℝ))).add (hi8.const_mul (60 / 143 : ℝ))).add (hi10.const_mul (24 / 143 : ℝ))).add (hi12.const_mul (15 / 286 : ℝ))).add (hi14.const_mul (30 / 2431 : ℝ))).add (hi16.const_mul (5 / 2431 : ℝ))) (hi18.const_mul (10 / 46189 : ℝ)),
        ← intervalIntegral.integral_add (((((((((hi0.add (hi2.const_mul (20 / 11 : ℝ))).add (hi4.const_mul (15 / 11 : ℝ))).add (hi6.const_mul (120 / 143 : ℝ))).add (hi8.const_mul (60 / 143 : ℝ))).add (hi10.const_mul (24 / 143 : ℝ))).add (hi12.const_mul (15 / 286 : ℝ))).add (hi14.const_mul (30 / 2431 : ℝ))).add (hi16.const_mul (5 / 2431 : ℝ))).add (hi18.const_mul (10 / 46189 : ℝ))) (hi20.const_mul (1 / 92378 : ℝ)),
        ← intervalIntegral.integral_const_mul (262144 / 46189 : ℝ)]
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
        2 * (Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) ^ 2 - 1 := by
      have harg : ((2 * 4 : ℕ) : ℝ) * θ = 2 * (((2 * 2 : ℕ) : ℝ) * θ) := by push_cast; ring
      rw [harg, Real.cos_two_mul]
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
    have hc18 : Real.cos (((2 * 9 : ℕ) : ℝ) * θ) =
        2 * Real.cos (((2 * 8 : ℕ) : ℝ) * θ) * Real.cos (2 * θ) -
          Real.cos (((2 * 7 : ℕ) : ℝ) * θ) := by
      have h18 : ((2 * 9 : ℕ) : ℝ) * θ = (((2 * 8 : ℕ) : ℝ) * θ) + 2 * θ := by push_cast; ring
      have h14 : ((2 * 7 : ℕ) : ℝ) * θ = (((2 * 8 : ℕ) : ℝ) * θ) - 2 * θ := by push_cast; ring
      rw [h18, h14, Real.cos_add, Real.cos_sub]; ring
    have hc20 : Real.cos (((2 * 10 : ℕ) : ℝ) * θ) =
        2 * (Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) ^ 2 - 1 := by
      have harg : ((2 * 10 : ℕ) : ℝ) * θ = 2 * (((2 * 5 : ℕ) : ℝ) * θ) := by push_cast; ring
      rw [harg, Real.cos_two_mul]
    rw [hc20, hc18, hc16, hc14, hc12, hc10, hc8, hc6, hc4, hc2, Real.cos_two_mul θ]
    ring
  calc (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (20 / 11 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (15 / 11 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (120 / 143 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (60 / 143 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (24 / 143 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (15 / 286 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
        (30 / 2431 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) +
        (5 / 2431 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 8 : ℕ) : ℝ) * θ)) +
        (10 / 46189 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 9 : ℕ) : ℝ) * θ)) +
        (1 / 92378 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 10 : ℕ) : ℝ) * θ))
    _ = (1 / Real.pi) * (
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (20 / 11 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (15 / 11 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (120 / 143 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (60 / 143 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (24 / 143 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (15 / 286 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
        (30 / 2431 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) +
        (5 / 2431 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 8 : ℕ) : ℝ) * θ)) +
        (10 / 46189 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 9 : ℕ) : ℝ) * θ)) +
        (1 / 92378 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 10 : ℕ) : ℝ) * θ))) := by ring
    _ = (1 / Real.pi) * ((262144 / 46189 : ℝ) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 20) := by rw [hcomb]
    _ = (262144 / (46189 * Real.pi)) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 20 := by ring

theorem abs_omega22_le_one (x : ℝ) : |omega22 x| ≤ 1 := by
  rw [omega22_eq_integral]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 262144 / (46189 * Real.pi) := by positivity
  rw [abs_mul, abs_of_pos hc_pos]
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 20) (μ := volume) hpi.le
  have hi_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 20|) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_dom : IntervalIntegrable (fun θ => (Real.sin θ) ^ 20) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hpi.le hi_abs hi_dom fun θ _ => by
    have hnn : 0 ≤ (Real.sin θ) ^ 20 := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)
  have hwallis := integral_sin_pow_two_mul 10
  norm_num [Nat.factorial] at hwallis
  calc (262144 / (46189 * Real.pi)) *
        |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 20|
    _ ≤ (262144 / (46189 * Real.pi)) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 20) :=
        mul_le_mul_of_nonneg_left (habs.trans hmono) hc_pos.le
    _ = 1 := by rw [hwallis]; field_simp [hpi.ne']; ring

theorem sq_mul_omega22_eq_sub (x : ℝ) :
    x ^ 2 * omega22 x = 360 * (omega20 x - omega18 x) := by
  have r0 := mul_besselJ_add_eq 0 x
  have r2 := mul_besselJ_add_eq 2 x
  have r4 := mul_besselJ_add_eq 4 x
  have r6 := mul_besselJ_add_eq 6 x
  have r8 := mul_besselJ_add_eq 8 x
  have r10 := mul_besselJ_add_eq 10 x
  have r12 := mul_besselJ_add_eq 12 x
  have r14 := mul_besselJ_add_eq 14 x
  have r16 := mul_besselJ_add_eq 16 x
  have r18 := mul_besselJ_add_eq 18 x
  push_cast at r0 r2 r4 r6 r8 r10 r12 r14 r16 r18
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have rx12 : x * (x * (besselJ 12 x + besselJ 14 x)) = x * (2 * 13 * besselJ 13 x) := by rw [r12]
  have rx14 : x * (x * (besselJ 14 x + besselJ 16 x)) = x * (2 * 15 * besselJ 15 x) := by rw [r14]
  have rx16 : x * (x * (besselJ 16 x + besselJ 18 x)) = x * (2 * 17 * besselJ 17 x) := by rw [r16]
  have rx18 : x * (x * (besselJ 18 x + besselJ 20 x)) = x * (2 * 19 * besselJ 19 x) := by rw [r18]
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  have r11 := mul_besselJ_add_eq 11 x
  have r13 := mul_besselJ_add_eq 13 x
  have r15 := mul_besselJ_add_eq 15 x
  have r17 := mul_besselJ_add_eq 17 x
  push_cast at r1 r3 r5 r7 r9 r11 r13 r15 r17
  unfold omega22 omega20 omega18
  linarith

theorem pow_10_mul_omega22_eq_besselJ_10 (x : ℝ) :
    x ^ 10 * omega22 x = 3715891200 * besselJ 10 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 9]
  · apply mul_left_cancel₀ hx
    have h22 := sq_mul_omega22_eq_sub x
    have h20 := pow_9_mul_omega20_eq_besselJ_9 x
    have h18 := pow_8_mul_omega18_eq_besselJ_8 x
    have r8 := mul_besselJ_add_eq 8 x
    push_cast at r8
    calc x * (x ^ 10 * omega22 x)
      _ = x ^ 9 * (x ^ 2 * omega22 x) := by ring
      _ = x ^ 9 * (360 * (omega20 x - omega18 x)) := by rw [h22]
      _ = 360 * (x ^ 9 * omega20 x) - 360 * x * (x ^ 8 * omega18 x) := by ring
      _ = 360 * (185794560 * besselJ 9 x) - 360 * x * (10321920 * besselJ 8 x) := by rw [h20, h18]
      _ = 3715891200 * (2 * 9 * besselJ 9 x) - 3715891200 * x * besselJ 8 x := by ring
      _ = 3715891200 * (x * (besselJ 8 x + besselJ 10 x)) - 3715891200 * x * besselJ 8 x := by rw [← r8]
      _ = x * (3715891200 * besselJ 10 x) := by ring

theorem hasDerivAt_omega22 (x : ℝ) : HasDerivAt omega22 (omega22Deriv x) x := by
  unfold omega22 omega22Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  have h6 := hasDerivAt_besselJ_succ 5 x
  have h8 := hasDerivAt_besselJ_succ 7 x
  have h10 := hasDerivAt_besselJ_succ 9 x
  have h12 := hasDerivAt_besselJ_succ 11 x
  have h14 := hasDerivAt_besselJ_succ 13 x
  have h16 := hasDerivAt_besselJ_succ 15 x
  have h18 := hasDerivAt_besselJ_succ 17 x
  have h20 := hasDerivAt_besselJ_succ 19 x
  refine ((((((((((h0.add (h2.const_mul (20 / 11 : ℝ))).add (h4.const_mul (15 / 11 : ℝ))).add (h6.const_mul (120 / 143 : ℝ))).add (h8.const_mul (60 / 143 : ℝ))).add (h10.const_mul (24 / 143 : ℝ))).add (h12.const_mul (15 / 286 : ℝ))).add (h14.const_mul (30 / 2431 : ℝ))).add (h16.const_mul (5 / 2431 : ℝ))).add (h18.const_mul (10 / 46189 : ℝ))).add (h20.const_mul (1 / 92378 : ℝ))).congr_deriv ?_
  ring

theorem mul_omega22Deriv_eq (x : ℝ) :
    x * omega22Deriv x = 20 * (omega20 x - omega22 x) := by
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  have r11 := mul_besselJ_add_eq 11 x
  have r13 := mul_besselJ_add_eq 13 x
  have r15 := mul_besselJ_add_eq 15 x
  have r17 := mul_besselJ_add_eq 17 x
  have r19 := mul_besselJ_add_eq 19 x
  push_cast at r1 r3 r5 r7 r9 r11 r13 r15 r17 r19
  unfold omega22Deriv omega22 omega20
  linarith

theorem hasDerivAt_omega22_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega22 (s * t))
      (20 * (omega20 (ρ * t) - omega22 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega22 (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  have hid := mul_omega22Deriv_eq (ρ * t)
  have hrew : omega22Deriv (ρ * t) * t = (ρ * t * omega22Deriv (ρ * t)) / ρ := by
    field_simp [hρ]
  rw [hrew, hid]

theorem hasDerivAt_omega22Deriv (x : ℝ) : HasDerivAt omega22Deriv (omega22Deriv2 x) x := by
  unfold omega22Deriv omega22Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  have h7 := hasDerivAt_besselJ_succ 6 x
  have h9 := hasDerivAt_besselJ_succ 8 x
  have h11 := hasDerivAt_besselJ_succ 10 x
  have h13 := hasDerivAt_besselJ_succ 12 x
  have h15 := hasDerivAt_besselJ_succ 14 x
  have h17 := hasDerivAt_besselJ_succ 16 x
  have h19 := hasDerivAt_besselJ_succ 18 x
  have h21 := hasDerivAt_besselJ_succ 20 x
  refine (((((((((((h1.const_mul (-(1 / 11 : ℝ))).sub (h3.const_mul (5 / 22 : ℝ))).sub (h5.const_mul (75 / 286 : ℝ))).sub (h7.const_mul (30 / 143 : ℝ))).sub (h9.const_mul (18 / 143 : ℝ))).sub (h11.const_mul (3 / 52 : ℝ))).sub (h13.const_mul (15 / 748 : ℝ))).sub (h15.const_mul (25 / 4862 : ℝ))).sub (h17.const_mul (5 / 5434 : ℝ))).sub (h19.const_mul (1 / 9724 : ℝ))).sub (h21.const_mul (1 / 184756 : ℝ))).congr_deriv ?_
  ring

theorem sq_mul_omega22Deriv2_eq (x : ℝ) :
    x ^ 2 * omega22Deriv2 x = 360 * omega18 x - 780 * omega20 x + 420 * omega22 x := by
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
  have r17 := mul_besselJ_add_eq 17 x
  have r18 := mul_besselJ_add_eq 18 x
  have r19 := mul_besselJ_add_eq 19 x
  have r20 := mul_besselJ_add_eq 20 x
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have rx12 : x * (x * (besselJ 12 x + besselJ 14 x)) = x * (2 * 13 * besselJ 13 x) := by rw [r12]
  have rx14 : x * (x * (besselJ 14 x + besselJ 16 x)) = x * (2 * 15 * besselJ 15 x) := by rw [r14]
  have rx16 : x * (x * (besselJ 16 x + besselJ 18 x)) = x * (2 * 17 * besselJ 17 x) := by rw [r16]
  have rx18 : x * (x * (besselJ 18 x + besselJ 20 x)) = x * (2 * 19 * besselJ 19 x) := by rw [r18]
  have rx20 : x * (x * (besselJ 20 x + besselJ 22 x)) = x * (2 * 21 * besselJ 21 x) := by rw [r20]
  unfold omega22Deriv2 omega22 omega20 omega18
  linarith

theorem integral_cos_pow_2_mul_mul_sin_pow_20 (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 20) =
      (654729075 * Real.pi / 1024) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 10).factorial : ℝ))) := by
  have hfn : (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 20) =
      fun θ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 18 -
        (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 18 := by
    ext θ
    have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpow : (Real.sin θ) ^ 20 = (Real.sin θ) ^ 18 * (Real.sin θ) ^ 2 := by ring
    have hpowc : (Real.cos θ) ^ (2 * (m + 1)) = (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hpow, hsc, hpowc]; ring
  have hc1 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 18) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 18) := by fun_prop
  rw [hfn, intervalIntegral.integral_sub
    (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
    integral_cos_pow_2_mul_mul_sin_pow_18 m,
    integral_cos_pow_2_mul_mul_sin_pow_18 (m + 1)]
  have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h2m2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      show m + 1 + 9 = (m + 9) + 1 by omega,
      Nat.factorial_succ (m + 9), Nat.factorial_succ (m + 8), Nat.factorial_succ (m + 7), Nat.factorial_succ (m + 6), Nat.factorial_succ (m + 5), Nat.factorial_succ (m + 4), Nat.factorial_succ (m + 3), Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1),
      Nat.factorial_succ m, pow_succ (4 : ℝ) m]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm3 : ((m + 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm4 : ((m + 3 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm5 : ((m + 4 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm6 : ((m + 5 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm7 : ((m + 6 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm8 : ((m + 7 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm9 : ((m + 8 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm10 : ((m + 9 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp [hmf, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, h4m]
  ring

def omega22Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 3628800 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 10).factorial : ℝ))

theorem abs_omega22_sub_series_le (M : ℕ) (x : ℝ) :
    |omega22 x - omega22Series M x| ≤
      3628800 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 10).factorial : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 262144 / (46189 * Real.pi) := by positivity
  have hcont_poly : Continuous (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 20) := by
    unfold cosTaylor
    refine Continuous.mul ?_ (Real.continuous_sin.pow 20)
    refine continuous_finsetSum _ fun m _ => ?_
    fun_prop
  have hint_om : IntervalIntegrable
      (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 20) volume 0 Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 20)).intervalIntegrable 0 Real.pi
  have hint_poly : IntervalIntegrable
      (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 20) volume 0 Real.pi :=
    hcont_poly.intervalIntegrable 0 Real.pi
  have hser_eq : omega22Series M x =
      (262144 / (46189 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 20 := by
    have hsum_fn : (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 20) =
        fun θ => ∑ m ∈ Finset.range M,
          ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 20) := by
      ext θ; unfold cosTaylor; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    rw [hsum_fn, intervalIntegral.integral_finsetSum]
    · unfold omega22Series
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_cos_pow_2_mul_mul_sin_pow_20 m]
      have h2mf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm10f : ((m + 10).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_mul x 2 m, div_pow]
      field_simp [hpi.ne', h2mf, hmf, hm10f, h4m]; ring
    · intro m _
      exact (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 20)).const_mul
        _).intervalIntegrable 0 Real.pi
  rw [omega22_eq_integral, hser_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_om hint_poly,
      abs_mul, abs_of_pos hc_pos]
  have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 20 -
      cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 20) hpi.le
  have hint_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 20 -
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 20|) volume 0 Real.pi :=
    (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 20)).sub hcont_poly).abs.intervalIntegrable 0 Real.pi
  have hint_dom : IntervalIntegrable
      (fun θ => (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 20)) volume 0 Real.pi :=
    (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 20)).const_mul _).intervalIntegrable
      0 Real.pi
  have hmono := intervalIntegral.integral_mono_on hpi.le hint_abs hint_dom fun θ _ => by
    have hs20 : 0 ≤ (Real.sin θ) ^ 20 := by positivity
    rw [← sub_mul, abs_mul, abs_of_nonneg hs20]
    have hb := abs_cos_sub_cosTaylor_le M (x * Real.cos θ)
    rw [mul_pow] at hb
    calc |Real.cos (x * Real.cos θ) - cosTaylor M (x * Real.cos θ)| * (Real.sin θ) ^ 20
      _ ≤ (x ^ (2 * M) * (Real.cos θ) ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            (Real.sin θ) ^ 20 := mul_le_mul_of_nonneg_right hb hs20
      _ = (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 20) := by ring
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_2_mul_mul_sin_pow_20 M] at hmono
  calc (262144 / (46189 * Real.pi)) * |∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 20 -
          cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 20)|
    _ ≤ (262144 / (46189 * Real.pi)) * ((x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
          ((654729075 * Real.pi / 1024) * ((2 * M).factorial : ℝ) /
            (4 ^ M * ((M.factorial : ℝ) * ((M + 10).factorial : ℝ))))) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) hc_pos.le
    _ = 3628800 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 10).factorial : ℝ)) := by
        have h2mf : ((2 * M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm10f : ((M + 10).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4m : (4 : ℝ) ^ M ≠ 0 := by positivity
        rw [pow_mul x 2 M, div_pow]
        field_simp [hpi.ne', h2mf, hmf, hm10f, h4m]; ring

theorem abs_omega22_sub_one_le (x : ℝ) : |omega22 x - 1| ≤ x ^ 2 / 44 := by
  have h := abs_omega22_sub_series_le 1 x
  have hser : omega22Series 1 x = 1 := by unfold omega22Series; norm_num [Nat.factorial]
  have hrem : 3628800 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((11 : ℕ).factorial : ℝ)) =
      x ^ 2 / 44 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

theorem abs_omega22_le_div_pow_10 {x : ℝ} (hx : 4 ≤ x) :
    |omega22 x| ≤ 3715891200 / x ^ 10 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hxm_pos : 0 < x ^ 10 := pow_pos hx_pos 10
  have heq : omega22 x = 3715891200 * besselJ 10 x / x ^ 10 := by
    rw [eq_div_iff hxm_pos.ne', mul_comm, pow_10_mul_omega22_eq_besselJ_10]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3715891200), abs_of_pos hxm_pos]
  calc 3715891200 * |besselJ 10 x| / x ^ 10
    _ ≤ 3715891200 * 1 / x ^ 10 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 10 x) (by norm_num))
          hxm_pos.le
    _ = 3715891200 / x ^ 10 := by ring

theorem abs_omega22Deriv2_le_half (x : ℝ) : |omega22Deriv2 x| ≤ 1 / 2 := by
  unfold omega22Deriv2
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
  have h20 := abs_besselJ_le_one 20 x
  have h22 := abs_besselJ_le_one 22 x
  rw [abs_le] at h0 h2 h4 h6 h8 h10 h12 h14 h16 h18 h20 h22 ⊢
  constructor <;> linarith

theorem abs_omega22Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega22Deriv2 x| ≤ 6 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hom18 : |omega18 x| ≤ 315 / 131072 := by
    refine (abs_omega18_le_div_pow_8 hx4).trans ?_
    have : (4294967296 : ℝ) ≤ x ^ 8 := by
      calc (4294967296 : ℝ) = 16 ^ 8 := by norm_num
        _ ≤ x ^ 8 := pow_le_pow_left₀ (by norm_num) hx 8
    calc 10321920 / x ^ 8 ≤ 10321920 / 4294967296 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 315 / 131072 := by norm_num
  have hom20 : |omega20 x| ≤ 2835 / 1048576 := by
    refine (abs_omega20_le_div_pow_9 hx4).trans ?_
    have : (68719476736 : ℝ) ≤ x ^ 9 := by
      calc (68719476736 : ℝ) = 16 ^ 9 := by norm_num
        _ ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) hx 9
    calc 185794560 / x ^ 9 ≤ 185794560 / 68719476736 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 2835 / 1048576 := by norm_num
  have hom22 : |omega22 x| ≤ 14175 / 4194304 := by
    refine (abs_omega22_le_div_pow_10 hx4).trans ?_
    have : (1099511627776 : ℝ) ≤ x ^ 10 := by
      calc (1099511627776 : ℝ) = 16 ^ 10 := by norm_num
        _ ≤ x ^ 10 := pow_le_pow_left₀ (by norm_num) hx 10
    calc 3715891200 / x ^ 10 ≤ 3715891200 / 1099511627776 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 14175 / 4194304 := by norm_num
  have heq : omega22Deriv2 x = (360 * omega18 x - 780 * omega20 x + 420 * omega22 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega22Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom18 hom20 hom22 ⊢
  constructor <;> linarith

theorem abs_omega22_taylor_first_sub_le (y₀ y : ℝ) :
    |omega22 y - (omega22 y₀ + omega22Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega22 z)
    (fun z _ => hasDerivAt_omega22Deriv z)
    (fun z _ => abs_omega22Deriv2_le_half z)
  linarith

theorem abs_omega22_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega22 y - (omega22 y₀ + omega22Deriv y₀ * (y - y₀))| ≤
      (3 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 6 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega22 z)
    (fun z _ => hasDerivAt_omega22Deriv z)
    (fun z hz => (abs_omega22Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (6 / y_lo ^ 2) / 2 = 3 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity24D

module

public import TruthMines.Results.UnitDistanceDensity24D.Spherical22DProfile

/-!
# Twenty-Four-Dimensional Spherical Bessel Profile `Ω_24` and Analytic Envelopes

Builds the twenty-four-dimensional radial Fourier profile `omega24` (`Ω_24(x) = 81749606400 J_11(x) / x^11`)
on top of `TruthMines.UnitDistanceDensity24D.Spherical22DProfile`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity24D

open TruthMines.UnitDistanceDensity10D
  (besselJ_two_mul_eq_integral integral_cos_mul_sin_pow_two_mul abs_taylor_first_of_deriv2_le)
open TruthMines.UnitDistanceDensity20D
  (omega20 pow_9_mul_omega20_eq_besselJ_9 abs_omega20_le_div_pow_9)

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

def omega24 (x : ℝ) : ℝ :=
  besselJ 0 x +
    (11 / 6 : ℝ) * besselJ 2 x +
    (55 / 39 : ℝ) * besselJ 4 x +
    (165 / 182 : ℝ) * besselJ 6 x +
    (44 / 91 : ℝ) * besselJ 8 x +
    (11 / 52 : ℝ) * besselJ 10 x +
    (33 / 442 : ℝ) * besselJ 12 x +
    (55 / 2652 : ℝ) * besselJ 14 x +
    (55 / 12597 : ℝ) * besselJ 16 x +
    (11 / 16796 : ℝ) * besselJ 18 x +
    (11 / 176358 : ℝ) * besselJ 20 x +
    (1 / 352716 : ℝ) * besselJ 22 x

def omega24Deriv (x : ℝ) : ℝ :=
  -(1 / 12 : ℝ) * besselJ 1 x - (11 / 52 : ℝ) * besselJ 3 x - (275 / 1092 : ℝ) * besselJ 5 x - (11 / 52 : ℝ) * besselJ 7 x - (99 / 728 : ℝ) * besselJ 9 x - (121 / 1768 : ℝ) * besselJ 11 x - (11 / 408 : ℝ) * besselJ 13 x - (275 / 33592 : ℝ) * besselJ 15 x - (11 / 5928 : ℝ) * besselJ 17 x - (11 / 37128 : ℝ) * besselJ 19 x - (1 / 33592 : ℝ) * besselJ 21 x - (1 / 705432 : ℝ) * besselJ 23 x

def omega24Deriv2 (x : ℝ) : ℝ :=
  -(1 / 24 : ℝ) * besselJ 0 x - (5 / 78 : ℝ) * besselJ 2 x - (11 / 546 : ℝ) * besselJ 4 x + (11 / 546 : ℝ) * besselJ 6 x + (55 / 1456 : ℝ) * besselJ 8 x + (209 / 6188 : ℝ) * besselJ 10 x + (55 / 2652 : ℝ) * besselJ 12 x + (473 / 50388 : ℝ) * besselJ 14 x + (319 / 100776 : ℝ) * besselJ 16 x + (275 / 352716 : ℝ) * besselJ 18 x + (47 / 352716 : ℝ) * besselJ 20 x + (5 / 352716 : ℝ) * besselJ 22 x + (1 / 1410864 : ℝ) * besselJ 24 x

@[simp] theorem omega24_zero : omega24 0 = 1 := by
  unfold omega24
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3, besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9, besselJ_succ_at_zero 11, besselJ_succ_at_zero 13, besselJ_succ_at_zero 15, besselJ_succ_at_zero 17, besselJ_succ_at_zero 19, besselJ_succ_at_zero 21]
  ring

theorem continuous_omega24 : Continuous omega24 := by
  unfold omega24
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
  have c22 := continuous_besselJ 22
  fun_prop

theorem omega24_eq_integral (x : ℝ) :
    omega24 x =
      (524288 / (88179 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22 := by
  have hswap := integral_cos_mul_sin_pow_two_mul 11 x
  change (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22) =
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 22 at hswap
  rw [hswap]
  unfold omega24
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
  have hj22 := besselJ_two_mul_eq_integral 11 x
  simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    at hj0 hj2 hj4 hj6 hj8 hj10 hj12 hj14 hj16 hj18 hj20 hj22
  change besselJ 0 x +
    (11 / 6 : ℝ) * besselJ 2 x +
    (55 / 39 : ℝ) * besselJ 4 x +
    (165 / 182 : ℝ) * besselJ 6 x +
    (44 / 91 : ℝ) * besselJ 8 x +
    (11 / 52 : ℝ) * besselJ 10 x +
    (33 / 442 : ℝ) * besselJ 12 x +
    (55 / 2652 : ℝ) * besselJ 14 x +
    (55 / 12597 : ℝ) * besselJ 16 x +
    (11 / 16796 : ℝ) * besselJ 18 x +
    (11 / 176358 : ℝ) * besselJ 20 x +
    (1 / 352716 : ℝ) * besselJ 22 x = _
  rw [hj0, hj2, hj4, hj6, hj8, hj10, hj12, hj14, hj16, hj18, hj20, hj22]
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
  have hi22 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 11 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcomb :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (11 / 6 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (55 / 39 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (165 / 182 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (44 / 91 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (11 / 52 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (33 / 442 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
        (55 / 2652 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) +
        (55 / 12597 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 8 : ℕ) : ℝ) * θ)) +
        (11 / 16796 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 9 : ℕ) : ℝ) * θ)) +
        (11 / 176358 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 10 : ℕ) : ℝ) * θ)) +
        (1 / 352716 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 11 : ℕ) : ℝ) * θ)) =
      (524288 / 88179 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 22 := by
    rw [← intervalIntegral.integral_const_mul (11 / 6 : ℝ),
        ← intervalIntegral.integral_const_mul (55 / 39 : ℝ),
        ← intervalIntegral.integral_const_mul (165 / 182 : ℝ),
        ← intervalIntegral.integral_const_mul (44 / 91 : ℝ),
        ← intervalIntegral.integral_const_mul (11 / 52 : ℝ),
        ← intervalIntegral.integral_const_mul (33 / 442 : ℝ),
        ← intervalIntegral.integral_const_mul (55 / 2652 : ℝ),
        ← intervalIntegral.integral_const_mul (55 / 12597 : ℝ),
        ← intervalIntegral.integral_const_mul (11 / 16796 : ℝ),
        ← intervalIntegral.integral_const_mul (11 / 176358 : ℝ),
        ← intervalIntegral.integral_const_mul (1 / 352716 : ℝ),
        ← intervalIntegral.integral_add hi0 (hi2.const_mul (11 / 6 : ℝ)),
        ← intervalIntegral.integral_add (hi0.add (hi2.const_mul (11 / 6 : ℝ))) (hi4.const_mul (55 / 39 : ℝ)),
        ← intervalIntegral.integral_add ((hi0.add (hi2.const_mul (11 / 6 : ℝ))).add (hi4.const_mul (55 / 39 : ℝ))) (hi6.const_mul (165 / 182 : ℝ)),
        ← intervalIntegral.integral_add (((hi0.add (hi2.const_mul (11 / 6 : ℝ))).add (hi4.const_mul (55 / 39 : ℝ))).add (hi6.const_mul (165 / 182 : ℝ))) (hi8.const_mul (44 / 91 : ℝ)),
        ← intervalIntegral.integral_add ((((hi0.add (hi2.const_mul (11 / 6 : ℝ))).add (hi4.const_mul (55 / 39 : ℝ))).add (hi6.const_mul (165 / 182 : ℝ))).add (hi8.const_mul (44 / 91 : ℝ))) (hi10.const_mul (11 / 52 : ℝ)),
        ← intervalIntegral.integral_add (((((hi0.add (hi2.const_mul (11 / 6 : ℝ))).add (hi4.const_mul (55 / 39 : ℝ))).add (hi6.const_mul (165 / 182 : ℝ))).add (hi8.const_mul (44 / 91 : ℝ))).add (hi10.const_mul (11 / 52 : ℝ))) (hi12.const_mul (33 / 442 : ℝ)),
        ← intervalIntegral.integral_add ((((((hi0.add (hi2.const_mul (11 / 6 : ℝ))).add (hi4.const_mul (55 / 39 : ℝ))).add (hi6.const_mul (165 / 182 : ℝ))).add (hi8.const_mul (44 / 91 : ℝ))).add (hi10.const_mul (11 / 52 : ℝ))).add (hi12.const_mul (33 / 442 : ℝ))) (hi14.const_mul (55 / 2652 : ℝ)),
        ← intervalIntegral.integral_add (((((((hi0.add (hi2.const_mul (11 / 6 : ℝ))).add (hi4.const_mul (55 / 39 : ℝ))).add (hi6.const_mul (165 / 182 : ℝ))).add (hi8.const_mul (44 / 91 : ℝ))).add (hi10.const_mul (11 / 52 : ℝ))).add (hi12.const_mul (33 / 442 : ℝ))).add (hi14.const_mul (55 / 2652 : ℝ))) (hi16.const_mul (55 / 12597 : ℝ)),
        ← intervalIntegral.integral_add ((((((((hi0.add (hi2.const_mul (11 / 6 : ℝ))).add (hi4.const_mul (55 / 39 : ℝ))).add (hi6.const_mul (165 / 182 : ℝ))).add (hi8.const_mul (44 / 91 : ℝ))).add (hi10.const_mul (11 / 52 : ℝ))).add (hi12.const_mul (33 / 442 : ℝ))).add (hi14.const_mul (55 / 2652 : ℝ))).add (hi16.const_mul (55 / 12597 : ℝ))) (hi18.const_mul (11 / 16796 : ℝ)),
        ← intervalIntegral.integral_add (((((((((hi0.add (hi2.const_mul (11 / 6 : ℝ))).add (hi4.const_mul (55 / 39 : ℝ))).add (hi6.const_mul (165 / 182 : ℝ))).add (hi8.const_mul (44 / 91 : ℝ))).add (hi10.const_mul (11 / 52 : ℝ))).add (hi12.const_mul (33 / 442 : ℝ))).add (hi14.const_mul (55 / 2652 : ℝ))).add (hi16.const_mul (55 / 12597 : ℝ))).add (hi18.const_mul (11 / 16796 : ℝ))) (hi20.const_mul (11 / 176358 : ℝ)),
        ← intervalIntegral.integral_add ((((((((((hi0.add (hi2.const_mul (11 / 6 : ℝ))).add (hi4.const_mul (55 / 39 : ℝ))).add (hi6.const_mul (165 / 182 : ℝ))).add (hi8.const_mul (44 / 91 : ℝ))).add (hi10.const_mul (11 / 52 : ℝ))).add (hi12.const_mul (33 / 442 : ℝ))).add (hi14.const_mul (55 / 2652 : ℝ))).add (hi16.const_mul (55 / 12597 : ℝ))).add (hi18.const_mul (11 / 16796 : ℝ))).add (hi20.const_mul (11 / 176358 : ℝ))) (hi22.const_mul (1 / 352716 : ℝ)),
        ← intervalIntegral.integral_const_mul (524288 / 88179 : ℝ)]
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
    have hc22 : Real.cos (((2 * 11 : ℕ) : ℝ) * θ) =
        2 * Real.cos (((2 * 10 : ℕ) : ℝ) * θ) * Real.cos (2 * θ) -
          Real.cos (((2 * 9 : ℕ) : ℝ) * θ) := by
      have h22 : ((2 * 11 : ℕ) : ℝ) * θ = (((2 * 10 : ℕ) : ℝ) * θ) + 2 * θ := by push_cast; ring
      have h18 : ((2 * 9 : ℕ) : ℝ) * θ = (((2 * 10 : ℕ) : ℝ) * θ) - 2 * θ := by push_cast; ring
      rw [h22, h18, Real.cos_add, Real.cos_sub]; ring
    rw [hc22, hc20, hc18, hc16, hc14, hc12, hc10, hc8, hc6, hc4, hc2, Real.cos_two_mul θ]
    ring
  calc (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (11 / 6 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (55 / 39 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (165 / 182 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (44 / 91 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (11 / 52 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (33 / 442 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
        (55 / 2652 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) +
        (55 / 12597 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 8 : ℕ) : ℝ) * θ)) +
        (11 / 16796 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 9 : ℕ) : ℝ) * θ)) +
        (11 / 176358 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 10 : ℕ) : ℝ) * θ)) +
        (1 / 352716 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 11 : ℕ) : ℝ) * θ))
    _ = (1 / Real.pi) * (
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (11 / 6 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (55 / 39 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) +
        (165 / 182 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 3 : ℕ) : ℝ) * θ)) +
        (44 / 91 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 4 : ℕ) : ℝ) * θ)) +
        (11 / 52 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 5 : ℕ) : ℝ) * θ)) +
        (33 / 442 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 6 : ℕ) : ℝ) * θ)) +
        (55 / 2652 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 7 : ℕ) : ℝ) * θ)) +
        (55 / 12597 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 8 : ℕ) : ℝ) * θ)) +
        (11 / 16796 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 9 : ℕ) : ℝ) * θ)) +
        (11 / 176358 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 10 : ℕ) : ℝ) * θ)) +
        (1 / 352716 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos (((2 * 11 : ℕ) : ℝ) * θ))) := by ring
    _ = (1 / Real.pi) * ((524288 / 88179 : ℝ) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 22) := by rw [hcomb]
    _ = (524288 / (88179 * Real.pi)) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 22 := by ring

theorem abs_omega24_le_one (x : ℝ) : |omega24 x| ≤ 1 := by
  rw [omega24_eq_integral]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 524288 / (88179 * Real.pi) := by positivity
  rw [abs_mul, abs_of_pos hc_pos]
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22) (μ := volume) hpi.le
  have hi_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22|) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_dom : IntervalIntegrable (fun θ => (Real.sin θ) ^ 22) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hpi.le hi_abs hi_dom fun θ _ => by
    have hnn : 0 ≤ (Real.sin θ) ^ 22 := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)
  have hwallis := integral_sin_pow_two_mul 11
  norm_num [Nat.factorial] at hwallis
  calc (524288 / (88179 * Real.pi)) *
        |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22|
    _ ≤ (524288 / (88179 * Real.pi)) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 22) :=
        mul_le_mul_of_nonneg_left (habs.trans hmono) hc_pos.le
    _ = 1 := by rw [hwallis]; field_simp [hpi.ne']; ring

theorem sq_mul_omega24_eq_sub (x : ℝ) :
    x ^ 2 * omega24 x = 440 * (omega22 x - omega20 x) := by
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
  have r20 := mul_besselJ_add_eq 20 x
  push_cast at r0 r2 r4 r6 r8 r10 r12 r14 r16 r18 r20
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
  unfold omega24 omega22 omega20
  linarith

theorem pow_11_mul_omega24_eq_besselJ_11 (x : ℝ) :
    x ^ 11 * omega24 x = 81749606400 * besselJ 11 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 10]
  · apply mul_left_cancel₀ hx
    have h24 := sq_mul_omega24_eq_sub x
    have h22 := pow_10_mul_omega22_eq_besselJ_10 x
    have h20 := pow_9_mul_omega20_eq_besselJ_9 x
    have r9 := mul_besselJ_add_eq 9 x
    push_cast at r9
    calc x * (x ^ 11 * omega24 x)
      _ = x ^ 10 * (x ^ 2 * omega24 x) := by ring
      _ = x ^ 10 * (440 * (omega22 x - omega20 x)) := by rw [h24]
      _ = 440 * (x ^ 10 * omega22 x) - 440 * x * (x ^ 9 * omega20 x) := by ring
      _ = 440 * (3715891200 * besselJ 10 x) - 440 * x * (185794560 * besselJ 9 x) := by rw [h22, h20]
      _ = 81749606400 * (2 * 10 * besselJ 10 x) - 81749606400 * x * besselJ 9 x := by ring
      _ = 81749606400 * (x * (besselJ 9 x + besselJ 11 x)) - 81749606400 * x * besselJ 9 x := by rw [← r9]
      _ = x * (81749606400 * besselJ 11 x) := by ring

theorem hasDerivAt_omega24 (x : ℝ) : HasDerivAt omega24 (omega24Deriv x) x := by
  unfold omega24 omega24Deriv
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
  have h22 := hasDerivAt_besselJ_succ 21 x
  refine (((((((((((h0.add (h2.const_mul (11 / 6 : ℝ))).add (h4.const_mul (55 / 39 : ℝ))).add (h6.const_mul (165 / 182 : ℝ))).add (h8.const_mul (44 / 91 : ℝ))).add (h10.const_mul (11 / 52 : ℝ))).add (h12.const_mul (33 / 442 : ℝ))).add (h14.const_mul (55 / 2652 : ℝ))).add (h16.const_mul (55 / 12597 : ℝ))).add (h18.const_mul (11 / 16796 : ℝ))).add (h20.const_mul (11 / 176358 : ℝ))).add (h22.const_mul (1 / 352716 : ℝ))).congr_deriv ?_
  ring

theorem mul_omega24Deriv_eq (x : ℝ) :
    x * omega24Deriv x = 22 * (omega22 x - omega24 x) := by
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
  have r21 := mul_besselJ_add_eq 21 x
  push_cast at r1 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21
  unfold omega24Deriv omega24 omega22
  linarith

theorem hasDerivAt_omega24_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega24 (s * t))
      (22 * (omega22 (ρ * t) - omega24 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega24 (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  have hid := mul_omega24Deriv_eq (ρ * t)
  have hrew : omega24Deriv (ρ * t) * t = (ρ * t * omega24Deriv (ρ * t)) / ρ := by
    field_simp [hρ]
  rw [hrew, hid]

theorem hasDerivAt_omega24Deriv (x : ℝ) : HasDerivAt omega24Deriv (omega24Deriv2 x) x := by
  unfold omega24Deriv omega24Deriv2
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
  have h23 := hasDerivAt_besselJ_succ 22 x
  refine ((((((((((((h1.const_mul (-(1 / 12 : ℝ))).sub (h3.const_mul (11 / 52 : ℝ))).sub (h5.const_mul (275 / 1092 : ℝ))).sub (h7.const_mul (11 / 52 : ℝ))).sub (h9.const_mul (99 / 728 : ℝ))).sub (h11.const_mul (121 / 1768 : ℝ))).sub (h13.const_mul (11 / 408 : ℝ))).sub (h15.const_mul (275 / 33592 : ℝ))).sub (h17.const_mul (11 / 5928 : ℝ))).sub (h19.const_mul (11 / 37128 : ℝ))).sub (h21.const_mul (1 / 33592 : ℝ))).sub (h23.const_mul (1 / 705432 : ℝ))).congr_deriv ?_
  ring

theorem sq_mul_omega24Deriv2_eq (x : ℝ) :
    x ^ 2 * omega24Deriv2 x = 440 * omega20 x - 946 * omega22 x + 506 * omega24 x := by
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
  have r21 := mul_besselJ_add_eq 21 x
  have r22 := mul_besselJ_add_eq 22 x
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22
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
  have rx22 : x * (x * (besselJ 22 x + besselJ 24 x)) = x * (2 * 23 * besselJ 23 x) := by rw [r22]
  unfold omega24Deriv2 omega24 omega22 omega20
  linarith

theorem integral_cos_pow_2_mul_mul_sin_pow_22 (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 22) =
      (13749310575 * Real.pi / 2048) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 11).factorial : ℝ))) := by
  have hfn : (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 22) =
      fun θ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 20 -
        (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 20 := by
    ext θ
    have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpow : (Real.sin θ) ^ 22 = (Real.sin θ) ^ 20 * (Real.sin θ) ^ 2 := by ring
    have hpowc : (Real.cos θ) ^ (2 * (m + 1)) = (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hpow, hsc, hpowc]; ring
  have hc1 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 20) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 20) := by fun_prop
  rw [hfn, intervalIntegral.integral_sub
    (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
    integral_cos_pow_2_mul_mul_sin_pow_20 m,
    integral_cos_pow_2_mul_mul_sin_pow_20 (m + 1)]
  have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h2m2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      show m + 1 + 10 = (m + 10) + 1 by omega,
      Nat.factorial_succ (m + 10), Nat.factorial_succ (m + 9), Nat.factorial_succ (m + 8), Nat.factorial_succ (m + 7), Nat.factorial_succ (m + 6), Nat.factorial_succ (m + 5), Nat.factorial_succ (m + 4), Nat.factorial_succ (m + 3), Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1),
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
  have hm11 : ((m + 10 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp [hmf, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, h4m]
  ring

def omega24Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 39916800 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 11).factorial : ℝ))

theorem abs_omega24_sub_series_le (M : ℕ) (x : ℝ) :
    |omega24 x - omega24Series M x| ≤
      39916800 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 11).factorial : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 524288 / (88179 * Real.pi) := by positivity
  have hcont_poly : Continuous (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 22) := by
    unfold cosTaylor
    refine Continuous.mul ?_ (Real.continuous_sin.pow 22)
    refine continuous_finsetSum _ fun m _ => ?_
    fun_prop
  have hint_om : IntervalIntegrable
      (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22) volume 0 Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 22)).intervalIntegrable 0 Real.pi
  have hint_poly : IntervalIntegrable
      (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 22) volume 0 Real.pi :=
    hcont_poly.intervalIntegrable 0 Real.pi
  have hser_eq : omega24Series M x =
      (524288 / (88179 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 22 := by
    have hsum_fn : (fun θ : ℝ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 22) =
        fun θ => ∑ m ∈ Finset.range M,
          ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 22) := by
      ext θ; unfold cosTaylor; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    rw [hsum_fn, intervalIntegral.integral_finsetSum]
    · unfold omega24Series
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_cos_pow_2_mul_mul_sin_pow_22 m]
      have h2mf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm11f : ((m + 11).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_mul x 2 m, div_pow]
      field_simp [hpi.ne', h2mf, hmf, hm11f, h4m]; ring
    · intro m _
      exact (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 22)).const_mul
        _).intervalIntegrable 0 Real.pi
  rw [omega24_eq_integral, hser_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_om hint_poly,
      abs_mul, abs_of_pos hc_pos]
  have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22 -
      cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 22) hpi.le
  have hint_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22 -
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 22|) volume 0 Real.pi :=
    (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 22)).sub hcont_poly).abs.intervalIntegrable 0 Real.pi
  have hint_dom : IntervalIntegrable
      (fun θ => (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 22)) volume 0 Real.pi :=
    (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 22)).const_mul _).intervalIntegrable
      0 Real.pi
  have hmono := intervalIntegral.integral_mono_on hpi.le hint_abs hint_dom fun θ _ => by
    have hs22 : 0 ≤ (Real.sin θ) ^ 22 := by positivity
    rw [← sub_mul, abs_mul, abs_of_nonneg hs22]
    have hb := abs_cos_sub_cosTaylor_le M (x * Real.cos θ)
    rw [mul_pow] at hb
    calc |Real.cos (x * Real.cos θ) - cosTaylor M (x * Real.cos θ)| * (Real.sin θ) ^ 22
      _ ≤ (x ^ (2 * M) * (Real.cos θ) ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            (Real.sin θ) ^ 22 := mul_le_mul_of_nonneg_right hb hs22
      _ = (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 22) := by ring
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_2_mul_mul_sin_pow_22 M] at hmono
  calc (524288 / (88179 * Real.pi)) * |∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22 -
          cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 22)|
    _ ≤ (524288 / (88179 * Real.pi)) * ((x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
          ((13749310575 * Real.pi / 2048) * ((2 * M).factorial : ℝ) /
            (4 ^ M * ((M.factorial : ℝ) * ((M + 11).factorial : ℝ))))) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) hc_pos.le
    _ = 39916800 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 11).factorial : ℝ)) := by
        have h2mf : ((2 * M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm11f : ((M + 11).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4m : (4 : ℝ) ^ M ≠ 0 := by positivity
        rw [pow_mul x 2 M, div_pow]
        field_simp [hpi.ne', h2mf, hmf, hm11f, h4m]; ring

theorem abs_omega24_sub_one_le (x : ℝ) : |omega24 x - 1| ≤ x ^ 2 / 48 := by
  have h := abs_omega24_sub_series_le 1 x
  have hser : omega24Series 1 x = 1 := by unfold omega24Series; norm_num [Nat.factorial]
  have hrem : 39916800 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((12 : ℕ).factorial : ℝ)) =
      x ^ 2 / 48 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

theorem abs_omega24_le_div_pow_11 {x : ℝ} (hx : 4 ≤ x) :
    |omega24 x| ≤ 81749606400 / x ^ 11 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hxm_pos : 0 < x ^ 11 := pow_pos hx_pos 11
  have heq : omega24 x = 81749606400 * besselJ 11 x / x ^ 11 := by
    rw [eq_div_iff hxm_pos.ne', mul_comm, pow_11_mul_omega24_eq_besselJ_11]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 81749606400), abs_of_pos hxm_pos]
  calc 81749606400 * |besselJ 11 x| / x ^ 11
    _ ≤ 81749606400 * 1 / x ^ 11 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 11 x) (by norm_num))
          hxm_pos.le
    _ = 81749606400 / x ^ 11 := by ring

theorem abs_omega24Deriv2_le_half (x : ℝ) : |omega24Deriv2 x| ≤ 1 / 2 := by
  unfold omega24Deriv2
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
  have h24 := abs_besselJ_le_one 24 x
  rw [abs_le] at h0 h2 h4 h6 h8 h10 h12 h14 h16 h18 h20 h22 h24 ⊢
  constructor <;> linarith

theorem abs_omega24Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega24Deriv2 x| ≤ 8 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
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
  have hom24 : |omega24 x| ≤ 155925 / 33554432 := by
    refine (abs_omega24_le_div_pow_11 hx4).trans ?_
    have : (17592186044416 : ℝ) ≤ x ^ 11 := by
      calc (17592186044416 : ℝ) = 16 ^ 11 := by norm_num
        _ ≤ x ^ 11 := pow_le_pow_left₀ (by norm_num) hx 11
    calc 81749606400 / x ^ 11 ≤ 81749606400 / 17592186044416 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 155925 / 33554432 := by norm_num
  have heq : omega24Deriv2 x = (440 * omega20 x - 946 * omega22 x + 506 * omega24 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega24Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom20 hom22 hom24 ⊢
  constructor <;> linarith

theorem abs_omega24_taylor_first_sub_le (y₀ y : ℝ) :
    |omega24 y - (omega24 y₀ + omega24Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega24 z)
    (fun z _ => hasDerivAt_omega24Deriv z)
    (fun z _ => abs_omega24Deriv2_le_half z)
  linarith

theorem abs_omega24_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega24 y - (omega24 y₀ + omega24Deriv y₀ * (y - y₀))| ≤
      (4 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 8 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega24 z)
    (fun z _ => hasDerivAt_omega24Deriv z)
    (fun z hz => (abs_omega24Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (8 / y_lo ^ 2) / 2 = 4 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity24D

import TruthMines.UnitDistanceDensity4D.BesselEnvelopes

/-!
# Six-Dimensional Spherical Bessel Profile `Ω₆` and Analytic Envelopes

Builds the six-dimensional radial Fourier profile hierarchy `(omega6, omega4, besselJ 2)` on top of
the verified integer-order Bessel infrastructure `TruthMines.UnitDistanceDensity4D.BesselEnvelopes`:

1. **Smooth Entire Definition & Integral Representation**:
   * `omega6 x = J₀(x) + (4 / 3) J₂(x) + (1 / 3) J₄(x) = (8 / (3π)) ∫₀^π cos(x cos θ) sin⁴ θ dθ`.
2. **Exact Bessel Recurrences & Radial Scale-Derivative Ladder**:
   * `x² Ω₆(x) = 8 J₂(x)`,
   * `x Ω₆'(x) = 4 (Ω₄(x) - Ω₆(x))`,
   * `x Ω₄'(x) = -2 J₂(x) = 2 (J₀(x) - Ω₄(x))`,
   * `x J₂'(x) = x J₁(x) - 2 J₂(x)`.
3. **Alternating Power Series Envelopes**:
   * `|omega6 x - omega6Series M x| ≤ 2 (x² / 4)^M / (M! (M + 2)!)`.
4. **Pohlke `[4, ∞)` Tail Bounds, Hankel `M = 3` `[16, ∞)` Enclosures, and First-Order
   Taylor Remainder Bounds** for `omega6`, `omega4`, and `besselJ 2`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity6D

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

/-! ## Section 1: Definition of `omega6` and Its Derivatives -/

/-- Six-dimensional spherical radial Fourier profile
`Ω₆(x) = J₀(x) + (4 / 3) J₂(x) + (1 / 3) J₄(x) = 8 J₂(x) / x²`. -/
def omega6 (x : ℝ) : ℝ :=
  besselJ 0 x + (4 / 3 : ℝ) * besselJ 2 x + (1 / 3 : ℝ) * besselJ 4 x

/-- First derivative of `omega6`:
`Ω₆'(x) = -(1 / 3) J₁(x) - (1 / 2) J₃(x) - (1 / 6) J₅(x)`. -/
def omega6Deriv (x : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * besselJ 1 x - (1 / 2 : ℝ) * besselJ 3 x - (1 / 6 : ℝ) * besselJ 5 x

/-- Second derivative of `omega6`:
`Ω₆''(x) = -(1 / 6) J₀(x) - (1 / 12) J₂(x) + (1 / 6) J₄(x) + (1 / 12) J₆(x)`. -/
def omega6Deriv2 (x : ℝ) : ℝ :=
  -(1 / 6 : ℝ) * besselJ 0 x - (1 / 12 : ℝ) * besselJ 2 x +
    (1 / 6 : ℝ) * besselJ 4 x + (1 / 12 : ℝ) * besselJ 6 x

@[simp] theorem omega6_zero : omega6 0 = 1 := by
  unfold omega6
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3]
  ring

theorem continuous_omega4 : Continuous omega4 := by
  have heq : omega4 = fun x => besselJ 0 x + besselJ 2 x :=
    funext omega4_eq_besselJ_zero_add_two
  rw [heq]
  exact (continuous_besselJ 0).add (continuous_besselJ 2)

theorem continuous_omega6 : Continuous omega6 := by
  unfold omega6
  have c0 := continuous_besselJ 0
  have c2 := continuous_besselJ 2
  have c4 := continuous_besselJ 4
  fun_prop

/-! ## Section 2: Integral Representation & Uniform Unit Bound -/

private theorem cos_sub_nat_mul_two_pi :
    ∀ (m : ℕ) (z : ℝ), Real.cos (z - (m : ℝ) * (2 * Real.pi)) = Real.cos z
  | 0, z => by simp
  | m + 1, z => by
    have harg : z - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (z - (m : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_sub_two_pi, cos_sub_nat_mul_two_pi m z]

theorem besselJ_two_mul_eq_integral (m : ℕ) (x : ℝ) :
    besselJ (2 * m) x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.sin θ) * Real.cos (((2 * m : ℕ) : ℝ) * θ) := by
  let c : ℝ := ((2 * m : ℕ) : ℝ)
  have hrefl :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - c * θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ + c * θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun φ : ℝ => Real.cos (x * Real.sin φ - c * φ)) Real.pi (a := 0) (b := Real.pi)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_pi_sub]
    have harg : x * Real.sin θ - c * (Real.pi - θ) =
        (x * Real.sin θ + c * θ) - (m : ℝ) * (2 * Real.pi) := by
      dsimp only [c]; push_cast; ring
    rw [harg, cos_sub_nat_mul_two_pi]
  have hfm : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - c * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hfp : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ + c * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have havg :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - c * θ)) =
      (1 / 2 : ℝ) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - c * θ)) +
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ + c * θ))) := by
    linarith [hrefl]
  unfold besselJ
  change (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - c * θ)) = _
  rw [havg, ← intervalIntegral.integral_add hfm hfp, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Real.cos_sub, Real.cos_add]
  ring

theorem integral_cos_mul_sin_pow_two_mul (k : ℕ) (x : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (2 * k)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ (2 * k) := by
  have hc_sin : Continuous (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (2 * k)) := by
    fun_prop
  have hc_cos : Continuous (fun θ : ℝ => Real.cos (x * Real.sin θ) * (Real.cos θ) ^ (2 * k)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc_sin.intervalIntegrable 0 (Real.pi / 2))
      (hc_sin.intervalIntegrable (Real.pi / 2) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc_cos.intervalIntegrable 0 (Real.pi / 2))
      (hc_cos.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hhalf1 :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (2 * k)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.sin θ) * (Real.cos θ) ^ (2 * k) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun φ : ℝ => Real.cos (x * Real.cos φ) * (Real.sin φ) ^ (2 * k)) (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hhalf2 :
      (∫ θ in (Real.pi / 2)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ (2 * k)) =
      ∫ θ in (Real.pi / 2)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ (2 * k) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun φ : ℝ => Real.cos (x * Real.cos φ) * (Real.sin φ) ^ (2 * k)) (3 * Real.pi / 2)
      (a := Real.pi / 2) (b := Real.pi)
    have h1 : 3 * Real.pi / 2 - Real.pi = Real.pi / 2 := by ring
    have h2 : 3 * Real.pi / 2 - Real.pi / 2 = Real.pi := by ring
    rw [h1, h2] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have harg : 3 * Real.pi / 2 - θ = (Real.pi / 2 - θ) + Real.pi := by ring
    have hneg_even : (-Real.cos θ) ^ (2 * k) = (Real.cos θ) ^ (2 * k) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    rw [harg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      mul_neg, Real.cos_neg, hneg_even]
  rw [hhalf1, hhalf2]

/-- Exact spherical integral representation of `Ω₆`:
`omega6 x = (8 / (3 * π)) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)^4`. -/
theorem omega6_eq_integral (x : ℝ) :
    omega6 x =
      (8 / (3 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 4 := by
  have hswap := integral_cos_mul_sin_pow_two_mul 2 x
  change (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 4) =
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 4 at hswap
  rw [hswap]
  unfold omega6
  have hj0 := besselJ_two_mul_eq_integral 0 x
  have hj2 := besselJ_two_mul_eq_integral 1 x
  have hj4 := besselJ_two_mul_eq_integral 2 x
  simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hj0 hj2 hj4
  change besselJ 0 x + (4 / 3 : ℝ) * besselJ 2 x + (1 / 3 : ℝ) * besselJ 4 x = _
  rw [hj0, hj2, hj4]
  have hi0 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi4 : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcomb :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (4 / 3 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (1 / 3 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ)) =
      (8 / 3 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 4 := by
    rw [← intervalIntegral.integral_const_mul (4 / 3 : ℝ),
        ← intervalIntegral.integral_const_mul (1 / 3 : ℝ),
        ← intervalIntegral.integral_add hi0 (hi2.const_mul (4 / 3 : ℝ)),
        ← intervalIntegral.integral_add (hi0.add (hi2.const_mul (4 / 3 : ℝ)))
          (hi4.const_mul (1 / 3 : ℝ)),
        ← intervalIntegral.integral_const_mul (8 / 3 : ℝ)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hc2 : Real.cos (((2 * 1 : ℕ) : ℝ) * θ) = 2 * (Real.cos θ) ^ 2 - 1 := by
      have : ((2 * 1 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
      rw [this, Real.cos_two_mul]
    have hc4 : Real.cos (((2 * 2 : ℕ) : ℝ) * θ) = 8 * (Real.cos θ) ^ 4 - 8 * (Real.cos θ) ^ 2 + 1 := by
      have : ((2 * 2 : ℕ) : ℝ) * θ = 2 * (2 * θ) := by push_cast; ring
      rw [this, Real.cos_two_mul, Real.cos_two_mul]
      ring
    rw [hc2, hc4]
    ring
  calc (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
        (4 / 3 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
        (1 / 3 : ℝ) * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ))
    _ = (1 / Real.pi) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
          (4 / 3 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 1 : ℕ) : ℝ) * θ)) +
          (1 / 3 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * Real.cos (((2 * 2 : ℕ) : ℝ) * θ))) := by ring
    _ = (1 / Real.pi) * ((8 / 3 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 4) := by rw [hcomb]
    _ = (8 / (3 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 4 := by ring

theorem omega6_neg (x : ℝ) : omega6 (-x) = omega6 x := by
  rw [omega6_eq_integral (-x), omega6_eq_integral x]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [neg_mul, Real.cos_neg]

theorem abs_omega6_le_one (x : ℝ) : |omega6 x| ≤ 1 := by
  rw [omega6_eq_integral]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 8 / (3 * Real.pi) := by positivity
  rw [abs_mul, abs_of_pos hc_pos]
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 4) (μ := volume) hpi.le
  have hi_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 4|) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_dom : IntervalIntegrable (fun θ => (Real.sin θ) ^ 4) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hpi.le hi_abs hi_dom fun θ _ => by
    have hnn : 0 ≤ (Real.sin θ) ^ 4 := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)
  have hwallis := integral_sin_pow_two_mul 2
  norm_num [Nat.factorial] at hwallis
  calc (8 / (3 * Real.pi)) * |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 4|
    _ ≤ (8 / (3 * Real.pi)) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 4) :=
        mul_le_mul_of_nonneg_left (habs.trans hmono) hc_pos.le
    _ = 1 := by rw [hwallis]; field_simp [hpi.ne']; ring

/-! ## Section 3: Exact Bessel Identities & Radial Scale-Derivative Ladder -/

theorem sq_mul_omega6_eq_eight_besselJ_two (x : ℝ) :
    x ^ 2 * omega6 x = 8 * besselJ 2 x := by
  have r0 := mul_besselJ_add_eq 0 x
  have r1 := mul_besselJ_add_eq 1 x
  have r2 := mul_besselJ_add_eq 2 x
  push_cast at r0 r1 r2
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by
    rw [r2]
  unfold omega6
  linarith

theorem abs_besselJ_two_le_sq_div_eight (x : ℝ) :
    |besselJ 2 x| ≤ x ^ 2 / 8 := by
  have heq : besselJ 2 x = (x ^ 2 / 8) * omega6 x := by
    linarith [sq_mul_omega6_eq_eight_besselJ_two x]
  rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 / 8)]
  exact mul_le_of_le_one_right (by positivity) (abs_omega6_le_one x)

theorem hasDerivAt_omega6 (x : ℝ) : HasDerivAt omega6 (omega6Deriv x) x := by
  unfold omega6 omega6Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  refine ((h0.add (h2.const_mul (4 / 3 : ℝ))).add (h4.const_mul (1 / 3 : ℝ))).congr_deriv ?_
  ring

theorem mul_omega6Deriv_eq (x : ℝ) :
    x * omega6Deriv x = 4 * (omega4 x - omega6 x) := by
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  push_cast at r1 r3
  rw [omega4_eq_besselJ_zero_add_two]
  unfold omega6Deriv omega6
  linarith

theorem mul_besselJDeriv_two_eq (x : ℝ) :
    x * besselJDeriv 2 x = x * besselJ 1 x - 2 * besselJ 2 x := by
  have r1 := mul_besselJ_add_eq 1 x
  push_cast at r1
  unfold besselJDeriv
  linarith

theorem besselJDeriv_two_eq {x : ℝ} (hx : x ≠ 0) :
    besselJDeriv 2 x = besselJ 1 x - 2 * besselJ 2 x / x := by
  have h := mul_besselJDeriv_two_eq x
  field_simp [hx]
  linarith

theorem hasDerivAt_omega6_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega6 (s * t))
      (4 * (omega4 (ρ * t) - omega6 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega6 (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  have hid := mul_omega6Deriv_eq (ρ * t)
  have hrew : omega6Deriv (ρ * t) * t = (ρ * t * omega6Deriv (ρ * t)) / ρ := by
    field_simp [hρ]
  rw [hrew, hid]

/-- Radial scale derivative of `omega4` written in standard ladder-transfer form
`2 * (J₀(ρ * t) - Ω₄(ρ * t)) / ρ`. -/
theorem hasDerivAt_omega4_scale_besselJ0 (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega4 (s * t))
      (2 * (besselJ 0 (ρ * t) - omega4 (ρ * t)) / ρ) ρ := by
  refine (hasDerivAt_omega4_scale t hρ).congr_deriv ?_
  have h := omega4_eq_besselJ_zero_add_two (ρ * t)
  have hnum : -2 * besselJ 2 (ρ * t) = 2 * (besselJ 0 (ρ * t) - omega4 (ρ * t)) := by linarith
  rw [hnum]

theorem hasDerivAt_omega6Deriv (x : ℝ) : HasDerivAt omega6Deriv (omega6Deriv2 x) x := by
  unfold omega6Deriv omega6Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  refine (((h1.const_mul (-(1 / 3 : ℝ))).sub (h3.const_mul (1 / 2 : ℝ))).sub
    (h5.const_mul (1 / 6 : ℝ))).congr_deriv ?_
  ring

theorem sq_mul_omega6Deriv2_eq (x : ℝ) :
    x ^ 2 * omega6Deriv2 x = -8 * besselJ 2 x - 20 * omega4 x + 20 * omega6 x := by
  have r0 := mul_besselJ_add_eq 0 x
  have r1 := mul_besselJ_add_eq 1 x
  have r2 := mul_besselJ_add_eq 2 x
  have r3 := mul_besselJ_add_eq 3 x
  have r4 := mul_besselJ_add_eq 4 x
  push_cast at r0 r1 r2 r3 r4
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by
    rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) =
      x * (2 * 5 * besselJ 5 x) := by rw [r4]
  rw [omega4_eq_besselJ_zero_add_two]
  unfold omega6Deriv2 omega6
  linarith

/-! ## Section 4: Alternating Power Series & Remainder Envelopes for `omega6` -/

theorem integral_cos_pow_two_mul_mul_sin_pow_four (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 4) =
      (3 * Real.pi / 4) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 2).factorial : ℝ))) := by
  have hfn : (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 4) =
      fun θ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 2 -
        (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 2 := by
    ext θ
    have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpow4 : (Real.sin θ) ^ 4 = (Real.sin θ) ^ 2 * (Real.sin θ) ^ 2 := by ring
    have hpowc : (Real.cos θ) ^ (2 * (m + 1)) = (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hpow4, hpowc]
    nth_rw 2 [hsc]
    ring
  have hc1 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 2) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * (m + 1)) * (Real.sin θ) ^ 2) := by
    fun_prop
  rw [hfn, intervalIntegral.integral_sub
    (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
    integral_cos_pow_two_mul_mul_sin_sq m, integral_cos_pow_two_mul_mul_sin_sq (m + 1)]
  have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h2m2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      Nat.factorial_succ (m + 1), Nat.factorial_succ m, pow_succ (4 : ℝ) m]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp [hmf, hm1, hm2, h4m]
  ring

/-- `M`-term alternating Taylor polynomial of `Ω₆(x)`:
`∑_{m < M} (-1)^m * 2 * (x² / 4)^m / (m! (m + 2)!)`. -/
def omega6Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 2 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 2).factorial : ℝ))

theorem abs_omega6_sub_series_le (M : ℕ) (x : ℝ) :
    |omega6 x - omega6Series M x| ≤
      2 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 2).factorial : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 8 / (3 * Real.pi) := by positivity
  have hint_om : IntervalIntegrable
      (fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 4) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hint_term : ∀ m ∈ Finset.range M, IntervalIntegrable
      (fun θ => ((-1 : ℝ) ^ m * (x * Real.cos θ) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        (Real.sin θ) ^ 4) volume 0 Real.pi := fun m _ =>
    (((((continuous_const.mul Real.continuous_cos).pow (2 * m)).const_mul _).div_const _).mul
      (Real.continuous_sin.pow 4)).intervalIntegrable 0 Real.pi
  have hcont_poly : Continuous (fun θ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 4) :=
    (continuous_finsetSum _ fun m _ =>
      (((continuous_const.mul Real.continuous_cos).pow _).const_mul _).div_const _).mul
      (Real.continuous_sin.pow 4)
  have hint_poly : IntervalIntegrable
      (fun θ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 4) volume 0 Real.pi :=
    hcont_poly.intervalIntegrable 0 Real.pi
  have hser_eq : omega6Series M x =
      (8 / (3 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 4 := by
    unfold cosTaylor
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum hint_term, Finset.mul_sum]
    unfold omega6Series
    refine Finset.sum_congr rfl fun m _ => ?_
    have hrew : (fun θ : ℝ =>
        ((-1 : ℝ) ^ m * (x * Real.cos θ) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          (Real.sin θ) ^ 4) =
      fun θ => ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 4) := by
      ext θ; rw [mul_pow]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_pow_four m]
    have h2mf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm2f : ((m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    rw [pow_mul x 2 m, div_pow]
    field_simp [hpi.ne', h2mf, hmf, hm2f, h4m]; ring
  rw [omega6_eq_integral, hser_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_om hint_poly,
      abs_mul, abs_of_pos hc_pos]
  have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 4 -
      cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 4) hpi.le
  have hint_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 4 -
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 4|) volume 0 Real.pi :=
    (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 4)).sub hcont_poly).abs.intervalIntegrable 0 Real.pi
  have hint_dom : IntervalIntegrable
      (fun θ => (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 4)) volume 0 Real.pi :=
    (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 4)).const_mul _).intervalIntegrable
      0 Real.pi
  have hmono := intervalIntegral.integral_mono_on hpi.le hint_abs hint_dom fun θ _ => by
    have hs4 : 0 ≤ (Real.sin θ) ^ 4 := by positivity
    rw [← sub_mul, abs_mul, abs_of_nonneg hs4]
    have hb := abs_cos_sub_cosTaylor_le M (x * Real.cos θ)
    rw [mul_pow] at hb
    calc |Real.cos (x * Real.cos θ) - cosTaylor M (x * Real.cos θ)| * (Real.sin θ) ^ 4
      _ ≤ (x ^ (2 * M) * (Real.cos θ) ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            (Real.sin θ) ^ 4 := mul_le_mul_of_nonneg_right hb hs4
      _ = (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 4) := by ring
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_pow_four M] at hmono
  calc (8 / (3 * Real.pi)) * |∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 4 -
          cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 4)|
    _ ≤ (8 / (3 * Real.pi)) * ((x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
          ((3 * Real.pi / 4) * ((2 * M).factorial : ℝ) /
            (4 ^ M * ((M.factorial : ℝ) * ((M + 2).factorial : ℝ))))) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) hc_pos.le
    _ = 2 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 2).factorial : ℝ)) := by
        have h2mf : ((2 * M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm2f : ((M + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4m : (4 : ℝ) ^ M ≠ 0 := by positivity
        rw [pow_mul x 2 M, div_pow]
        field_simp [hpi.ne', h2mf, hmf, hm2f, h4m]
        ring

/-- Origin one-term quadratic bounds for `Ω₄` and `Ω₆` (`M = 1` cases). -/
theorem abs_omega4_sub_one_le (x : ℝ) : |omega4 x - 1| ≤ x ^ 2 / 8 := by
  have h := abs_omega4_sub_series_le 1 x
  have hser : omega4Series 1 x = 1 := by
    unfold omega4Series
    norm_num [Nat.factorial]
  have hrem : (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ)) =
      x ^ 2 / 8 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

theorem abs_omega6_sub_one_le (x : ℝ) : |omega6 x - 1| ≤ x ^ 2 / 12 := by
  have h := abs_omega6_sub_series_le 1 x
  have hser : omega6Series 1 x = 1 := by
    unfold omega6Series
    norm_num [Nat.factorial]
  have hrem : 2 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((3 : ℕ).factorial : ℝ)) =
      x ^ 2 / 12 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

theorem one_sub_sq_div_twelve_le_omega6 (x : ℝ) :
    1 - x ^ 2 / 12 ≤ omega6 x := by
  have h := abs_le.mp (abs_omega6_sub_one_le x)
  linarith

theorem omega4_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 8 - x ^ 4 / 192 ≤ omega4 x ∧ omega4 x ≤ 1 - x ^ 2 / 8 + x ^ 4 / 192 := by
  have h := abs_omega4_sub_series_le 2 x
  have hser : omega4Series 2 x = 1 - x ^ 2 / 8 := by
    unfold omega4Series
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; ring
  have hrem : (x ^ 2 / 4) ^ 2 / (((2 : ℕ).factorial : ℝ) * ((3 : ℕ).factorial : ℝ)) =
      x ^ 4 / 192 := by norm_num [Nat.factorial]; ring
  rw [hser, hrem, abs_le] at h
  exact ⟨by linarith, by linarith⟩

theorem omega6_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 12 - x ^ 4 / 384 ≤ omega6 x ∧ omega6 x ≤ 1 - x ^ 2 / 12 + x ^ 4 / 384 := by
  have h := abs_omega6_sub_series_le 2 x
  have hser : omega6Series 2 x = 1 - x ^ 2 / 12 := by
    unfold omega6Series
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; ring
  have hrem : 2 * (x ^ 2 / 4) ^ 2 / (((2 : ℕ).factorial : ℝ) * ((4 : ℕ).factorial : ℝ)) =
      x ^ 4 / 384 := by norm_num [Nat.factorial]; ring
  rw [hser, hrem, abs_le] at h
  exact ⟨by linarith, by linarith⟩

/-! ## Section 5: Pohlke `[4, ∞)` Tail Envelopes and Hankel `M = 3` `[16, ∞)` Bound -/

theorem abs_omega6_le_eight_div_sq_sqrt {x : ℝ} (hx : 4 ≤ x) :
    |omega6 x| ≤ 8 / (x ^ 2 * Real.sqrt x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have heq : omega6 x = 8 * besselJ 2 x / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega6_eq_eight_besselJ_two]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hx2_pos]
  calc 8 * |besselJ 2 x| / x ^ 2
    _ ≤ 8 * (1 / Real.sqrt x) / x ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_two_le_inv_sqrt hx) (by norm_num))
          hx2_pos.le
    _ = 8 / (x ^ 2 * Real.sqrt x) := by field_simp [hx2_pos.ne', hsq_pos.ne']

/-- **Hankel `M = 3` WKB Bound for `Ω₆` on `[16, ∞)`**:
`|Ω₆(x) - 8 * hankelH2 x / (x² √x)| ≤ 8 / (5000000 * x² * √x)`. -/
theorem abs_omega6_sub_eight_hankelH2_div_le {x : ℝ} (hx : 16 ≤ x) :
    |omega6 x - 8 * hankelH2 x / (x ^ 2 * Real.sqrt x)| ≤
      8 / (5000000 * x ^ 2 * Real.sqrt x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have heq : omega6 x = 8 * besselJ 2 x / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega6_eq_eight_besselJ_two]
  have hrew : omega6 x - 8 * hankelH2 x / (x ^ 2 * Real.sqrt x) =
      8 * (Real.sqrt x * besselJ 2 x - hankelH2 x) / (x ^ 2 * Real.sqrt x) := by
    rw [heq]
    field_simp [hx2_pos.ne', hsq_pos.ne']
  rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (mul_pos hx2_pos hsq_pos)]
  calc 8 * |Real.sqrt x * besselJ 2 x - hankelH2 x| / (x ^ 2 * Real.sqrt x)
    _ ≤ 8 * (1 / 5000000) / (x ^ 2 * Real.sqrt x) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_sqrt_mul_besselJ_two_sub_hankelH2_le hx) (by norm_num))
          (mul_pos hx2_pos hsq_pos).le
    _ = 8 / (5000000 * x ^ 2 * Real.sqrt x) := by
        field_simp [hx2_pos.ne', hsq_pos.ne']

/-! ## Section 6: Global & Decaying Second-Derivative Bounds and Taylor Remainder Theorem -/

theorem abs_omega6Deriv2_le_half (x : ℝ) : |omega6Deriv2 x| ≤ 1 / 2 := by
  unfold omega6Deriv2
  have h0 := abs_besselJ_le_one 0 x
  have h2 := abs_besselJ_le_one 2 x
  have h4 := abs_besselJ_le_one 4 x
  have h6 := abs_besselJ_le_one 6 x
  rw [abs_le] at h0 h2 h4 h6 ⊢
  constructor <;> linarith

theorem abs_omega6Deriv2_le_decay {x : ℝ} (hx : 4 ≤ x) :
    |omega6Deriv2 x| ≤ 14 / x ^ 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt x := by
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hj2 : |besselJ 2 x| ≤ 1 / 2 := by
    refine (abs_besselJ_two_le_inv_sqrt hx).trans ?_
    exact one_div_le_one_div_of_le (by norm_num) hsqrt2
  have hom4 : |omega4 x| ≤ 1 / 4 := by
    refine (abs_omega4_le_two_div_x_sqrt hx).trans ?_
    have : (8 : ℝ) ≤ x * Real.sqrt x := by nlinarith
    calc 2 / (x * Real.sqrt x) ≤ 2 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 1 / 4 := by norm_num
  have hom6 : |omega6 x| ≤ 1 / 4 := by
    refine (abs_omega6_le_eight_div_sq_sqrt hx).trans ?_
    have hx2_ge : (16 : ℝ) ≤ x ^ 2 := by nlinarith
    have : (32 : ℝ) ≤ x ^ 2 * Real.sqrt x := by nlinarith
    calc 8 / (x ^ 2 * Real.sqrt x) ≤ 8 / 32 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 1 / 4 := by norm_num
  have heq : omega6Deriv2 x = (-8 * besselJ 2 x - 20 * omega4 x + 20 * omega6 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega6Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hj2 hom4 hom6 ⊢
  constructor <;> linarith

/-- Tighter `[16, ∞)` second-derivative decay `|Ω₆''(x)| ≤ 3 / x²`. -/
theorem abs_omega6Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega6Deriv2 x| ≤ 3 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt x := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hj2 : |besselJ 2 x| ≤ 1 / 4 :=
    (abs_besselJ_two_le_inv_sqrt hx4).trans (one_div_le_one_div_of_le (by norm_num) hsqrt4)
  have hom4 : |omega4 x| ≤ 1 / 32 := by
    refine (abs_omega4_le_two_div_x_sqrt hx4).trans ?_
    have : (64 : ℝ) ≤ x * Real.sqrt x := by nlinarith
    calc 2 / (x * Real.sqrt x) ≤ 2 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 1 / 32 := by norm_num
  have hom6 : |omega6 x| ≤ 1 / 128 := by
    refine (abs_omega6_le_eight_div_sq_sqrt hx4).trans ?_
    have hx2_ge : (256 : ℝ) ≤ x ^ 2 := by nlinarith
    have : (1024 : ℝ) ≤ x ^ 2 * Real.sqrt x := by nlinarith
    calc 8 / (x ^ 2 * Real.sqrt x) ≤ 8 / 1024 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 1 / 128 := by norm_num
  have heq : omega6Deriv2 x = (-8 * besselJ 2 x - 20 * omega4 x + 20 * omega6 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega6Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hj2 hom4 hom6 ⊢
  constructor <;> linarith

/-- **First-Order Taylor Remainder Bound on `[y_lo, ∞)` from a Uniform Second-Derivative Cap**. -/
theorem abs_taylor_first_of_deriv2_le {f f' f'' : ℝ → ℝ} {y_lo y₀ y M : ℝ}
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y)
    (hdf : ∀ z : ℝ, y_lo ≤ z → HasDerivAt f (f' z) z)
    (hdf' : ∀ z : ℝ, y_lo ≤ z → HasDerivAt f' (f'' z) z)
    (hbnd : ∀ z : ℝ, y_lo ≤ z → |f'' z| ≤ M) :
    |f y - (f y₀ + f' y₀ * (y - y₀))| ≤ (M / 2) * (y - y₀) ^ 2 := by
  let d : ℝ := |y - y₀|
  have hd_nn : 0 ≤ d := abs_nonneg _
  let s : ℝ := if y₀ ≤ y then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul_d : s * d = y - y₀ := by
    dsimp [s, d]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), one_mul]
    · push Not at h
      rw [abs_of_neg (sub_neg.mpr h)]
      ring
  have hz_mem : ∀ u ∈ Set.Icc (0 : ℝ) d, y_lo ≤ y₀ + s * u := by
    intro u hu
    dsimp [s, d] at *
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hu
      linarith [hu.1, hu.2]
    · push Not at h
      rw [abs_of_neg (sub_neg.mpr h)] at hu
      linarith [hu.1, hu.2]
  let G : ℝ → ℝ := fun u => f (y₀ + s * u) - (f y₀ + f' y₀ * (s * u))
  let G' : ℝ → ℝ := fun u => s * (f' (y₀ + s * u) - f' y₀)
  have hGd : ∀ u ∈ Set.Icc (0 : ℝ) d, HasDerivAt G (G' u) u := by
    intro u hu
    have hlin : HasDerivAt (fun v : ℝ => y₀ + s * v) s u := by
      have h := (hasDerivAt_const u y₀).add ((hasDerivAt_id' u).const_mul s)
      convert h using 1; ring
    have hf_u : HasDerivAt (f ∘ fun v : ℝ => y₀ + s * v) (f' (y₀ + s * u) * s) u :=
      (hdf (y₀ + s * u) (hz_mem u hu)).comp u hlin
    change HasDerivAt (fun v : ℝ => f (y₀ + s * v)) _ u at hf_u
    have hsub := hf_u.sub ((hasDerivAt_const u (f y₀)).add
      (((hasDerivAt_id' u).const_mul s).const_mul (f' y₀)))
    convert hsub using 1; dsimp [G']; ring
  have hG'd : ∀ u ∈ Set.Icc (0 : ℝ) d, HasDerivAt G' (f'' (y₀ + s * u)) u := by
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
  have hG'_ub : ∀ u ∈ Set.Icc (0 : ℝ) d, G' u ≤ M * u := by
    intro u hu
    let H1 : ℝ → ℝ := fun v => M * v - G' v
    have hH1_0 : H1 0 = 0 := by simp [H1, G']
    have hH1_d : ∀ v ∈ Set.Icc (0 : ℝ) d, HasDerivAt H1 (M - f'' (y₀ + s * v)) v := by
      intro v hv
      have hm : HasDerivAt (fun w : ℝ => M * w) M v := by
        simpa using (hasDerivAt_id' v).const_mul M
      exact hm.sub (hG'd v hv)
    have hmono : MonotoneOn H1 (Set.Icc 0 d) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 d)
        (fun v hv => (hH1_d v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hH1_d v (interior_subset hv)).hasDerivWithinAt) ?_
      intro v hv
      have hb := (abs_le.mp (hbnd (y₀ + s * v) (hz_mem v (interior_subset hv)))).2
      linarith
    have hle := hmono ⟨le_rfl, hd_nn⟩ hu hu.1
    rw [hH1_0] at hle
    dsimp [H1] at hle; linarith
  have hG'_lb : ∀ u ∈ Set.Icc (0 : ℝ) d, -M * u ≤ G' u := by
    intro u hu
    let H2 : ℝ → ℝ := fun v => G' v + M * v
    have hH2_0 : H2 0 = 0 := by simp [H2, G']
    have hH2_d : ∀ v ∈ Set.Icc (0 : ℝ) d, HasDerivAt H2 (f'' (y₀ + s * v) + M) v := by
      intro v hv
      have hm : HasDerivAt (fun w : ℝ => M * w) M v := by
        simpa using (hasDerivAt_id' v).const_mul M
      exact (hG'd v hv).add hm
    have hmono : MonotoneOn H2 (Set.Icc 0 d) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 d)
        (fun v hv => (hH2_d v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hH2_d v (interior_subset hv)).hasDerivWithinAt) ?_
      intro v hv
      have hb := (abs_le.mp (hbnd (y₀ + s * v) (hz_mem v (interior_subset hv)))).1
      linarith
    have hle := hmono ⟨le_rfl, hd_nn⟩ hu hu.1
    rw [hH2_0] at hle
    dsimp [H2] at hle; linarith
  have hG_ub : G d ≤ (M / 2) * d ^ 2 := by
    let K1 : ℝ → ℝ := fun v => (M / 2) * v ^ 2 - G v
    have hK1_0 : K1 0 = 0 := by simp [K1, G]
    have hK1_d : ∀ v ∈ Set.Icc (0 : ℝ) d, HasDerivAt K1 (M * v - G' v) v := by
      intro v hv
      have hm : HasDerivAt (fun w : ℝ => (M / 2) * w ^ 2) (M * v) v := by
        have h := (hasDerivAt_pow 2 v).const_mul (M / 2)
        convert h using 1; push_cast; ring
      exact hm.sub (hGd v hv)
    have hmono : MonotoneOn K1 (Set.Icc 0 d) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 d)
        (fun v hv => (hK1_d v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hK1_d v (interior_subset hv)).hasDerivWithinAt) ?_
      intro v hv
      have hb := hG'_ub v (interior_subset hv)
      linarith
    have hle := hmono ⟨le_rfl, hd_nn⟩ ⟨hd_nn, le_rfl⟩ hd_nn
    rw [hK1_0] at hle
    dsimp [K1] at hle; linarith
  have hG_lb : -(M / 2) * d ^ 2 ≤ G d := by
    let K2 : ℝ → ℝ := fun v => G v + (M / 2) * v ^ 2
    have hK2_0 : K2 0 = 0 := by simp [K2, G]
    have hK2_d : ∀ v ∈ Set.Icc (0 : ℝ) d, HasDerivAt K2 (G' v + M * v) v := by
      intro v hv
      have hm : HasDerivAt (fun w : ℝ => (M / 2) * w ^ 2) (M * v) v := by
        have h := (hasDerivAt_pow 2 v).const_mul (M / 2)
        convert h using 1; push_cast; ring
      exact (hGd v hv).add hm
    have hmono : MonotoneOn K2 (Set.Icc 0 d) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 d)
        (fun v hv => (hK2_d v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hK2_d v (interior_subset hv)).hasDerivWithinAt) ?_
      intro v hv
      have hb := hG'_lb v (interior_subset hv)
      linarith
    have hle := hmono ⟨le_rfl, hd_nn⟩ ⟨hd_nn, le_rfl⟩ hd_nn
    rw [hK2_0] at hle
    dsimp [K2] at hle; linarith
  have hGd_eq : G d = f y - (f y₀ + f' y₀ * (y - y₀)) := by
    dsimp [G]; rw [hs_mul_d]; ring_nf
  have hdsq : d ^ 2 = (y - y₀) ^ 2 := sq_abs _
  rw [hGd_eq, hdsq] at hG_ub hG_lb
  exact abs_le.mpr ⟨by linarith, hG_ub⟩

/-- Global first-order Taylor remainder bounds on `ℝ` for `besselJ 2`, `omega4`, and `omega6`. -/
theorem abs_besselJ_two_taylor_first_sub_le (y₀ y : ℝ) :
    |besselJ 2 y - (besselJ 2 y₀ + besselJDeriv 2 y₀ * (y - y₀))| ≤
      (1 / 2 : ℝ) * (y - y₀) ^ 2 := by
  have hd : ∀ z : ℝ, HasDerivAt (besselJ 2) (besselJDeriv 2 z) z :=
    fun z => hasDerivAt_besselJ_succ 1 z
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hd z)
    (fun z _ => hasDerivAt_besselJ2Deriv z)
    (fun z _ => abs_besselJ2Deriv2_le_one z)
  linarith

theorem abs_omega4_taylor_first_sub_le (y₀ y : ℝ) :
    |omega4 y - (omega4 y₀ + omega4Deriv y₀ * (y - y₀))| ≤ (1 / 8 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 4)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega4 z)
    (fun z _ => hasDerivAt_omega4Deriv z)
    (fun z _ => abs_omega4Deriv2_le_quarter z)
  linarith

theorem abs_omega6_taylor_first_sub_le (y₀ y : ℝ) :
    |omega6 y - (omega6 y₀ + omega6Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega6 z)
    (fun z _ => hasDerivAt_omega6Deriv z)
    (fun z _ => abs_omega6Deriv2_le_half z)
  linarith

/-- Decaying first-order Taylor remainder bounds on `[y_lo, ∞)` (`y_lo ≥ 4` and `y_lo ≥ 16`). -/
theorem abs_omega4_taylor_first_sub_le_decay {y_lo y₀ y : ℝ} (hylo : 4 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega4 y - (omega4 y₀ + omega4Deriv y₀ * (y - y₀))| ≤
      ((y_lo + 3) / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 2 / y_lo + 6 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega4 z)
    (fun z _ => hasDerivAt_omega4Deriv z)
    (fun z hz => by
      have hz4 : 4 ≤ z := hylo.trans hz
      have hz_pos : 0 < z := lt_of_lt_of_le hylo_pos hz
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt z := by
        calc (1 : ℝ) ≤ 2 := by norm_num
          _ = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt z := Real.sqrt_le_sqrt hz4
      refine (abs_omega4Deriv2_le_decay hz4).trans ?_
      have hstep : (2 + 6 / z) / (z * Real.sqrt z) ≤ 2 / z + 6 / z ^ 2 := by
        have hden : z ≤ z * Real.sqrt z := le_mul_of_one_le_right hz_pos.le hsqrt1
        calc (2 + 6 / z) / (z * Real.sqrt z)
          _ ≤ (2 + 6 / z) / z :=
              div_le_div_of_nonneg_left (by positivity) hz_pos hden
          _ = 2 / z + 6 / z ^ 2 := by field_simp [hz_pos.ne']
      have h1 : 2 / z ≤ 2 / y_lo := div_le_div_of_nonneg_left (by norm_num) hylo_pos hz
      have h2 : 6 / z ^ 2 ≤ 6 / y_lo ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
          (sq_le_sq' (by linarith) hz)
      linarith)
  have hrew : (2 / y_lo + 6 / y_lo ^ 2) / 2 = (y_lo + 3) / y_lo ^ 2 := by
    field_simp [hylo_pos.ne']; ring
  rwa [hrew] at h

theorem abs_omega6_taylor_first_sub_le_decay {y_lo y₀ y : ℝ} (hylo : 4 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega6 y - (omega6 y₀ + omega6Deriv y₀ * (y - y₀))| ≤
      (7 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 14 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega6 z)
    (fun z _ => hasDerivAt_omega6Deriv z)
    (fun z hz => (abs_omega6Deriv2_le_decay (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (14 / y_lo ^ 2) / 2 = 7 / y_lo ^ 2 := by ring
  rwa [hrew] at h

theorem abs_omega6_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega6 y - (omega6 y₀ + omega6Deriv y₀ * (y - y₀))| ≤
      (2 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 4 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega6 z)
    (fun z _ => hasDerivAt_omega6Deriv z)
    (fun z hz => by
      refine (abs_omega6Deriv2_le_decay_large (hylo.trans hz)).trans ?_
      have h34 : 3 / z ^ 2 ≤ 4 / z ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (sq_nonneg z)
      exact h34.trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (4 / y_lo ^ 2) / 2 = 2 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity6D

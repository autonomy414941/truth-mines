import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integer-Order Bessel Functions `J_n`, the 4D Spherical Kernel `Ω₄`, and Recurrences

This module defines integer-order Bessel functions of the first kind via Hansen–Bessel's integral

  `besselJ n x = (1 / π) * ∫ θ in (0)..π, cos (x * sin θ - n * θ)`

and the four-dimensional radial spherical average kernel

  `omega4 x = (2 / π) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)²`,

and proves from first principles:

1. Uniform bounds `|besselJ n x| ≤ 1`, `|omega4 x| ≤ 1`, and values at `0`.
2. Exact derivative recurrences `HasDerivAt (besselJ 0) (-besselJ 1 x) x` and
   `HasDerivAt (besselJ (n + 1)) ((besselJ n x - besselJ (n + 2) x) / 2) x`.
3. Three-term recurrence `x * (besselJ n x + besselJ (n + 2) x) = 2 * (n + 1) * besselJ (n + 1) x`.
4. Exact identities `omega4 x = besselJ 0 x + besselJ 2 x` and `x * omega4 x = 2 * besselJ 1 x`.
5. Radial derivative formulas `HasDerivAt omega4 (-(besselJ 1 x + besselJ 3 x) / 2) x`
   (`= -2 * besselJ 2 x / x` for `x ≠ 0`), scale derivative `hasDerivAt_omega4_scale`, and uniform
   difference-quotient bound `|(omega4 ((1 + ε) * t) - omega4 t) / ε| ≤ 2`.
6. Second-derivative formulas for `omega4` and `besselJ 2`, global curvature bounds
   `|omega4''(x)| ≤ 1 / 4` and `|J_2''(x)| ≤ 1`, Bessel's second-order ODE, and the quadratic
   linear-interpolation lower bound `le_of_second_deriv_bound`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity4D

noncomputable section

open MeasureTheory Set Filter Topology

/-- Integer-order Bessel function of the first kind `J_n(x)` defined by Bessel's integral. -/
def besselJ (n : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - (n : ℝ) * θ)

/-- Four-dimensional spherical radial Fourier kernel `Ω₄(x) = (2 / π) ∫₀^π cos(x cos θ) sin² θ dθ`. -/
def omega4 (x : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2

/-- First derivative of `omega4`: `Ω₄'(x) = -(J₁(x) + J₃(x)) / 2`. -/
def omega4Deriv (x : ℝ) : ℝ :=
  -(besselJ 1 x + besselJ 3 x) / 2

/-- Second derivative of `omega4`: `Ω₄''(x) = -(J₀(x) - J₄(x)) / 4`. -/
def omega4Deriv2 (x : ℝ) : ℝ :=
  -(besselJ 0 x - besselJ 4 x) / 4

/-- First derivative of `besselJ n`. -/
def besselJDeriv (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => -besselJ 1 x
  | m + 1 => (besselJ m x - besselJ (m + 2) x) / 2

/-- Second derivative of `besselJ 2`: `J₂''(x) = (J₀(x) - 2 J₂(x) + J₄(x)) / 4`. -/
def besselJ2Deriv2 (x : ℝ) : ℝ :=
  (besselJ 0 x - 2 * besselJ 2 x + besselJ 4 x) / 4

theorem besselJ_zero_at_zero : besselJ 0 0 = 1 := by
  unfold besselJ
  simp [Real.pi_ne_zero]

theorem besselJ_succ_at_zero (n : ℕ) : besselJ (n + 1) 0 = 0 := by
  unfold besselJ
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm : m ≠ 0 := by positivity
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => Real.sin (m * t) / m)
        (Real.cos (0 * Real.sin θ - m * θ)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun t : ℝ => m * t) m θ := by
      simpa using (hasDerivAt_id' θ).const_mul m
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (m * t) / m) (Real.cos (m * θ) * m / m) θ :=
      (Real.hasDerivAt_sin (m * θ) |>.comp θ hlin).div_const m
    refine hsin.congr_deriv ?_
    simp only [zero_mul, zero_sub, Real.cos_neg]
    field_simp [hm]
  have hcont : Continuous (fun θ : ℝ => Real.cos (0 * Real.sin θ - m * θ)) := by fun_prop
  change (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (0 * Real.sin θ - m * θ)) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hsin_pi : Real.sin (m * Real.pi) = 0 := Real.sin_nat_mul_pi (n + 1)
  rw [hsin_pi, mul_zero, Real.sin_zero, zero_div, sub_self, mul_zero]

theorem abs_besselJ_le_one (n : ℕ) (x : ℝ) : |besselJ n x| ≤ 1 := by
  unfold besselJ
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hpi), ← Real.norm_eq_abs]
  have hint : ‖∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - (n : ℝ) * θ)‖ ≤
      1 * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [sub_zero, abs_of_pos hpi, one_mul] at hint
  calc (1 / Real.pi) * ‖∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - (n : ℝ) * θ)‖
    _ ≤ (1 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hpi.le)
    _ = 1 := one_div_mul_cancel hpi.ne'

theorem integral_sin_sq_zero_pi : (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2) = Real.pi / 2 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => t / 2 - Real.sin (2 * t) / 4) ((Real.sin θ) ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ :=
      (hasDerivAt_id' θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
      simpa using (hasDerivAt_id' θ).const_mul 2
    have h3 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
      (Real.hasDerivAt_sin (2 * θ) |>.comp θ h2).div_const 4
    refine (h1.sub h3).congr_deriv ?_
    rw [Real.cos_two_mul, Real.sin_sq]
    ring
  have hcont : Continuous (fun θ : ℝ => (Real.sin θ) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hsin2pi : Real.sin (2 * Real.pi) = 0 := by
    simp
  rw [hsin2pi, mul_zero, Real.sin_zero]
  ring

theorem omega4_zero : omega4 0 = 1 := by
  unfold omega4
  simp only [zero_mul, Real.cos_zero, one_mul]
  rw [integral_sin_sq_zero_pi]
  field_simp [Real.pi_ne_zero]

theorem omega4_neg (x : ℝ) : omega4 (-x) = omega4 x := by
  unfold omega4
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [neg_mul, Real.cos_neg]

theorem abs_omega4_le_one (x : ℝ) : |omega4 x| ≤ 1 := by
  unfold omega4
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_mul, abs_of_pos (div_pos two_pos hpi)]
  have hle : |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2| ≤
      ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 := by
    have hf : IntervalIntegrable (fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2)
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hg : IntervalIntegrable (fun θ => (Real.sin θ) ^ 2) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2) (μ := volume) hpi.le
    have h2 : (∫ θ in (0 : ℝ)..Real.pi, |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2|) ≤
        ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 := by
      refine intervalIntegral.integral_mono_on hpi.le hf.abs hg fun θ _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)
    exact h1.trans h2
  rw [integral_sin_sq_zero_pi] at hle
  calc (2 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2|
    _ ≤ (2 / Real.pi) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_two hpi.le)
    _ = 1 := by field_simp [hpi.ne']

/-! ### Derivative and Three-Term Recurrences -/

private theorem hasDerivAt_besselJ_raw (n : ℕ) (x : ℝ) :
    HasDerivAt (besselJ n)
      ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        (-Real.sin (x * Real.sin θ - (n : ℝ) * θ) * Real.sin θ)) x := by
  let F : ℝ → ℝ → ℝ := fun u θ => Real.cos (u * Real.sin θ - (n : ℝ) * θ)
  let F' : ℝ → ℝ → ℝ := fun u θ => -Real.sin (u * Real.sin θ - (n : ℝ) * θ) * Real.sin θ
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
    (F := F) (F' := F') (x₀ := x) (s := Set.univ) (bound := fun _ : ℝ => (1 : ℝ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun u =>
      ((by fun_prop : Continuous (F u)).aestronglyMeasurable))
    ((by fun_prop : Continuous (F x)).intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous (F' x)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ _ u _ => by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      calc |Real.sin (u * Real.sin θ - (n : ℝ) * θ)| * |Real.sin θ|
        _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
            (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall fun θ _ u _ => by
      dsimp only [F, F']
      have hlin : HasDerivAt (fun t : ℝ => t * Real.sin θ - (n : ℝ) * θ) (Real.sin θ) u := by
        simpa using ((hasDerivAt_id' u).mul_const (Real.sin θ)).sub_const ((n : ℝ) * θ)
      exact (Real.hasDerivAt_cos (u * Real.sin θ - (n : ℝ) * θ)).comp u hlin)
  exact hdom.2.const_mul (1 / Real.pi)

theorem continuous_besselJ (n : ℕ) : Continuous (besselJ n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_besselJ_raw n x).continuousAt

private theorem integral_cos_add_theta_eq_neg (x : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ + θ)) =
      -(∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - θ)) := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun φ : ℝ => Real.cos (x * Real.sin φ - φ)) Real.pi (a := 0) (b := Real.pi)
  rw [sub_self, sub_zero] at hcomp
  rw [← hcomp]
  have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
      Real.cos (x * Real.sin (Real.pi - θ) - (Real.pi - θ))) =
      ∫ θ in (0 : ℝ)..Real.pi, (-Real.cos (x * Real.sin θ + θ)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_pi_sub]
    have harg : x * Real.sin θ - (Real.pi - θ) = (x * Real.sin θ + θ) - Real.pi := by ring
    rw [harg, Real.cos_sub_pi]
  rw [hcongr, intervalIntegral.integral_neg, neg_neg]

theorem hasDerivAt_besselJ_zero (x : ℝ) :
    HasDerivAt (besselJ 0) (-besselJ 1 x) x := by
  refine (hasDerivAt_besselJ_raw 0 x).congr_deriv ?_
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  have htrig : (∫ θ in (0 : ℝ)..Real.pi, (-Real.sin (x * Real.sin θ) * Real.sin θ)) =
      (1 / 2 : ℝ) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ + θ)) -
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - θ))) := by
    have hf1 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ + θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hf2 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hf1 hf2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.cos_add, Real.cos_sub]
    ring
  rw [htrig, integral_cos_add_theta_eq_neg x]
  unfold besselJ
  simp only [Nat.cast_one, one_mul]
  ring

theorem hasDerivAt_besselJ_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (besselJ (n + 1)) ((besselJ n x - besselJ (n + 2) x) / 2) x := by
  refine (hasDerivAt_besselJ_raw (n + 1) x).congr_deriv ?_
  have htrig : (∫ θ in (0 : ℝ)..Real.pi,
      (-Real.sin (x * Real.sin θ - ((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ)) =
      (1 / 2 : ℝ) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - (n : ℝ) * θ)) -
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - ((n + 2 : ℕ) : ℝ) * θ))) := by
    have hf1 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - (n : ℝ) * θ))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hf2 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - ((n + 2 : ℕ) : ℝ) * θ))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hf1 hf2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    let B : ℝ := x * Real.sin θ - ((n + 1 : ℕ) : ℝ) * θ
    have hB : x * Real.sin θ - ((n + 1 : ℕ) : ℝ) * θ = B := rfl
    have h1 : x * Real.sin θ - (n : ℝ) * θ = B + θ := by dsimp only [B]; push_cast; ring
    have h2 : x * Real.sin θ - ((n + 2 : ℕ) : ℝ) * θ = B - θ := by dsimp only [B]; push_cast; ring
    rw [h1, h2, hB, Real.cos_add B θ, Real.cos_sub B θ]
    ring
  rw [htrig]
  unfold besselJ
  ring

theorem hasDerivAt_besselJ (n : ℕ) (x : ℝ) :
    HasDerivAt (besselJ n) (besselJDeriv n x) x := by
  cases n with
  | zero => exact hasDerivAt_besselJ_zero x
  | succ m => exact hasDerivAt_besselJ_succ m x

/-- **Bessel Three-Term Recurrence**:
`x * (J_n(x) + J_{n+2}(x)) = 2 * (n + 1) * J_{n+1}(x)` for all `n : ℕ` and `x : ℝ`. -/
theorem mul_besselJ_add_eq (n : ℕ) (x : ℝ) :
    x * (besselJ n x + besselJ (n + 2) x) = 2 * ((n + 1 : ℕ) : ℝ) * besselJ (n + 1) x := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let Φ : ℝ → ℝ := fun θ => Real.sin (x * Real.sin θ - m * θ)
  let g : ℝ → ℝ := fun θ => Real.cos (x * Real.sin θ - m * θ) * (x * Real.cos θ - m)
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt Φ (g θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => x * Real.sin t) (x * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul x
    have h2 : HasDerivAt (fun t : ℝ => m * t) m θ := by
      simpa using (hasDerivAt_id' θ).const_mul m
    exact Real.hasDerivAt_sin (x * Real.sin θ - m * θ) |>.comp θ (h1.sub h2)
  have hgc : Continuous g := by fun_prop
  have hzero : (∫ θ in (0 : ℝ)..Real.pi, g θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.intervalIntegrable _ _)]
    dsimp only [Φ]
    have hsin_pi : Real.sin (m * Real.pi) = 0 := Real.sin_nat_mul_pi (n + 1)
    rw [Real.sin_pi, Real.sin_zero, mul_zero, mul_zero, sub_self, Real.sin_zero, zero_sub,
      Real.sin_neg, hsin_pi, neg_zero, sub_zero]
  have htrig : ∀ θ : ℝ, 2 * g θ =
      x * (Real.cos (x * Real.sin θ - (n : ℝ) * θ) +
        Real.cos (x * Real.sin θ - ((n + 2 : ℕ) : ℝ) * θ)) -
      2 * m * Real.cos (x * Real.sin θ - m * θ) := by
    intro θ
    dsimp only [g]
    let A : ℝ := x * Real.sin θ - m * θ
    have hA : x * Real.sin θ - m * θ = A := rfl
    have h1 : x * Real.sin θ - (n : ℝ) * θ = A + θ := by
      dsimp only [A, m]; push_cast; ring
    have h2 : x * Real.sin θ - ((n + 2 : ℕ) : ℝ) * θ = A - θ := by
      dsimp only [A, m]; push_cast; ring
    rw [h1, h2, hA, Real.cos_add A θ, Real.cos_sub A θ]
    ring
  have hzero2 : (∫ θ in (0 : ℝ)..Real.pi, 2 * g θ) = 0 := by
    rw [intervalIntegral.integral_const_mul, hzero, mul_zero]
  simp_rw [htrig] at hzero2
  have hf0 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - (n : ℝ) * θ))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hf2 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - ((n + 2 : ℕ) : ℝ) * θ))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hf1 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - m * θ))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((hf0.add hf2).const_mul x) (hf1.const_mul (2 * m)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hf0 hf2,
    intervalIntegral.integral_const_mul] at hzero2
  unfold besselJ
  change x * (1 / Real.pi * _ + 1 / Real.pi * _) = 2 * m * (1 / Real.pi * _)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  linarith

/-! ### Exact Identities Linking `omega4` and `besselJ` -/

/-- `Ω₄(x) = J₀(x) + J₂(x)` for all `x : ℝ`. -/
theorem omega4_eq_besselJ_zero_add_two (x : ℝ) :
    omega4 x = besselJ 0 x + besselJ 2 x := by
  have hrefl2 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 2 * θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ + 2 * θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun φ : ℝ => Real.cos (x * Real.sin φ - 2 * φ)) Real.pi (a := 0) (b := Real.pi)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_pi_sub]
    have harg : x * Real.sin θ - 2 * (Real.pi - θ) = (x * Real.sin θ + 2 * θ) - 2 * Real.pi := by
      ring
    rw [harg, Real.cos_sub_two_pi]
  have hsum02 : besselJ 0 x + besselJ 2 x =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 2 := by
    have hf0 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hf2m : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - 2 * θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hf2p : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ + 2 * θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_eq :
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
          (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 2 * θ)) =
        2 * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 2 := by
      have havg : (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 2 * θ)) =
          (1 / 2 : ℝ) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 2 * θ)) +
            (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ + 2 * θ))) := by
        linarith [hrefl2]
      rw [havg, ← intervalIntegral.integral_add hf2m hf2p, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hf0 ((hf2m.add hf2p).const_mul (1 / 2)),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [Real.cos_sub, Real.cos_add, Real.cos_two_mul]
      ring
    unfold besselJ
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat]
    calc (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
          (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 2 * θ))
      _ = (1 / Real.pi) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) +
            (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 2 * θ))) := by ring
      _ = (1 / Real.pi) * (2 * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 2) := by
          rw [hint_eq]
      _ = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 2 := by
          ring
  rw [hsum02]
  unfold omega4
  congr 1
  have hc_sin : Continuous (fun θ : ℝ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2) := by
    fun_prop
  have hc_cos : Continuous (fun θ : ℝ => Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 2) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc_sin.intervalIntegrable 0 (Real.pi / 2))
      (hc_sin.intervalIntegrable (Real.pi / 2) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc_cos.intervalIntegrable 0 (Real.pi / 2))
      (hc_cos.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hhalf1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun φ : ℝ => Real.cos (x * Real.cos φ) * (Real.sin φ) ^ 2) (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hhalf2 : (∫ θ in (Real.pi / 2)..Real.pi, Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2) =
      ∫ θ in (Real.pi / 2)..Real.pi, Real.cos (x * Real.sin θ) * (Real.cos θ) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun φ : ℝ => Real.cos (x * Real.cos φ) * (Real.sin φ) ^ 2) (3 * Real.pi / 2)
      (a := Real.pi / 2) (b := Real.pi)
    have h1 : 3 * Real.pi / 2 - Real.pi = Real.pi / 2 := by ring
    have h2 : 3 * Real.pi / 2 - Real.pi / 2 = Real.pi := by ring
    rw [h1, h2] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have harg : 3 * Real.pi / 2 - θ = (Real.pi / 2 - θ) + Real.pi := by ring
    rw [harg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      mul_neg, Real.cos_neg, neg_sq]
  rw [hhalf1, hhalf2]

/-- `x * Ω₄(x) = 2 * J₁(x)` for all `x : ℝ`. -/
theorem mul_omega4_eq_two_besselJ_one (x : ℝ) :
    x * omega4 x = 2 * besselJ 1 x := by
  rw [omega4_eq_besselJ_zero_add_two]
  simpa using mul_besselJ_add_eq 0 x

theorem omega4_eq_two_besselJ_one_div {x : ℝ} (hx : x ≠ 0) :
    omega4 x = 2 * besselJ 1 x / x := by
  rw [eq_div_iff hx, mul_comm, mul_omega4_eq_two_besselJ_one]

/-- Derivative of `omega4` everywhere on `ℝ`: `HasDerivAt omega4 (omega4Deriv x) x`. -/
theorem hasDerivAt_omega4 (x : ℝ) : HasDerivAt omega4 (omega4Deriv x) x := by
  have hfn : omega4 = fun y => besselJ 0 y + besselJ 2 y := by
    ext y; exact omega4_eq_besselJ_zero_add_two y
  rw [hfn]
  refine ((hasDerivAt_besselJ_zero x).add (hasDerivAt_besselJ_succ 1 x)).congr_deriv ?_
  unfold omega4Deriv
  ring

theorem omega4Deriv_eq_neg_two_besselJ_two_div {x : ℝ} (hx : x ≠ 0) :
    omega4Deriv x = -2 * besselJ 2 x / x := by
  unfold omega4Deriv
  rw [eq_div_iff hx]
  have hrec := mul_besselJ_add_eq 1 x
  push_cast at hrec
  linarith

/-- Radial scale derivative of `omega4 (ρ * t)`:
`d/dρ Ω₄(ρ * t) = -2 * J₂(ρ * t) / ρ` for all `t : ℝ` and `ρ ≠ 0`. -/
theorem hasDerivAt_omega4_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega4 (s * t)) (-2 * besselJ 2 (ρ * t) / ρ) ρ := by
  have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp : HasDerivAt (fun s : ℝ => omega4 (s * t)) (omega4Deriv (ρ * t) * t) ρ := by
    simpa only [Function.comp_def] using (hasDerivAt_omega4 (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  by_cases ht : t = 0
  · subst ht
    rw [mul_zero, mul_zero, besselJ_succ_at_zero, mul_zero, zero_div]
  · rw [omega4Deriv_eq_neg_two_besselJ_two_div (mul_ne_zero hρ ht)]
    field_simp [hρ, ht]

/-- Uniform bound on the radial difference quotient of `omega4` at `ρ = 1` for all `t ∈ ℝ` and
`ε > 0`. -/
theorem abs_omega4_diff_quotient_le (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |(omega4 ((1 + ε) * t) - omega4 t) / ε| ≤ 2 := by
  have h1le : (1 : ℝ) ≤ 1 + ε := by linarith
  let g : ℝ → ℝ := fun s => -2 * besselJ 2 (s * t) / s
  have hg_cont : ContinuousOn g (Set.uIcc 1 (1 + ε)) := by
    rw [Set.uIcc_of_le h1le]
    intro s hs
    have hs_ne : s ≠ 0 := by linarith [hs.1]
    have hc1 : ContinuousAt (fun u : ℝ => -2 * besselJ 2 (u * t)) s :=
      (continuous_const.mul ((continuous_besselJ 2).comp (continuous_id.mul continuous_const))).continuousAt
    exact (hc1.div continuousAt_id hs_ne).continuousWithinAt
  have hderiv : ∀ s ∈ Set.uIcc 1 (1 + ε),
      HasDerivAt (fun u : ℝ => omega4 (u * t)) (g s) s := by
    rw [Set.uIcc_of_le h1le]
    intro s hs
    exact hasDerivAt_omega4_scale t (by linarith [hs.1])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
  rw [one_mul] at hftc
  have hnorm_int : |omega4 ((1 + ε) * t) - omega4 t| ≤ 2 * |(1 + ε) - 1| := by
    rw [← hftc, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le h1le] at hs
    have hs1 : 1 ≤ s := hs.1.le
    have hs_pos : 0 < s := by linarith
    rw [Real.norm_eq_abs]
    dsimp only [g]
    rw [abs_div, abs_mul, abs_of_pos hs_pos]
    have hnum : |-2| * |besselJ 2 (s * t)| ≤ 2 := by
      have hb := abs_besselJ_le_one 2 (s * t)
      norm_num at *
      linarith
    calc |-2| * |besselJ 2 (s * t)| / s
      _ ≤ 2 / s := div_le_div_of_nonneg_right hnum hs_pos.le
      _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hs1
      _ = 2 := by norm_num
  have habs_eps : |(1 + ε) - 1| = ε := by
    rw [show (1 + ε) - 1 = ε by ring, abs_of_pos hε]
  rw [habs_eps] at hnorm_int
  rw [abs_div, abs_of_pos hε]
  exact (div_le_iff₀ hε).mpr hnorm_int

/-! ### Second Derivatives, Curvature Identities, and Bessel's ODE -/

theorem hasDerivAt_omega4Deriv (x : ℝ) : HasDerivAt omega4Deriv (omega4Deriv2 x) x := by
  unfold omega4Deriv omega4Deriv2
  have hd : HasDerivAt (fun u => -(besselJ 1 u + besselJ 3 u) / 2)
      (-((besselJ 0 x - besselJ 2 x) / 2 + (besselJ 2 x - besselJ 4 x) / 2) / 2) x :=
    (((hasDerivAt_besselJ_succ 0 x).add (hasDerivAt_besselJ_succ 2 x)).neg).div_const 2
  refine hd.congr_deriv ?_
  ring

theorem hasDerivAt_besselJ2Deriv (x : ℝ) :
    HasDerivAt (besselJDeriv 2) (besselJ2Deriv2 x) x := by
  unfold besselJDeriv besselJ2Deriv2
  have hd : HasDerivAt (fun u => (besselJ 1 u - besselJ 3 u) / 2)
      (((besselJ 0 x - besselJ 2 x) / 2 - (besselJ 2 x - besselJ 4 x) / 2) / 2) x :=
    ((hasDerivAt_besselJ_succ 0 x).sub (hasDerivAt_besselJ_succ 2 x)).div_const 2
  refine hd.congr_deriv ?_
  ring

theorem abs_besselJ2Deriv2_le_one (x : ℝ) : |besselJ2Deriv2 x| ≤ 1 := by
  unfold besselJ2Deriv2
  have h0 := abs_besselJ_le_one 0 x
  have h2 := abs_besselJ_le_one 2 x
  have h4 := abs_besselJ_le_one 4 x
  rw [abs_le] at h0 h2 h4 ⊢
  constructor <;> linarith

/-- Global curvature bound `|Ω₄''(x)| ≤ 1 / 4` for all `x : ℝ`. -/
theorem abs_omega4Deriv2_le_quarter (x : ℝ) : |omega4Deriv2 x| ≤ 1 / 4 := by
  have hrefl4 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 4 * θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ + 4 * θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun φ : ℝ => Real.cos (x * Real.sin φ - 4 * φ)) Real.pi (a := 0) (b := Real.pi)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_pi_sub]
    have harg : x * Real.sin θ - 4 * (Real.pi - θ) =
        ((x * Real.sin θ + 4 * θ) - 2 * Real.pi) - 2 * Real.pi := by ring
    rw [harg, Real.cos_sub_two_pi, Real.cos_sub_two_pi]
  have hint_eq : omega4Deriv2 x =
      -(2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.sin θ) * ((Real.sin θ) ^ 2 * (Real.cos θ) ^ 2) := by
    have hf0 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hf4m : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - 4 * θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hf4p : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ + 4 * θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hdiff4 :
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) -
          (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 4 * θ)) =
        8 * ∫ θ in (0 : ℝ)..Real.pi,
          Real.cos (x * Real.sin θ) * ((Real.sin θ) ^ 2 * (Real.cos θ) ^ 2) := by
      have havg : (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 4 * θ)) =
          (1 / 2 : ℝ) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 4 * θ)) +
            (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ + 4 * θ))) := by
        linarith [hrefl4]
      rw [havg, ← intervalIntegral.integral_add hf4m hf4p, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hf0 ((hf4m.add hf4p).const_mul (1 / 2)),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [Real.cos_sub, Real.cos_add]
      have h4 : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
      rw [h4, Real.cos_two_mul, Real.cos_two_mul, Real.sin_sq]
      ring
    unfold omega4Deriv2 besselJ
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat]
    calc -((1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) -
            (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 4 * θ))) / 4
      _ = -(1 / (4 * Real.pi)) *
            ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) -
              (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - 4 * θ))) := by ring
      _ = -(1 / (4 * Real.pi)) *
            (8 * ∫ θ in (0 : ℝ)..Real.pi,
              Real.cos (x * Real.sin θ) * ((Real.sin θ) ^ 2 * (Real.cos θ) ^ 2)) := by
          rw [hdiff4]
      _ = -(2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (x * Real.sin θ) * ((Real.sin θ) ^ 2 * (Real.cos θ) ^ 2) := by ring
  have hint_quarter : (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2) =
      Real.pi / 8 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => t / 8 - Real.sin (4 * t) / 32)
          ((Real.sin θ) ^ 2 * (Real.cos θ) ^ 2) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => t / 8) (1 / 8) θ := (hasDerivAt_id' θ).div_const 8
      have h2 : HasDerivAt (fun t : ℝ => 4 * t) 4 θ := by
        simpa using (hasDerivAt_id' θ).const_mul 4
      have h3 : HasDerivAt (fun t : ℝ => Real.sin (4 * t) / 32) (Real.cos (4 * θ) * 4 / 32) θ :=
        (Real.hasDerivAt_sin (4 * θ) |>.comp θ h2).div_const 32
      refine (h1.sub h3).congr_deriv ?_
      have h4 : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
      rw [h4, Real.cos_two_mul, Real.cos_two_mul, Real.sin_sq]
      ring
    have hc : Continuous (fun θ : ℝ => (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    have hsin4pi : Real.sin (4 * Real.pi) = 0 := by
      rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, Real.sin_two_mul]
      simp
    rw [hsin4pi, mul_zero, Real.sin_zero]
    ring
  rw [hint_eq, abs_mul, abs_neg, abs_of_pos (div_pos two_pos Real.pi_pos)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf : IntervalIntegrable
      (fun θ => Real.cos (x * Real.sin θ) * ((Real.sin θ) ^ 2 * (Real.cos θ) ^ 2))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun θ => (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2)
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hle : |∫ θ in (0 : ℝ)..Real.pi,
      Real.cos (x * Real.sin θ) * ((Real.sin θ) ^ 2 * (Real.cos θ) ^ 2)| ≤ Real.pi / 8 := by
    rw [← hint_quarter]
    refine (intervalIntegral.abs_integral_le_integral_abs
      (f := fun θ => Real.cos (x * Real.sin θ) * ((Real.sin θ) ^ 2 * (Real.cos θ) ^ 2))
      (μ := volume) hpi.le).trans ?_
    refine intervalIntegral.integral_mono_on hpi.le hf.abs hg fun θ _ => ?_
    have hnn : 0 ≤ (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2 := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)
  calc (2 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi,
      Real.cos (x * Real.sin θ) * ((Real.sin θ) ^ 2 * (Real.cos θ) ^ 2)|
    _ ≤ (2 / Real.pi) * (Real.pi / 8) := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_two hpi.le)
    _ = 1 / 4 := by field_simp [hpi.ne']; ring

/-- Large-argument formula for `Ω₄''(x)`: `Ω₄''(x) = -2 J₁(x) / x + 6 J₂(x) / x²` (`x ≠ 0`). -/
theorem omega4Deriv2_eq_large {x : ℝ} (hx : x ≠ 0) :
    omega4Deriv2 x = -2 * besselJ 1 x / x + 6 * besselJ 2 x / x ^ 2 := by
  unfold omega4Deriv2
  have hrec0 := mul_besselJ_add_eq 0 x
  have hrec1 := mul_besselJ_add_eq 1 x
  have hrec2 := mul_besselJ_add_eq 2 x
  push_cast at hrec0 hrec1 hrec2
  have hx2 : 4 * x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)
  apply mul_left_cancel₀ hx2
  have hRHS : 4 * x ^ 2 * (-2 * besselJ 1 x / x + 6 * besselJ 2 x / x ^ 2) =
      -8 * x * besselJ 1 x + 24 * besselJ 2 x := by
    field_simp [hx]
    ring
  rw [hRHS]
  have hLHS : 4 * x ^ 2 * (-(besselJ 0 x - besselJ 4 x) / 4) =
      -(x * (x * besselJ 0 x)) + x * (x * besselJ 4 x) := by ring
  rw [hLHS]
  have h0 : x * besselJ 0 x = 2 * besselJ 1 x - x * besselJ 2 x := by linarith
  have h4 : x * besselJ 4 x = 6 * besselJ 3 x - x * besselJ 2 x := by linarith
  have h3 : x * besselJ 3 x = 4 * besselJ 2 x - x * besselJ 1 x := by linarith
  rw [h0, h4]
  calc -(x * (2 * besselJ 1 x - x * besselJ 2 x)) + x * (6 * besselJ 3 x - x * besselJ 2 x)
    _ = -2 * x * besselJ 1 x + 6 * (x * besselJ 3 x) := by ring
    _ = -8 * x * besselJ 1 x + 24 * besselJ 2 x := by rw [h3]; ring

/-- Large-argument formula for `J₂''(x)`:
`J₂''(x) = -(J₁(x) - J₃(x)) / (2 x) - (1 - 4 / x²) J₂(x)` (`x ≠ 0`). -/
theorem besselJ2Deriv2_eq_large {x : ℝ} (hx : x ≠ 0) :
    besselJ2Deriv2 x =
      -(besselJ 1 x - besselJ 3 x) / (2 * x) - (1 - 4 / x ^ 2) * besselJ 2 x := by
  unfold besselJ2Deriv2
  have hrec0 := mul_besselJ_add_eq 0 x
  have hrec1 := mul_besselJ_add_eq 1 x
  have hrec2 := mul_besselJ_add_eq 2 x
  push_cast at hrec0 hrec1 hrec2
  have hx2 : 4 * x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)
  apply mul_left_cancel₀ hx2
  have hRHS : 4 * x ^ 2 *
      (-(besselJ 1 x - besselJ 3 x) / (2 * x) - (1 - 4 / x ^ 2) * besselJ 2 x) =
      -2 * x * (besselJ 1 x - besselJ 3 x) - (4 * x ^ 2 - 16) * besselJ 2 x := by
    field_simp [hx]
    ring
  rw [hRHS]
  have hLHS : 4 * x ^ 2 * ((besselJ 0 x - 2 * besselJ 2 x + besselJ 4 x) / 4) =
      x * (x * besselJ 0 x) - 2 * x ^ 2 * besselJ 2 x + x * (x * besselJ 4 x) := by ring
  rw [hLHS]
  have h0 : x * besselJ 0 x = 2 * besselJ 1 x - x * besselJ 2 x := by linarith
  have h4 : x * besselJ 4 x = 6 * besselJ 3 x - x * besselJ 2 x := by linarith
  rw [h0, h4]
  calc x * (2 * besselJ 1 x - x * besselJ 2 x) - 2 * x ^ 2 * besselJ 2 x +
      x * (6 * besselJ 3 x - x * besselJ 2 x)
    _ = -2 * x * (besselJ 1 x - besselJ 3 x) + 4 * (x * (besselJ 1 x + besselJ 3 x)) -
        4 * x ^ 2 * besselJ 2 x := by ring
    _ = -2 * x * (besselJ 1 x - besselJ 3 x) - (4 * x ^ 2 - 16) * besselJ 2 x := by
        rw [hrec1]; ring

/-- Second derivative of `besselJ (n + 1)` everywhere on `ℝ`. -/
def besselJSuccDeriv2 (n : ℕ) (x : ℝ) : ℝ :=
  (besselJDeriv n x - besselJDeriv (n + 2) x) / 2

theorem hasDerivAt_besselJDeriv_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (besselJDeriv (n + 1)) (besselJSuccDeriv2 n x) x := by
  unfold besselJDeriv besselJSuccDeriv2
  exact ((hasDerivAt_besselJ n x).sub (hasDerivAt_besselJ (n + 2) x)).div_const 2

/-- **Bessel's Second-Order Differential Equation** for all `n ≥ 1`:
`x² J_{n+1}''(x) + x J_{n+1}'(x) + (x² - (n + 1)²) J_{n+1}(x) = 0`. -/
theorem bessel_ode_succ (n : ℕ) (x : ℝ) :
    x ^ 2 * besselJSuccDeriv2 n x + x * besselJDeriv (n + 1) x +
      (x ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2) * besselJ (n + 1) x = 0 := by
  cases n with
  | zero =>
    unfold besselJSuccDeriv2 besselJDeriv
    have hrec0 := mul_besselJ_add_eq 0 x
    have hrec1 := mul_besselJ_add_eq 1 x
    push_cast at hrec0 hrec1 ⊢
    have h1 : x ^ 2 * ((-besselJ 1 x - (besselJ 1 x - besselJ 3 x) / 2) / 2) +
        x * ((besselJ 0 x - besselJ 2 x) / 2) + (x ^ 2 - 1 ^ 2) * besselJ 1 x =
        (1 / 4) * x * (x * (besselJ 1 x + besselJ 3 x)) +
        (1 / 2) * (x * (besselJ 0 x + besselJ 2 x)) - x * besselJ 2 x - besselJ 1 x := by
      ring
    rw [h1, hrec1, hrec0]
    ring
  | succ m =>
    unfold besselJSuccDeriv2 besselJDeriv
    have hrec_prev := mul_besselJ_add_eq m x
    have hrec_cur := mul_besselJ_add_eq (m + 1) x
    have hrec_next := mul_besselJ_add_eq (m + 2) x
    push_cast at hrec_prev hrec_cur hrec_next ⊢
    have h1 :
        x ^ 2 * (((besselJ m x - besselJ (m + 2) x) / 2 -
            (besselJ (m + 2) x - besselJ (m + 4) x) / 2) / 2) +
          x * ((besselJ (m + 1) x - besselJ (m + 3) x) / 2) +
          (x ^ 2 - ((m : ℝ) + 1 + 1) ^ 2) * besselJ (m + 2) x =
        (1 / 4) * x * (x * (besselJ m x + besselJ (m + 2) x)) +
          (1 / 4) * x * (x * (besselJ (m + 2) x + besselJ (m + 4) x)) +
          (1 / 2) * (x * (besselJ (m + 1) x - besselJ (m + 3) x)) -
          ((m : ℝ) + 2) ^ 2 * besselJ (m + 2) x := by
      ring
    rw [h1, hrec_prev, hrec_next]
    have h2 :
        1 / 4 * x * (2 * ((m : ℝ) + 1) * besselJ (m + 1) x) +
          1 / 4 * x * (2 * ((m : ℝ) + 2 + 1) * besselJ (m + 3) x) +
          1 / 2 * (x * (besselJ (m + 1) x - besselJ (m + 3) x)) -
          ((m : ℝ) + 2) ^ 2 * besselJ (m + 2) x =
        (((m : ℝ) + 2) / 2) * (x * (besselJ (m + 1) x + besselJ (m + 3) x)) -
          ((m : ℝ) + 2) ^ 2 * besselJ (m + 2) x := by
      ring
    rw [h2, hrec_cur]
    ring

/-! ### Quadratic Linear-Interpolation Lower Bound via Rolle's Theorem -/

/-- **Quadratic Linear-Interpolation Lower Bound**:
If `f : ℝ → ℝ` has first derivative `f'` and second derivative `f''` on `[a, b]` (`a ≤ b`) with
`|f''(s)| ≤ M` (`0 ≤ M`) for all `s ∈ (a, b)`, then for every `t ∈ [a, b]`:

  `min (f a) (f b) - M * (b - a) ^ 2 / 8 ≤ f t`. -/
theorem le_of_second_deriv_bound {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hf1 : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (hf2 : ∀ s ∈ Set.Ioo a b, HasDerivAt f' (f'' s) s)
    (hbnd : ∀ s ∈ Set.Ioo a b, |f'' s| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    min (f a) (f b) - M * (b - a) ^ 2 / 8 ≤ f t := by
  have hq : 0 ≤ M * (b - a) ^ 2 / 8 := by positivity
  have _ := hab
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · linarith [min_le_left (f a) (f b)]
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · linarith [min_le_right (f a) (f t)]
  have hab_lt : a < b := hta.trans htb
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have hdenom_pos : 0 < (t - a) * (b - t) := mul_pos (sub_pos.mpr hta) (sub_pos.mpr htb)
  let L : ℝ → ℝ := fun s => ((b - s) * f a + (s - a) * f b) / (b - a)
  let K : ℝ := (L t - f t) / ((t - a) * (b - t))
  let φ : ℝ → ℝ := fun s => f s - L s + K * ((s - a) * (b - s))
  let φ' : ℝ → ℝ := fun s => f' s - (f b - f a) / (b - a) + K * (a + b - 2 * s)
  have hφ_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt φ (φ' s) s := by
    intro s hs
    have hL : HasDerivAt L ((f b - f a) / (b - a)) s := by
      have h1 : HasDerivAt (fun u => (b - u) * f a) ((0 - 1) * f a) s :=
        ((hasDerivAt_const s b).sub (hasDerivAt_id' s)).mul_const (f a)
      have h2 : HasDerivAt (fun u => (u - a) * f b) ((1 - 0) * f b) s :=
        ((hasDerivAt_id' s).sub (hasDerivAt_const s a)).mul_const (f b)
      refine ((h1.add h2).div_const (b - a)).congr_deriv ?_
      ring
    have hQ : HasDerivAt (fun u => K * ((u - a) * (b - u))) (K * (a + b - 2 * s)) s := by
      have h1 : HasDerivAt (fun u => u - a) (1 - 0) s :=
        (hasDerivAt_id' s).sub (hasDerivAt_const s a)
      have h2 : HasDerivAt (fun u => b - u) (0 - 1) s :=
        (hasDerivAt_const s b).sub (hasDerivAt_id' s)
      refine ((h1.mul h2).const_mul K).congr_deriv ?_
      ring
    exact ((hf1 s hs).sub hL).add hQ
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun s hs =>
    (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hφ_a : φ a = 0 := by
    dsimp only [φ, L]
    field_simp [hba_pos.ne']
    ring
  have hφ_b : φ b = 0 := by
    dsimp only [φ, L]
    field_simp [hba_pos.ne']
    ring
  have hφ_t : φ t = 0 := by
    dsimp only [φ, K]
    field_simp [hdenom_pos.ne']
    ring
  obtain ⟨c₁, hc₁_mem, hc₁_zero⟩ := exists_hasDerivAt_eq_zero hta
    (hφ_cont.mono (Set.Icc_subset_Icc_right htb.le))
    (hφ_a.trans hφ_t.symm)
    (fun s hs => hφ_deriv s ⟨hs.1.le, hs.2.le.trans htb.le⟩)
  obtain ⟨c₂, hc₂_mem, hc₂_zero⟩ := exists_hasDerivAt_eq_zero htb
    (hφ_cont.mono (Set.Icc_subset_Icc_left hta.le))
    (hφ_t.trans hφ_b.symm)
    (fun s hs => hφ_deriv s ⟨hta.le.trans hs.1.le, hs.2.le⟩)
  have hc₁_lt_c₂ : c₁ < c₂ := hc₁_mem.2.trans hc₂_mem.1
  have hφ'_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt φ' (f'' s - 2 * K) s := by
    intro s hs
    have hlin : HasDerivAt (fun u => K * (a + b - 2 * u)) (-2 * K) s := by
      have h1 : HasDerivAt (fun u => a + b - 2 * u) (0 - 2 * 1) s :=
        (hasDerivAt_const s (a + b)).sub ((hasDerivAt_id' s).const_mul 2)
      refine (h1.const_mul K).congr_deriv ?_
      ring
    refine (((hf2 s hs).sub_const ((f b - f a) / (b - a))).add hlin).congr_deriv ?_
    ring
  have hsub_oo : Set.Icc c₁ c₂ ⊆ Set.Ioo a b := fun s hs =>
    ⟨lt_of_lt_of_le hc₁_mem.1 hs.1, lt_of_le_of_lt hs.2 hc₂_mem.2⟩
  have hφ'_cont : ContinuousOn φ' (Set.Icc c₁ c₂) := fun s hs =>
    (hφ'_deriv s (hsub_oo hs)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_hasDerivAt_eq_zero hc₁_lt_c₂ hφ'_cont
    (hc₁_zero.trans hc₂_zero.symm)
    (fun s hs => hφ'_deriv s (hsub_oo ⟨hs.1.le, hs.2.le⟩))
  have hξ_ab : ξ ∈ Set.Ioo a b := hsub_oo ⟨hξ_mem.1.le, hξ_mem.2.le⟩
  have hK_le : K ≤ M / 2 := by
    have h1 : f'' ξ = 2 * K := by linarith
    have h2 : f'' ξ ≤ M := (le_abs_self _).trans (hbnd ξ hξ_ab)
    linarith
  have hprod_le : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * t - a - b)]
  have hdiff_le : L t - f t ≤ M * (b - a) ^ 2 / 8 := by
    have h1 : L t - f t = K * ((t - a) * (b - t)) := by
      dsimp only [K]
      field_simp [hdenom_pos.ne']
    rw [h1]
    calc K * ((t - a) * (b - t))
      _ ≤ (M / 2) * ((t - a) * (b - t)) :=
          mul_le_mul_of_nonneg_right hK_le hdenom_pos.le
      _ ≤ (M / 2) * ((b - a) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = M * (b - a) ^ 2 / 8 := by ring
  have hL_ge : min (f a) (f b) ≤ L t := by
    dsimp only [L]
    rw [le_div_iff₀ hba_pos]
    have hma : min (f a) (f b) ≤ f a := min_le_left _ _
    have hmb : min (f a) (f b) ≤ f b := min_le_right _ _
    have hbt : 0 ≤ b - t := sub_nonneg.mpr htb.le
    have hta' : 0 ≤ t - a := sub_nonneg.mpr hta.le
    nlinarith
  linarith

end

end TruthMines.UnitDistanceDensity4D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Seven- and Five-Dimensional Spherical Fourier Profiles `Ω₇`, `Ω₅`, and `sinc`

Defines the elementary spherical Bessel radial Fourier profiles for `S⁶ ⊂ ℝ⁷` and `S⁴ ⊂ ℝ⁵`:

* `omega7 x = 15 * ((3 - x²) * sin x - 3 * x * cos x) / x⁵` (`omega7 0 = 1`),
* `omega5 x = 3 * (sin x - x * cos x) / x³` (`omega5 0 = 1`),

together with `Real.sinc x = sin x / x` (`sinc 0 = 1`), and proves:
1. Exact 1D ultraspherical integral representations for `Real.sinc`, `omega5`, and `omega7`.
2. Uniform bounds `|omega5 x| ≤ 1`, `|omega7 x| ≤ 1`, and asymptotic decay envelopes for `x > 0`.
3. The radial scale-derivative ladder (`ρ ≠ 0`) connecting `omega7` → `omega5` → `Real.sinc` → `cos`.
4. Universal quadratic-quartic envelopes around `0` and global second-order Taylor remainder bounds
   (`≤ (y - y₀)² / 6`, `≤ (y - y₀)² / 10`, `≤ (y - y₀)² / 14`) for all `y ∈ ℝ` and `y₀ ≠ 0`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity11D

noncomputable section

open MeasureTheory Set

/-- Five-dimensional spherical Fourier profile `Ω₅(x) = 3 (sin x - x cos x) / x³` (`Ω₅(0) = 1`). -/
def omega5 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 3 * (Real.sin x - x * Real.cos x) / x ^ 3

/-- Seven-dimensional spherical Fourier profile
`Ω₇(x) = 15 ((3 - x²) sin x - 3 x cos x) / x⁵` (`Ω₇(0) = 1`). -/
def omega7 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 5

@[simp] theorem omega5_zero : omega5 0 = 1 := by simp [omega5]
@[simp] theorem omega7_zero : omega7 0 = 1 := by simp [omega7]

theorem omega5_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega5 x = 3 * (Real.sin x - x * Real.cos x) / x ^ 3 := by simp [omega5, hx]

theorem omega7_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega7 x = 15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 5 := by simp [omega7, hx]

/-- Helper: `HasDerivAt` via pointwise derivative simplification on polynomials. -/
private theorem poly_integral_helper {a b : ℝ} {F f : ℝ → ℝ}
    (hd : ∀ u ∈ Set.uIcc a b, HasDerivAt F (f u) u) (hf : Continuous f) :
    (∫ u in a..b, f u) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable a b)

/-- Exact 1D integral representation `sinc x = (1 / 2) * ∫ u in (-1)..1, cos (x * u)`. -/
theorem sinc_eq_integral (x : ℝ) :
    Real.sinc x = (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp
    norm_num
  · let F : ℝ → ℝ := fun u => Real.sin (x * u) / x
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (Real.cos (x * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun v : ℝ => x * v) x u := by
        simpa using (hasDerivAt_id' u).const_mul x
      have h2 : HasDerivAt F (Real.cos (x * u) * x / x) u := (h1.sin).div_const x
      rwa [mul_div_cancel_right₀ _ hx] at h2
    have hcont : Continuous (fun u : ℝ => Real.cos (x * u)) := by fun_prop
    rw [poly_integral_helper hderiv hcont]
    dsimp only [F]
    rw [Real.sinc_of_ne_zero hx, mul_one, mul_neg_one, Real.sin_neg]
    field_simp [hx]
    ring

/-- Exact 1D ultraspherical integral representation
`omega5 x = (3 / 4) * ∫ u in (-1)..1, (1 - u²) * cos (x * u)`. -/
theorem omega5_eq_integral (x : ℝ) :
    omega5 x = (3 / 4 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp only [omega5_zero, zero_mul, Real.cos_zero, mul_one]
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ => v - v ^ 3 / 3) (1 - u ^ 2) u := by
      intro u _
      have h := (hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 3)
      convert h using 1
      push_cast; ring
    rw [poly_integral_helper hderiv (by fun_prop)]
    norm_num
  · let F : ℝ → ℝ := fun u =>
      (((1 - u ^ 2) * x ^ 2 + 2) * Real.sin (x * u) - 2 * u * x * Real.cos (x * u)) / x ^ 3
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - u ^ 2) * Real.cos (x * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun v : ℝ => x * v) x u := by
        simpa using (hasDerivAt_id' u).const_mul x
      have hsin : HasDerivAt (fun v : ℝ => Real.sin (x * v)) (Real.cos (x * u) * x) u := hlin.sin
      have hcos : HasDerivAt (fun v : ℝ => Real.cos (x * v)) (-Real.sin (x * u) * x) u := hlin.cos
      have hp1 : HasDerivAt (fun v : ℝ => (1 - v ^ 2) * x ^ 2 + 2) (-2 * u * x ^ 2) u := by
        have h := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)).mul_const (x ^ 2)).add
          (hasDerivAt_const u (2 : ℝ))
        convert h using 1
        push_cast; ring
      have hp2 : HasDerivAt (fun v : ℝ => 2 * v * x) (2 * x) u := by
        have h := ((hasDerivAt_id' u).const_mul 2).mul_const x
        convert h using 1; ring
      have htot : HasDerivAt F
          (((-2 * u * x ^ 2) * Real.sin (x * u) + ((1 - u ^ 2) * x ^ 2 + 2) * (Real.cos (x * u) * x) -
            ((2 * x) * Real.cos (x * u) + (2 * u * x) * (-Real.sin (x * u) * x))) / x ^ 3) u :=
        (((hp1.mul hsin).sub (hp2.mul hcos)).div_const (x ^ 3))
      convert htot using 1
      field_simp [hx]
      ring
    rw [poly_integral_helper hderiv (by fun_prop)]
    dsimp only [F]
    rw [omega5_of_ne_zero hx, mul_one, mul_neg_one, Real.sin_neg, Real.cos_neg]
    field_simp [hx]
    ring

/-- Exact 1D ultraspherical integral representation
`omega7 x = (15 / 16) * ∫ u in (-1)..1, (1 - u²)² * cos (x * u)`. -/
theorem omega7_eq_integral (x : ℝ) :
    omega7 x = (15 / 16 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp only [omega7_zero, zero_mul, Real.cos_zero, mul_one]
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ => v - 2 * v ^ 3 / 3 + v ^ 5 / 5) ((1 - u ^ 2) ^ 2) u := by
      intro u _
      have h := ((hasDerivAt_id' u).sub (((hasDerivAt_pow 3 u).const_mul 2).div_const 3)).add
        ((hasDerivAt_pow 5 u).div_const 5)
      convert h using 1
      push_cast; ring
    rw [poly_integral_helper hderiv (by fun_prop)]
    norm_num
  · let F : ℝ → ℝ := fun u =>
      (((1 - 2 * u ^ 2 + u ^ 4) * x ^ 4 + (4 - 12 * u ^ 2) * x ^ 2 + 24) * Real.sin (x * u) +
        ((-4 * u + 4 * u ^ 3) * x ^ 3 - 24 * u * x) * Real.cos (x * u)) / x ^ 5
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - u ^ 2) ^ 2 * Real.cos (x * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun v : ℝ => x * v) x u := by
        simpa using (hasDerivAt_id' u).const_mul x
      have hsin : HasDerivAt (fun v : ℝ => Real.sin (x * v)) (Real.cos (x * u) * x) u := hlin.sin
      have hcos : HasDerivAt (fun v : ℝ => Real.cos (x * v)) (-Real.sin (x * u) * x) u := hlin.cos
      have hP : HasDerivAt
          (fun v : ℝ => (1 - 2 * v ^ 2 + v ^ 4) * x ^ 4 + (4 - 12 * v ^ 2) * x ^ 2 + 24)
          ((-4 * u + 4 * u ^ 3) * x ^ 4 - 24 * u * x ^ 2) u := by
        have ha : HasDerivAt (fun v : ℝ => 1 - 2 * v ^ 2 + v ^ 4) (-4 * u + 4 * u ^ 3) u := by
          have h := ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul 2)).add
            (hasDerivAt_pow 4 u)
          convert h using 1; push_cast; ring
        have hb : HasDerivAt (fun v : ℝ => 4 - 12 * v ^ 2) (-24 * u) u := by
          have h := (hasDerivAt_const u (4 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul 12)
          convert h using 1; push_cast; ring
        have h := ((ha.mul_const (x ^ 4)).add (hb.mul_const (x ^ 2))).add (hasDerivAt_const u 24)
        convert h using 1; ring
      have hQ : HasDerivAt
          (fun v : ℝ => (-4 * v + 4 * v ^ 3) * x ^ 3 - 24 * v * x)
          ((-4 + 12 * u ^ 2) * x ^ 3 - 24 * x) u := by
        have hc : HasDerivAt (fun v : ℝ => -4 * v + 4 * v ^ 3) (-4 + 12 * u ^ 2) u := by
          have h := ((hasDerivAt_id' u).const_mul (-4)).add ((hasDerivAt_pow 3 u).const_mul 4)
          convert h using 1; push_cast; ring
        have hd : HasDerivAt (fun v : ℝ => 24 * v * x) (24 * x) u := by
          have h := ((hasDerivAt_id' u).const_mul 24).mul_const x
          convert h using 1; ring
        exact (hc.mul_const (x ^ 3)).sub hd
      have htot : HasDerivAt F
          (((((-4 * u + 4 * u ^ 3) * x ^ 4 - 24 * u * x ^ 2) * Real.sin (x * u) +
              ((1 - 2 * u ^ 2 + u ^ 4) * x ^ 4 + (4 - 12 * u ^ 2) * x ^ 2 + 24) *
                (Real.cos (x * u) * x)) +
            (((-4 + 12 * u ^ 2) * x ^ 3 - 24 * x) * Real.cos (x * u) +
              ((-4 * u + 4 * u ^ 3) * x ^ 3 - 24 * u * x) * (-Real.sin (x * u) * x))) / x ^ 5) u :=
        (((hP.mul hsin).add (hQ.mul hcos)).div_const (x ^ 5))
      convert htot using 1
      field_simp [hx]
      ring
    rw [poly_integral_helper hderiv (by fun_prop)]
    dsimp only [F]
    rw [omega7_of_ne_zero hx, mul_one, mul_neg_one, Real.sin_neg, Real.cos_neg]
    field_simp [hx]
    ring

theorem integral_one_sub_sq :
    (∫ u in (-1 : ℝ)..1, (1 : ℝ) - u ^ 2) = 4 / 3 := by
  have h := omega5_eq_integral 0
  simp only [omega5_zero, zero_mul, Real.cos_zero, mul_one] at h
  linarith

theorem integral_one_sub_sq_sq :
    (∫ u in (-1 : ℝ)..1, ((1 : ℝ) - u ^ 2) ^ 2) = 16 / 15 := by
  have h := omega7_eq_integral 0
  simp only [omega7_zero, zero_mul, Real.cos_zero, mul_one] at h
  linarith

theorem abs_omega5_le_one (x : ℝ) : |omega5 x| ≤ 1 := by
  rw [omega5_eq_integral, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  have hle : |∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * Real.cos (x * u)| ≤
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) (by norm_num) ?_
      ((by fun_prop : Continuous fun u : ℝ => (1 : ℝ) - u ^ 2).intervalIntegrable _ _)
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu2]
    exact mul_le_of_le_one_right hu2 (Real.abs_cos_le_one _)
  rw [integral_one_sub_sq] at hle
  linarith

theorem abs_omega7_le_one (x : ℝ) : |omega7 x| ≤ 1 := by
  rw [omega7_eq_integral, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16)]
  have hle : |∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * Real.cos (x * u)| ≤
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) (by norm_num) ?_
      ((by fun_prop : Continuous fun u : ℝ => ((1 : ℝ) - u ^ 2) ^ 2).intervalIntegrable _ _)
    refine Filter.Eventually.of_forall fun u _ => ?_
    have hu2 : 0 ≤ (1 - u ^ 2) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu2]
    exact mul_le_of_le_one_right hu2 (Real.abs_cos_le_one _)
  rw [integral_one_sub_sq_sq] at hle
  linarith

/-! ## Asymptotic Tail Envelopes (`x > 0`) -/

theorem abs_sinc_le_inv {x : ℝ} (hx : 0 < x) : |Real.sinc x| ≤ 1 / x := by
  rw [Real.sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hx.le

theorem abs_omega5_le_tail {x : ℝ} (hx : 0 < x) :
    |omega5 x| ≤ 3 * (x + 1) / x ^ 3 := by
  rw [omega5_of_ne_zero hx.ne', abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (pow_pos hx 3)]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hx 3).le
  have h1 : |Real.sin x - x * Real.cos x| ≤ |Real.sin x| + |x * Real.cos x| := abs_sub _ _
  have h2 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have h3 : |x * Real.cos x| ≤ x := by
    rw [abs_mul, abs_of_pos hx]
    exact mul_le_of_le_one_right hx.le (Real.abs_cos_le_one x)
  linarith

theorem abs_omega7_le_tail {x : ℝ} (hx : 0 < x) :
    |omega7 x| ≤ 15 * (x ^ 2 + 3 * x + 3) / x ^ 5 := by
  rw [omega7_of_ne_zero hx.ne', abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15),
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

/-! ## Derivatives and Radial Scale-Derivative Ladder -/

theorem hasDerivAt_sinc_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.sinc ((Real.cos x - Real.sinc x) / x) x := by
  have hev : Real.sinc =ᶠ[nhds x] (fun y : ℝ => Real.sin y / y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact Real.sinc_of_ne_zero hy
  have hq : HasDerivAt (fun y : ℝ => Real.sin y / y)
      ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx
  have hval : (Real.cos x * x - Real.sin x * 1) / x ^ 2 = (Real.cos x - Real.sinc x) / x := by
    rw [Real.sinc_of_ne_zero hx]; field_simp [hx]
  rw [hval] at hq
  exact hq.congr_of_eventuallyEq hev

theorem hasDerivAt_omega5_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega5 (3 * (Real.sinc x - omega5 x) / x) x := by
  have hev : omega5 =ᶠ[nhds x] (fun y : ℝ => 3 * (Real.sin y - y * Real.cos y) / y ^ 3) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact omega5_of_ne_zero hy
  have hnum : HasDerivAt (fun y : ℝ => 3 * (Real.sin y - y * Real.cos y))
      (3 * (x * Real.sin x)) x := by
    have h1 := Real.hasDerivAt_sin x
    have h2 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
    have h3 : HasDerivAt (fun y : ℝ => 3 * (Real.sin y - y * Real.cos y))
        (3 * (Real.cos x - (1 * Real.cos x + x * -Real.sin x))) x := (h1.sub h2).const_mul 3
    convert h3 using 1; ring
  have hden : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hq := hnum.div hden (pow_ne_zero 3 hx)
  have hval :
      (3 * (x * Real.sin x) * x ^ 3 - 3 * (Real.sin x - x * Real.cos x) * (3 * x ^ 2)) /
          (x ^ 3) ^ 2 =
        3 * (Real.sinc x - omega5 x) / x := by
    rw [Real.sinc_of_ne_zero hx, omega5_of_ne_zero hx]
    field_simp [hx]
  rw [hval] at hq
  exact hq.congr_of_eventuallyEq hev

theorem hasDerivAt_omega7_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega7 (5 * (omega5 x - omega7 x) / x) x := by
  have hev : omega7 =ᶠ[nhds x]
      (fun y : ℝ => 15 * ((3 - y ^ 2) * Real.sin y - 3 * y * Real.cos y) / y ^ 5) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact omega7_of_ne_zero hy
  have hnum : HasDerivAt (fun y : ℝ => 15 * ((3 - y ^ 2) * Real.sin y - 3 * y * Real.cos y))
      (15 * (x * Real.sin x - x ^ 2 * Real.cos x)) x := by
    have hp : HasDerivAt (fun y : ℝ => 3 - y ^ 2) (-2 * x) x := by
      have h := (hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_pow 2 x)
      convert h using 1; push_cast; ring
    have h1 := hp.mul (Real.hasDerivAt_sin x)
    have h2 := ((hasDerivAt_id' x).const_mul 3).mul (Real.hasDerivAt_cos x)
    have h3 : HasDerivAt (fun y : ℝ => 15 * ((3 - y ^ 2) * Real.sin y - 3 * y * Real.cos y))
        (15 * ((-2 * x * Real.sin x + (3 - x ^ 2) * Real.cos x) -
          (3 * 1 * Real.cos x + 3 * x * -Real.sin x))) x := (h1.sub h2).const_mul 15
    convert h3 using 1; ring
  have hden : HasDerivAt (fun y : ℝ => y ^ 5) (5 * x ^ 4) x := by
    simpa using hasDerivAt_pow 5 x
  have hq := hnum.div hden (pow_ne_zero 5 hx)
  have hval :
      (15 * (x * Real.sin x - x ^ 2 * Real.cos x) * x ^ 5 -
          15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) * (5 * x ^ 4)) /
          (x ^ 5) ^ 2 =
        5 * (omega5 x - omega7 x) / x := by
    rw [omega5_of_ne_zero hx, omega7_of_ne_zero hx]
    field_simp [hx]
    ring
  rw [hval] at hq
  exact hq.congr_of_eventuallyEq hev

theorem hasDerivAt_sinc_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.sinc (s * t))
      ((Real.cos (ρ * t) - Real.sinc (ρ * t)) / ρ) ρ := by
  by_cases ht : t = 0
  · subst ht
    have h0 : (Real.cos (ρ * 0) - Real.sinc (ρ * 0)) / ρ = 0 := by simp
    rw [h0]
    simpa using hasDerivAt_const ρ (1 : ℝ)
  · have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
      simpa using (hasDerivAt_id' ρ).mul_const t
    have hcomp : HasDerivAt (Real.sinc ∘ fun s : ℝ => s * t)
        (((Real.cos (ρ * t) - Real.sinc (ρ * t)) / (ρ * t)) * t) ρ :=
      (hasDerivAt_sinc_ne_zero (mul_ne_zero hρ ht)).comp ρ hlin
    change HasDerivAt (fun s : ℝ => Real.sinc (s * t)) _ ρ at hcomp
    convert hcomp using 1
    field_simp [hρ, ht]

theorem hasDerivAt_omega5_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega5 (s * t))
      (3 * (Real.sinc (ρ * t) - omega5 (ρ * t)) / ρ) ρ := by
  by_cases ht : t = 0
  · subst ht
    have h0 : 3 * (Real.sinc (ρ * 0) - omega5 (ρ * 0)) / ρ = 0 := by simp
    rw [h0]
    simpa using hasDerivAt_const ρ (1 : ℝ)
  · have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
      simpa using (hasDerivAt_id' ρ).mul_const t
    have hcomp : HasDerivAt (omega5 ∘ fun s : ℝ => s * t)
        ((3 * (Real.sinc (ρ * t) - omega5 (ρ * t)) / (ρ * t)) * t) ρ :=
      (hasDerivAt_omega5_ne_zero (mul_ne_zero hρ ht)).comp ρ hlin
    change HasDerivAt (fun s : ℝ => omega5 (s * t)) _ ρ at hcomp
    convert hcomp using 1
    field_simp [hρ, ht]

theorem hasDerivAt_omega7_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega7 (s * t))
      (5 * (omega5 (ρ * t) - omega7 (ρ * t)) / ρ) ρ := by
  by_cases ht : t = 0
  · subst ht
    have h0 : 5 * (omega5 (ρ * 0) - omega7 (ρ * 0)) / ρ = 0 := by simp
    rw [h0]
    simpa using hasDerivAt_const ρ (1 : ℝ)
  · have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
      simpa using (hasDerivAt_id' ρ).mul_const t
    have hcomp : HasDerivAt (omega7 ∘ fun s : ℝ => s * t)
        ((5 * (omega5 (ρ * t) - omega7 (ρ * t)) / (ρ * t)) * t) ρ :=
      (hasDerivAt_omega7_ne_zero (mul_ne_zero hρ ht)).comp ρ hlin
    change HasDerivAt (fun s : ℝ => omega7 (s * t)) _ ρ at hcomp
    convert hcomp using 1
    field_simp [hρ, ht]

theorem abs_deriv_omega5_scale_le (t : ℝ) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    |3 * (Real.sinc (ρ * t) - omega5 (ρ * t)) / ρ| ≤ 12 := by
  have hρ_pos : 0 < ρ := by linarith
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hρ_pos]
  have hnum : |Real.sinc (ρ * t) - omega5 (ρ * t)| ≤ 2 := by
    calc |Real.sinc (ρ * t) - omega5 (ρ * t)|
      _ ≤ |Real.sinc (ρ * t)| + |omega5 (ρ * t)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sinc_le_one _) (abs_omega5_le_one _)
      _ = 2 := by norm_num
  rw [div_le_iff₀ hρ_pos]
  linarith

theorem abs_deriv_omega7_scale_le (t : ℝ) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    |5 * (omega5 (ρ * t) - omega7 (ρ * t)) / ρ| ≤ 20 := by
  have hρ_pos : 0 < ρ := by linarith
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos hρ_pos]
  have hnum : |omega5 (ρ * t) - omega7 (ρ * t)| ≤ 2 := by
    calc |omega5 (ρ * t) - omega7 (ρ * t)|
      _ ≤ |omega5 (ρ * t)| + |omega7 (ρ * t)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_omega5_le_one _) (abs_omega7_le_one _)
      _ = 2 := by norm_num
  rw [div_le_iff₀ hρ_pos]
  linarith

/-! ## Universal Alternating Envelopes & Second-Order Taylor Remainder Bounds -/

theorem one_sub_sq_div_two_le_cos (z : ℝ) : 1 - z ^ 2 / 2 ≤ Real.cos z := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    rwa [Real.cos_neg, neg_sq] at h
  · let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hg0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ t ∈ Set.Icc 0 z, HasDerivAt g (t - Real.sin t) t := by
      intro t _
      have hc := Real.hasDerivAt_cos t
      have hp : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
        convert h using 1; push_cast; ring
      convert hc.sub hp using 1; ring
    have hmono : MonotoneOn g (Set.Icc 0 z) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt) ?_
      intro t ht
      have ht_nn : 0 ≤ t := (interior_subset ht).1
      have hsin_le : Real.sin t ≤ t := by
        by_cases ht1 : 1 < t
        · exact le_trans (Real.sin_le_one t) (le_of_lt ht1)
        · push Not at ht1
          exact Real.sin_le ht_nn
      linarith
    have h0z : (0 : ℝ) ≤ g z := by
      rw [← hg0]
      exact hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
    dsimp only [g] at h0z
    linarith

theorem cos_le_one_sub_sq_add_pow_four (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    rwa [Real.cos_neg, h2, h4] at h
  · have hsin_lb : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
      intro t ht
      let h : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
      have hh0 : h 0 = 0 := by simp [h]
      have hhd : ∀ u ∈ Set.Icc 0 t, HasDerivAt h (Real.cos u - (1 - u ^ 2 / 2)) u := by
        intro u _
        have hp : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6) (1 - u ^ 2 / 2) u := by
          have hd := (hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)
          convert hd using 1; push_cast; ring
        exact (Real.hasDerivAt_sin u).sub hp
      have hmono : MonotoneOn h (Set.Icc 0 t) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
          (fun u hu => (hhd u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hhd u (interior_subset hu)).hasDerivWithinAt) ?_
        intro u _
        linarith [one_sub_sq_div_two_le_cos u]
      have h0t : (0 : ℝ) ≤ h t := by
        rw [← hh0]; exact hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      dsimp only [h] at h0t; linarith
    let g : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
    have hg0 : g 0 = 0 := by simp [g]
    have hgd : ∀ t ∈ Set.Icc 0 z, HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t := by
      intro t _
      have hp : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2 + v ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        have h2 := (hasDerivAt_pow 2 t).div_const 2
        have h4 := (hasDerivAt_pow 4 t).div_const 24
        have hd := ((hasDerivAt_const t (1 : ℝ)).sub h2).add h4
        convert hd using 1; push_cast; ring
      convert hp.sub (Real.hasDerivAt_cos t) using 1; ring
    have hmono : MonotoneOn g (Set.Icc 0 z) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
        (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hgd t (interior_subset ht)).hasDerivWithinAt) ?_
      intro t ht
      linarith [hsin_lb t (interior_subset ht).1]
    have h0z : (0 : ℝ) ≤ g z := by
      rw [← hg0]; exact hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
    dsimp only [g] at h0z; linarith

/-- Global second-order Taylor remainder bound for cosine:
`|cos b - cos a + (b - a) * sin a| ≤ (b - a)² / 2` for all `a, b ∈ ℝ`. -/
theorem abs_cos_taylor1_sub_le (a b : ℝ) :
    |Real.cos b - Real.cos a + (b - a) * Real.sin a| ≤ (b - a) ^ 2 / 2 := by
  let F : ℝ → ℝ := fun t => Real.cos t - Real.cos a + (t - a) * Real.sin a
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (Real.sin a - Real.sin t) t := by
    intro t _
    have h1 := (Real.hasDerivAt_cos t).sub (hasDerivAt_const t (Real.cos a))
    have h2 := ((hasDerivAt_id' t).sub (hasDerivAt_const t a)).mul_const (Real.sin a)
    convert h1.add h2 using 1; ring
  have hftc : (∫ t in a..b, (Real.sin a - Real.sin t)) = F b - F a :=
    poly_integral_helper hderiv (by fun_prop)
  have hFa : F a = 0 := by simp [F]
  rw [hFa, sub_zero] at hftc
  change |F b| ≤ (b - a) ^ 2 / 2
  rw [← hftc]
  by_cases hab : a ≤ b
  · rw [← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) hab
      (f := fun t => Real.sin a - Real.sin t) (g := fun t => t - a) ?_ ((by fun_prop : Continuous fun t : ℝ => t - a).intervalIntegrable _ _)
    · have hint : (∫ t in a..b, (t - a)) = (b - a) ^ 2 / 2 := by
        have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun u : ℝ => u ^ 2 / 2 - a * u) (t - a) t := by
          intro t _
          have h := ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id' t).const_mul a)
          convert h using 1; push_cast; ring
        rw [poly_integral_helper hd (by fun_prop)]
        ring
      rwa [hint] at hle
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Real.norm_eq_abs]
      calc |Real.sin a - Real.sin t|
        _ ≤ |a - t| := Real.abs_sin_sub_sin_le a t
        _ = t - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
  · push Not at hab
    rw [intervalIntegral.integral_symm, abs_neg, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) hab.le
      (f := fun t => Real.sin a - Real.sin t) (g := fun t => a - t) ?_ ((by fun_prop : Continuous fun t : ℝ => a - t).intervalIntegrable _ _)
    · have hint : (∫ t in b..a, (a - t)) = (b - a) ^ 2 / 2 := by
        have hd : ∀ t ∈ Set.uIcc b a, HasDerivAt (fun u : ℝ => a * u - u ^ 2 / 2) (a - t) t := by
          intro t _
          have h := ((hasDerivAt_id' t).const_mul a).sub ((hasDerivAt_pow 2 t).div_const 2)
          convert h using 1; push_cast; ring
        rw [poly_integral_helper hd (by fun_prop)]
        ring
      rwa [hint] at hle
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Real.norm_eq_abs]
      calc |Real.sin a - Real.sin t|
        _ ≤ |a - t| := Real.abs_sin_sub_sin_le a t
        _ = a - t := abs_of_nonneg (sub_nonneg.mpr ht.2)

/-- Integral identity `(1 / 2) * ∫ u in (-1)..1, (-u * sin (y₀ * u)) = (cos y₀ - sinc y₀) / y₀` (`y₀ ≠ 0`). -/
theorem integral_sinc_deriv_kernel {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    (1 / 2 : ℝ) * (∫ u in (-1 : ℝ)..1, (-u * Real.sin (y₀ * u))) =
      (Real.cos y₀ - Real.sinc y₀) / y₀ := by
  let F : ℝ → ℝ := fun u => (u * y₀ * Real.cos (y₀ * u) - Real.sin (y₀ * u)) / y₀ ^ 2
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (-u * Real.sin (y₀ * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun v : ℝ => y₀ * v) y₀ u := by
      simpa using (hasDerivAt_id' u).const_mul y₀
    have h1 := ((hasDerivAt_id' u).mul_const y₀).mul hlin.cos
    have h2 := hlin.sin
    have htot : HasDerivAt F
        (((1 * y₀ * Real.cos (y₀ * u) + u * y₀ * (-Real.sin (y₀ * u) * y₀)) -
          Real.cos (y₀ * u) * y₀) / y₀ ^ 2) u := (h1.sub h2).div_const (y₀ ^ 2)
    convert htot using 1; field_simp [hy₀]; ring
  rw [poly_integral_helper hd (by fun_prop)]
  dsimp only [F]
  rw [Real.sinc_of_ne_zero hy₀]
  simp only [mul_one, mul_neg_one, Real.cos_neg, Real.sin_neg]
  field_simp [hy₀]; ring

/-- Integral identity `(3 / 4) * ∫ u in (-1)..1, (1 - u²) * (-u * sin (y₀ * u)) = 3 * (sinc y₀ - omega5 y₀) / y₀`. -/
theorem integral_omega5_deriv_kernel {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    (3 / 4 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (-u * Real.sin (y₀ * u))) =
      3 * (Real.sinc y₀ - omega5 y₀) / y₀ := by
  let F : ℝ → ℝ := fun u =>
    (((u - u ^ 3) * y₀ ^ 3 + 6 * u * y₀) * Real.cos (y₀ * u) +
      ((3 * u ^ 2 - 1) * y₀ ^ 2 - 6) * Real.sin (y₀ * u)) / y₀ ^ 4
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F ((1 - u ^ 2) * (-u * Real.sin (y₀ * u))) u := by
    intro u _
    have hlin : HasDerivAt (fun v : ℝ => y₀ * v) y₀ u := by
      simpa using (hasDerivAt_id' u).const_mul y₀
    have hP : HasDerivAt (fun v : ℝ => (v - v ^ 3) * y₀ ^ 3 + 6 * v * y₀)
        ((1 - 3 * u ^ 2) * y₀ ^ 3 + 6 * y₀) u := by
      have ha : HasDerivAt (fun v : ℝ => v - v ^ 3) (1 - 3 * u ^ 2) u := by
        have h := (hasDerivAt_id' u).sub (hasDerivAt_pow 3 u)
        convert h using 1
      have hb : HasDerivAt (fun v : ℝ => 6 * v * y₀) (6 * y₀) u := by
        have h := ((hasDerivAt_id' u).const_mul 6).mul_const y₀
        convert h using 1; ring
      exact (ha.mul_const (y₀ ^ 3)).add hb
    have hQ : HasDerivAt (fun v : ℝ => (3 * v ^ 2 - 1) * y₀ ^ 2 - 6) (6 * u * y₀ ^ 2) u := by
      have hc : HasDerivAt (fun v : ℝ => 3 * v ^ 2 - 1) (6 * u) u := by
        have h := ((hasDerivAt_pow 2 u).const_mul 3).sub (hasDerivAt_const u 1)
        convert h using 1; push_cast; ring
      have h := (hc.mul_const (y₀ ^ 2)).sub (hasDerivAt_const u 6)
      convert h using 1; ring
    have htot : HasDerivAt F
        ((((1 - 3 * u ^ 2) * y₀ ^ 3 + 6 * y₀) * Real.cos (y₀ * u) +
            ((u - u ^ 3) * y₀ ^ 3 + 6 * u * y₀) * (-Real.sin (y₀ * u) * y₀) +
          ((6 * u * y₀ ^ 2) * Real.sin (y₀ * u) +
            ((3 * u ^ 2 - 1) * y₀ ^ 2 - 6) * (Real.cos (y₀ * u) * y₀))) / y₀ ^ 4) u :=
      (((hP.mul hlin.cos).add (hQ.mul hlin.sin)).div_const (y₀ ^ 4))
    convert htot using 1; field_simp [hy₀]; ring
  rw [poly_integral_helper hd (by fun_prop)]
  dsimp only [F]
  rw [Real.sinc_of_ne_zero hy₀, omega5_of_ne_zero hy₀]
  simp only [mul_one, mul_neg_one, Real.cos_neg, Real.sin_neg]
  field_simp [hy₀]; ring

/-- Integral identity `(15 / 16) * ∫ u in (-1)..1, (1 - u²)² * (-u * sin (y₀ * u)) = 5 * (omega5 y₀ - omega7 y₀) / y₀`. -/
theorem integral_omega7_deriv_kernel {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    (15 / 16 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * (-u * Real.sin (y₀ * u))) =
      5 * (omega5 y₀ - omega7 y₀) / y₀ := by
  let F : ℝ → ℝ := fun u =>
    (((u - 2 * u ^ 3 + u ^ 5) * y₀ ^ 5 + (12 * u - 20 * u ^ 3) * y₀ ^ 3 + 120 * u * y₀) *
        Real.cos (y₀ * u) +
      ((-5 * u ^ 4 + 6 * u ^ 2 - 1) * y₀ ^ 4 + (-12 + 60 * u ^ 2) * y₀ ^ 2 - 120) *
        Real.sin (y₀ * u)) / y₀ ^ 6
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F ((1 - u ^ 2) ^ 2 * (-u * Real.sin (y₀ * u))) u := by
    intro u _
    have hlin : HasDerivAt (fun v : ℝ => y₀ * v) y₀ u := by
      simpa using (hasDerivAt_id' u).const_mul y₀
    have hP : HasDerivAt
        (fun v : ℝ => (v - 2 * v ^ 3 + v ^ 5) * y₀ ^ 5 + (12 * v - 20 * v ^ 3) * y₀ ^ 3 + 120 * v * y₀)
        ((1 - 6 * u ^ 2 + 5 * u ^ 4) * y₀ ^ 5 + (12 - 60 * u ^ 2) * y₀ ^ 3 + 120 * y₀) u := by
      have ha : HasDerivAt (fun v : ℝ => v - 2 * v ^ 3 + v ^ 5) (1 - 6 * u ^ 2 + 5 * u ^ 4) u := by
        have h := ((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).const_mul 2)).add (hasDerivAt_pow 5 u)
        convert h using 1; push_cast; ring
      have hb : HasDerivAt (fun v : ℝ => 12 * v - 20 * v ^ 3) (12 - 60 * u ^ 2) u := by
        have h := ((hasDerivAt_id' u).const_mul 12).sub ((hasDerivAt_pow 3 u).const_mul 20)
        convert h using 1; push_cast; ring
      have hc : HasDerivAt (fun v : ℝ => 120 * v * y₀) (120 * y₀) u := by
        have h := ((hasDerivAt_id' u).const_mul 120).mul_const y₀
        convert h using 1; ring
      exact ((ha.mul_const (y₀ ^ 5)).add (hb.mul_const (y₀ ^ 3))).add hc
    have hQ : HasDerivAt
        (fun v : ℝ => (-5 * v ^ 4 + 6 * v ^ 2 - 1) * y₀ ^ 4 + (-12 + 60 * v ^ 2) * y₀ ^ 2 - 120)
        ((-20 * u ^ 3 + 12 * u) * y₀ ^ 4 + 120 * u * y₀ ^ 2) u := by
      have ha : HasDerivAt (fun v : ℝ => -5 * v ^ 4 + 6 * v ^ 2 - 1) (-20 * u ^ 3 + 12 * u) u := by
        have h := (((hasDerivAt_pow 4 u).const_mul (-5)).add ((hasDerivAt_pow 2 u).const_mul 6)).sub
          (hasDerivAt_const u 1)
        convert h using 1; push_cast; ring
      have hb : HasDerivAt (fun v : ℝ => -12 + 60 * v ^ 2) (120 * u) u := by
        have h := (hasDerivAt_const u (-12 : ℝ)).add ((hasDerivAt_pow 2 u).const_mul 60)
        convert h using 1; push_cast; ring
      have h := ((ha.mul_const (y₀ ^ 4)).add (hb.mul_const (y₀ ^ 2))).sub (hasDerivAt_const u 120)
      convert h using 1; ring
    have htot : HasDerivAt F
        ((((1 - 6 * u ^ 2 + 5 * u ^ 4) * y₀ ^ 5 + (12 - 60 * u ^ 2) * y₀ ^ 3 + 120 * y₀) *
              Real.cos (y₀ * u) +
            ((u - 2 * u ^ 3 + u ^ 5) * y₀ ^ 5 + (12 * u - 20 * u ^ 3) * y₀ ^ 3 + 120 * u * y₀) *
              (-Real.sin (y₀ * u) * y₀) +
          (((-20 * u ^ 3 + 12 * u) * y₀ ^ 4 + 120 * u * y₀ ^ 2) * Real.sin (y₀ * u) +
            ((-5 * u ^ 4 + 6 * u ^ 2 - 1) * y₀ ^ 4 + (-12 + 60 * u ^ 2) * y₀ ^ 2 - 120) *
              (Real.cos (y₀ * u) * y₀))) / y₀ ^ 6) u :=
      (((hP.mul hlin.cos).add (hQ.mul hlin.sin)).div_const (y₀ ^ 6))
    convert htot using 1; field_simp [hy₀]; ring
  rw [poly_integral_helper hd (by fun_prop)]
  dsimp only [F]
  rw [omega5_of_ne_zero hy₀, omega7_of_ne_zero hy₀]
  simp only [mul_one, mul_neg_one, Real.cos_neg, Real.sin_neg]
  field_simp [hy₀]; ring

/-- Global second-order Taylor remainder bound for `Real.sinc`:
`|sinc y - sinc y₀ - ((cos y₀ - sinc y₀) / y₀) * (y - y₀)| ≤ (y - y₀)² / 6` for `y₀ ≠ 0`. -/
theorem abs_sinc_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |Real.sinc y - Real.sinc y₀ - ((Real.cos y₀ - Real.sinc y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 6 := by
  have hdiff : Real.sinc y - Real.sinc y₀ - ((Real.cos y₀ - Real.sinc y₀) / y₀) * (y - y₀) =
      (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u)) := by
    rw [← integral_sinc_deriv_kernel hy₀, sinc_eq_integral y, sinc_eq_integral y₀]
    have hi1 : IntervalIntegrable (fun u : ℝ => Real.cos (y * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ => Real.cos (y₀ * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun u : ℝ => -u * Real.sin (y₀ * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlin : (∫ u in (-1 : ℝ)..1,
        (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u))) =
        (∫ u in (-1 : ℝ)..1, Real.cos (y * u)) - (∫ u in (-1 : ℝ)..1, Real.cos (y₀ * u)) -
          (y - y₀) * ∫ u in (-1 : ℝ)..1, (-u * Real.sin (y₀ * u)) := by
      have heq : (fun u : ℝ => Real.cos (y * u) - Real.cos (y₀ * u) +
          (y * u - y₀ * u) * Real.sin (y₀ * u)) =
          (fun u : ℝ => (Real.cos (y * u) - Real.cos (y₀ * u)) -
            (y - y₀) * (-u * Real.sin (y₀ * u))) := by ext u; ring
      rw [heq, intervalIntegral.integral_sub (hi1.sub hi2) (hi3.const_mul (y - y₀)),
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    rw [hlin]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    (f := fun u : ℝ => Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u))
    (g := fun u : ℝ => (y - y₀) ^ 2 * u ^ 2 / 2) ?_
    ((by fun_prop : Continuous fun u : ℝ => (y - y₀) ^ 2 * u ^ 2 / 2).intervalIntegrable _ _)
  · have hint : (∫ u in (-1 : ℝ)..1, (y - y₀) ^ 2 * u ^ 2 / 2) = (y - y₀) ^ 2 / 3 := by
      have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun v : ℝ => (y - y₀) ^ 2 * v ^ 3 / 6) ((y - y₀) ^ 2 * u ^ 2 / 2) u := by
        intro u _
        have h := (((hasDerivAt_pow 3 u).const_mul ((y - y₀) ^ 2)).div_const 6)
        convert h using 1; push_cast; ring
      rw [poly_integral_helper hd (by fun_prop)]; ring
    rw [hint] at hle; linarith
  · refine Filter.Eventually.of_forall fun u _ => ?_
    rw [Real.norm_eq_abs]
    have hc := abs_cos_taylor1_sub_le (y₀ * u) (y * u)
    have hrew : (y * u - y₀ * u) ^ 2 / 2 = (y - y₀) ^ 2 * u ^ 2 / 2 := by ring
    rwa [hrew] at hc

/-- Global second-order Taylor remainder bound for `omega5`:
`|omega5 y - omega5 y₀ - (3 * (sinc y₀ - omega5 y₀) / y₀) * (y - y₀)| ≤ (y - y₀)² / 10` (`y₀ ≠ 0`). -/
theorem abs_omega5_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |omega5 y - omega5 y₀ - (3 * (Real.sinc y₀ - omega5 y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 10 := by
  have hdiff : omega5 y - omega5 y₀ - (3 * (Real.sinc y₀ - omega5 y₀) / y₀) * (y - y₀) =
      (3 / 4 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (1 - u ^ 2) *
          (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u)) := by
    rw [← integral_omega5_deriv_kernel hy₀, omega5_eq_integral y, omega5_eq_integral y₀]
    have hi1 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) * Real.cos (y * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) * Real.cos (y₀ * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) * (-u * Real.sin (y₀ * u))) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlin : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) *
        (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u))) =
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * Real.cos (y * u)) -
          (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * Real.cos (y₀ * u)) -
          (y - y₀) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (-u * Real.sin (y₀ * u)) := by
      have heq : (fun u : ℝ => (1 - u ^ 2) *
          (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u))) =
          (fun u : ℝ => ((1 - u ^ 2) * Real.cos (y * u) - (1 - u ^ 2) * Real.cos (y₀ * u)) -
            (y - y₀) * ((1 - u ^ 2) * (-u * Real.sin (y₀ * u)))) := by ext u; ring
      rw [heq, intervalIntegral.integral_sub (hi1.sub hi2) (hi3.const_mul (y - y₀)),
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    rw [hlin]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    (f := fun u : ℝ => (1 - u ^ 2) * (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u)))
    (g := fun u : ℝ => (1 - u ^ 2) * ((y - y₀) ^ 2 * u ^ 2 / 2)) ?_
    ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) * ((y - y₀) ^ 2 * u ^ 2 / 2)).intervalIntegrable _ _)
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * ((y - y₀) ^ 2 * u ^ 2 / 2)) =
        (2 / 15 : ℝ) * (y - y₀) ^ 2 := by
      have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun v : ℝ => (y - y₀) ^ 2 * (v ^ 3 / 6 - v ^ 5 / 10))
            ((1 - u ^ 2) * ((y - y₀) ^ 2 * u ^ 2 / 2)) u := by
        intro u _
        have h := (((hasDerivAt_pow 3 u).div_const 6).sub ((hasDerivAt_pow 5 u).div_const 10)).const_mul
          ((y - y₀) ^ 2)
        convert h using 1; push_cast; ring
      rw [poly_integral_helper hd (by fun_prop)]; ring
    rw [hint] at hle; linarith
  · refine Filter.Eventually.of_forall fun u hu => ?_
    have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu2]
    have hc := abs_cos_taylor1_sub_le (y₀ * u) (y * u)
    have hrew : (y * u - y₀ * u) ^ 2 / 2 = (y - y₀) ^ 2 * u ^ 2 / 2 := by ring
    rw [hrew] at hc
    exact mul_le_mul_of_nonneg_left hc hu2

/-- Global second-order Taylor remainder bound for `omega7`:
`|omega7 y - omega7 y₀ - (5 * (omega5 y₀ - omega7 y₀) / y₀) * (y - y₀)| ≤ (y - y₀)² / 14` (`y₀ ≠ 0`). -/
theorem abs_omega7_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |omega7 y - omega7 y₀ - (5 * (omega5 y₀ - omega7 y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 14 := by
  have hdiff : omega7 y - omega7 y₀ - (5 * (omega5 y₀ - omega7 y₀) / y₀) * (y - y₀) =
      (15 / 16 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (1 - u ^ 2) ^ 2 *
          (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u)) := by
    rw [← integral_omega7_deriv_kernel hy₀, omega7_eq_integral y, omega7_eq_integral y₀]
    have hi1 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ 2 * Real.cos (y * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ 2 * Real.cos (y₀ * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ 2 * (-u * Real.sin (y₀ * u))) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlin : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 *
        (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u))) =
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * Real.cos (y * u)) -
          (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * Real.cos (y₀ * u)) -
          (y - y₀) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * (-u * Real.sin (y₀ * u)) := by
      have heq : (fun u : ℝ => (1 - u ^ 2) ^ 2 *
          (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u))) =
          (fun u : ℝ => ((1 - u ^ 2) ^ 2 * Real.cos (y * u) - (1 - u ^ 2) ^ 2 * Real.cos (y₀ * u)) -
            (y - y₀) * ((1 - u ^ 2) ^ 2 * (-u * Real.sin (y₀ * u)))) := by ext u; ring
      rw [heq, intervalIntegral.integral_sub (hi1.sub hi2) (hi3.const_mul (y - y₀)),
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    rw [hlin]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16), ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    (f := fun u : ℝ => (1 - u ^ 2) ^ 2 * (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u)))
    (g := fun u : ℝ => (1 - u ^ 2) ^ 2 * ((y - y₀) ^ 2 * u ^ 2 / 2)) ?_
    ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ 2 * ((y - y₀) ^ 2 * u ^ 2 / 2)).intervalIntegrable _ _)
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * ((y - y₀) ^ 2 * u ^ 2 / 2)) =
        (8 / 105 : ℝ) * (y - y₀) ^ 2 := by
      have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun v : ℝ => (y - y₀) ^ 2 * (v ^ 3 / 6 - v ^ 5 / 5 + v ^ 7 / 14))
            ((1 - u ^ 2) ^ 2 * ((y - y₀) ^ 2 * u ^ 2 / 2)) u := by
        intro u _
        have h := ((((hasDerivAt_pow 3 u).div_const 6).sub ((hasDerivAt_pow 5 u).div_const 5)).add
          ((hasDerivAt_pow 7 u).div_const 14)).const_mul ((y - y₀) ^ 2)
        convert h using 1; push_cast; ring
      rw [poly_integral_helper hd (by fun_prop)]; ring
    rw [hint] at hle; linarith
  · refine Filter.Eventually.of_forall fun u _ => ?_
    have hu2 : 0 ≤ (1 - u ^ 2) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu2]
    have hc := abs_cos_taylor1_sub_le (y₀ * u) (y * u)
    have hrew : (y * u - y₀ * u) ^ 2 / 2 = (y - y₀) ^ 2 * u ^ 2 / 2 := by ring
    rw [hrew] at hc
    exact mul_le_mul_of_nonneg_left hc hu2

/-- Universal quadratic-quartic bounds on `Real.sinc x` for all `x ∈ ℝ`:
`1 - x² / 6 ≤ Real.sinc x ≤ 1 - x² / 6 + x⁴ / 120`. -/
theorem sinc_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 6 ≤ Real.sinc x ∧ Real.sinc x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
  rw [sinc_eq_integral]
  have hlo : (∫ u in (-1 : ℝ)..1, (1 - (x * u) ^ 2 / 2)) = 2 * (1 - x ^ 2 / 6) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ => v - x ^ 2 * v ^ 3 / 6) (1 - (x * u) ^ 2 / 2) u := by
      intro u _
      have h := (hasDerivAt_id' u).sub (((hasDerivAt_pow 3 u).const_mul (x ^ 2)).div_const 6)
      convert h using 1; push_cast; ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  have hhi : (∫ u in (-1 : ℝ)..1, (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) =
      2 * (1 - x ^ 2 / 6 + x ^ 4 / 120) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ => v - x ^ 2 * v ^ 3 / 6 + x ^ 4 * v ^ 5 / 120)
          (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24) u := by
      intro u _
      have h := ((hasDerivAt_id' u).sub (((hasDerivAt_pow 3 u).const_mul (x ^ 2)).div_const 6)).add
        (((hasDerivAt_pow 5 u).const_mul (x ^ 4)).div_const 120)
      convert h using 1; push_cast; ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  constructor
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - (x * u) ^ 2 / 2)) ≤
        ∫ u in (-1 : ℝ)..1, Real.cos (x * u) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u _; exact one_sub_sq_div_two_le_cos (x * u)
    linarith
  · have hint : (∫ u in (-1 : ℝ)..1, Real.cos (x * u)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u _; exact cos_le_one_sub_sq_add_pow_four (x * u)
    linarith

/-- Universal quadratic-quartic bounds on `omega5 x` for all `x ∈ ℝ`:
`1 - x² / 10 ≤ omega5 x ≤ 1 - x² / 10 + x⁴ / 280`. -/
theorem omega5_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 10 ≤ omega5 x ∧ omega5 x ≤ 1 - x ^ 2 / 10 + x ^ 4 / 280 := by
  rw [omega5_eq_integral]
  have hlo : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (1 - (x * u) ^ 2 / 2)) =
      (4 / 3 : ℝ) * (1 - x ^ 2 / 10) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ => v - (2 + x ^ 2) * v ^ 3 / 6 + x ^ 2 * v ^ 5 / 10)
          ((1 - u ^ 2) * (1 - (x * u) ^ 2 / 2)) u := by
      intro u _
      have h := ((hasDerivAt_id' u).sub (((hasDerivAt_pow 3 u).const_mul (2 + x ^ 2)).div_const 6)).add
        (((hasDerivAt_pow 5 u).const_mul (x ^ 2)).div_const 10)
      convert h using 1; push_cast; ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  have hhi : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) =
      (4 / 3 : ℝ) * (1 - x ^ 2 / 10 + x ^ 4 / 280) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ =>
          v - (2 + x ^ 2) * v ^ 3 / 6 + (12 * x ^ 2 + x ^ 4) * v ^ 5 / 120 - x ^ 4 * v ^ 7 / 168)
          ((1 - u ^ 2) * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) u := by
      intro u _
      have h := (((hasDerivAt_id' u).sub (((hasDerivAt_pow 3 u).const_mul (2 + x ^ 2)).div_const 6)).add
        (((hasDerivAt_pow 5 u).const_mul (12 * x ^ 2 + x ^ 4)).div_const 120)).sub
        (((hasDerivAt_pow 7 u).const_mul (x ^ 4)).div_const 168)
      convert h using 1; push_cast; ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  constructor
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (1 - (x * u) ^ 2 / 2)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * Real.cos (x * u) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u hu
      have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      exact mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x * u)) hu2
    linarith
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * Real.cos (x * u)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u hu
      have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      exact mul_le_mul_of_nonneg_left (cos_le_one_sub_sq_add_pow_four (x * u)) hu2
    linarith

/-- Universal quadratic-quartic bounds on `omega7 x` for all `x ∈ ℝ`:
`1 - x² / 14 ≤ omega7 x ≤ 1 - x² / 14 + x⁴ / 504`. -/
theorem omega7_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 14 ≤ omega7 x ∧ omega7 x ≤ 1 - x ^ 2 / 14 + x ^ 4 / 504 := by
  rw [omega7_eq_integral]
  have hlo : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * (1 - (x * u) ^ 2 / 2)) =
      (16 / 15 : ℝ) * (1 - x ^ 2 / 14) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ =>
          v - (4 + x ^ 2) * v ^ 3 / 6 + (1 + x ^ 2) * v ^ 5 / 5 - x ^ 2 * v ^ 7 / 14)
          ((1 - u ^ 2) ^ 2 * (1 - (x * u) ^ 2 / 2)) u := by
      intro u _
      have h := (((hasDerivAt_id' u).sub (((hasDerivAt_pow 3 u).const_mul (4 + x ^ 2)).div_const 6)).add
        (((hasDerivAt_pow 5 u).const_mul (1 + x ^ 2)).div_const 5)).sub
        (((hasDerivAt_pow 7 u).const_mul (x ^ 2)).div_const 14)
      convert h using 1; push_cast; ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  have hhi : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) =
      (16 / 15 : ℝ) * (1 - x ^ 2 / 14 + x ^ 4 / 504) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ =>
          v - (4 + x ^ 2) * v ^ 3 / 6 + (24 + 24 * x ^ 2 + x ^ 4) * v ^ 5 / 120 -
            (6 * x ^ 2 + x ^ 4) * v ^ 7 / 84 + x ^ 4 * v ^ 9 / 216)
          ((1 - u ^ 2) ^ 2 * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) u := by
      intro u _
      have h := ((((hasDerivAt_id' u).sub (((hasDerivAt_pow 3 u).const_mul (4 + x ^ 2)).div_const 6)).add
        (((hasDerivAt_pow 5 u).const_mul (24 + 24 * x ^ 2 + x ^ 4)).div_const 120)).sub
        (((hasDerivAt_pow 7 u).const_mul (6 * x ^ 2 + x ^ 4)).div_const 84)).add
        (((hasDerivAt_pow 9 u).const_mul (x ^ 4)).div_const 216)
      convert h using 1; push_cast; ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  constructor
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * (1 - (x * u) ^ 2 / 2)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * Real.cos (x * u) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u _
      exact mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x * u)) (sq_nonneg _)
    linarith
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * Real.cos (x * u)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u _
      exact mul_le_mul_of_nonneg_left (cos_le_one_sub_sq_add_pow_four (x * u)) (sq_nonneg _)
    linarith


/-! ## Nine- and Eleven-Dimensional Spherical Fourier Profiles `Ω₉` and `Ω₁₁` -/

/-- Nine-dimensional spherical Fourier profile
`Ω₉(x) = 105 ((15 - 6 x²) sin x - (15 x - x³) cos x) / x⁷` (`Ω₉(0) = 1`). -/
def omega9 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else 105 * ((15 - 6 * x ^ 2) * Real.sin x - (15 * x - x ^ 3) * Real.cos x) / x ^ 7

/-- Eleven-dimensional spherical Fourier profile
`Ω₁₁(x) = 945 ((105 - 45 x² + x⁴) sin x - (105 x - 10 x³) cos x) / x⁹` (`Ω₁₁(0) = 1`). -/
def omega11 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else 945 * ((105 - 45 * x ^ 2 + x ^ 4) * Real.sin x - (105 * x - 10 * x ^ 3) * Real.cos x) / x ^ 9

@[simp] theorem omega9_zero : omega9 0 = 1 := by simp [omega9]
@[simp] theorem omega11_zero : omega11 0 = 1 := by simp [omega11]

theorem omega9_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega9 x = 105 * ((15 - 6 * x ^ 2) * Real.sin x - (15 * x - x ^ 3) * Real.cos x) / x ^ 7 := by
  simp [omega9, hx]

theorem omega11_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega11 x =
      945 * ((105 - 45 * x ^ 2 + x ^ 4) * Real.sin x - (105 * x - 10 * x ^ 3) * Real.cos x) / x ^ 9 := by
  simp [omega11, hx]

/-- Helper: derivative of an arbitrary degree-9 polynomial in `v`. -/
private theorem hasDerivAt_poly9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℝ) (u : ℝ) :
    HasDerivAt (fun v : ℝ =>
      c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3 + c4 * v ^ 4 +
        c5 * v ^ 5 + c6 * v ^ 6 + c7 * v ^ 7 + c8 * v ^ 8 + c9 * v ^ 9)
      (c1 + 2 * c2 * u + 3 * c3 * u ^ 2 + 4 * c4 * u ^ 3 +
        5 * c5 * u ^ 4 + 6 * c6 * u ^ 5 + 7 * c7 * u ^ 6 + 8 * c8 * u ^ 7 + 9 * c9 * u ^ 8) u := by
  have h0 := hasDerivAt_const u c0
  have h1 := (hasDerivAt_id' u).const_mul c1
  have h2 := (hasDerivAt_pow 2 u).const_mul c2
  have h3 := (hasDerivAt_pow 3 u).const_mul c3
  have h4 := (hasDerivAt_pow 4 u).const_mul c4
  have h5 := (hasDerivAt_pow 5 u).const_mul c5
  have h6 := (hasDerivAt_pow 6 u).const_mul c6
  have h7 := (hasDerivAt_pow 7 u).const_mul c7
  have h8 := (hasDerivAt_pow 8 u).const_mul c8
  have h9 := (hasDerivAt_pow 9 u).const_mul c9
  have h := ((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9
  convert h using 1
  push_cast; ring

/-- Helper: derivative of an odd polynomial up to `v ^ 13`. -/
private theorem hasDerivAt_poly_odd13 (c1 c3 c5 c7 c9 c11 c13 : ℝ) (u : ℝ) :
    HasDerivAt (fun v : ℝ =>
      c1 * v + c3 * v ^ 3 + c5 * v ^ 5 + c7 * v ^ 7 + c9 * v ^ 9 + c11 * v ^ 11 + c13 * v ^ 13)
      (c1 + 3 * c3 * u ^ 2 + 5 * c5 * u ^ 4 + 7 * c7 * u ^ 6 + 9 * c9 * u ^ 8 +
        11 * c11 * u ^ 10 + 13 * c13 * u ^ 12) u := by
  have h1 := (hasDerivAt_id' u).const_mul c1
  have h3 := (hasDerivAt_pow 3 u).const_mul c3
  have h5 := (hasDerivAt_pow 5 u).const_mul c5
  have h7 := (hasDerivAt_pow 7 u).const_mul c7
  have h9 := (hasDerivAt_pow 9 u).const_mul c9
  have h11 := (hasDerivAt_pow 11 u).const_mul c11
  have h13 := (hasDerivAt_pow 13 u).const_mul c13
  have h := (((((h1.add h3).add h5).add h7).add h9).add h11).add h13
  convert h using 1
  push_cast; ring

/-- Exact 1D ultraspherical integral representation
`omega9 x = (35 / 32) * ∫ u in (-1)..1, (1 - u²)³ * cos (x * u)`. -/
theorem omega9_eq_integral (x : ℝ) :
    omega9 x = (35 / 32 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp only [omega9_zero, zero_mul, Real.cos_zero, mul_one]
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ =>
          1 * v + (-1) * v ^ 3 + (3 / 5) * v ^ 5 + (-1 / 7) * v ^ 7 + 0 * v ^ 9 + 0 * v ^ 11 + 0 * v ^ 13)
          ((1 - u ^ 2) ^ 3) u := by
      intro u _
      convert hasDerivAt_poly_odd13 1 (-1) (3 / 5) (-1 / 7) 0 0 0 u using 1
      ring
    rw [poly_integral_helper hderiv (by fun_prop)]
    norm_num
  · let P : ℝ → ℝ := fun v =>
      (x ^ 6 + 6 * x ^ 4 + 72 * x ^ 2 + 720) + 0 * v +
        (-3 * x ^ 6 - 36 * x ^ 4 - 360 * x ^ 2) * v ^ 2 + 0 * v ^ 3 +
        (3 * x ^ 6 + 30 * x ^ 4) * v ^ 4 + 0 * v ^ 5 +
        (-x ^ 6) * v ^ 6 + 0 * v ^ 7 + 0 * v ^ 8 + 0 * v ^ 9
    let Q : ℝ → ℝ := fun v =>
      0 + (-6 * x ^ 5 - 72 * x ^ 3 - 720 * x) * v + 0 * v ^ 2 +
        (12 * x ^ 5 + 120 * x ^ 3) * v ^ 3 + 0 * v ^ 4 +
        (-6 * x ^ 5) * v ^ 5 + 0 * v ^ 6 + 0 * v ^ 7 + 0 * v ^ 8 + 0 * v ^ 9
    let F : ℝ → ℝ := fun v => (P v * Real.sin (x * v) + Q v * Real.cos (x * v)) / x ^ 7
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - u ^ 2) ^ 3 * Real.cos (x * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun v : ℝ => x * v) x u := by
        simpa using (hasDerivAt_id' u).const_mul x
      have hP := hasDerivAt_poly9 (x ^ 6 + 6 * x ^ 4 + 72 * x ^ 2 + 720) 0
        (-3 * x ^ 6 - 36 * x ^ 4 - 360 * x ^ 2) 0 (3 * x ^ 6 + 30 * x ^ 4) 0 (-x ^ 6) 0 0 0 u
      have hQ := hasDerivAt_poly9 0 (-6 * x ^ 5 - 72 * x ^ 3 - 720 * x) 0
        (12 * x ^ 5 + 120 * x ^ 3) 0 (-6 * x ^ 5) 0 0 0 0 u
      have htot := ((hP.mul hlin.sin).add (hQ.mul hlin.cos)).div_const (x ^ 7)
      change HasDerivAt F _ u at htot
      convert htot using 1
      field_simp [hx]
      ring
    rw [poly_integral_helper hderiv (by fun_prop)]
    dsimp only [F, P, Q]
    rw [omega9_of_ne_zero hx]
    simp only [mul_one, mul_neg, Real.sin_neg, Real.cos_neg]
    field_simp [hx]
    ring

/-- Exact 1D ultraspherical integral representation
`omega11 x = (315 / 256) * ∫ u in (-1)..1, (1 - u²)⁴ * cos (x * u)`. -/
theorem omega11_eq_integral (x : ℝ) :
    omega11 x = (315 / 256 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp only [omega11_zero, zero_mul, Real.cos_zero, mul_one]
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ =>
          1 * v + (-4 / 3) * v ^ 3 + (6 / 5) * v ^ 5 + (-4 / 7) * v ^ 7 + (1 / 9) * v ^ 9 + 0 * v ^ 11 + 0 * v ^ 13)
          ((1 - u ^ 2) ^ 4) u := by
      intro u _
      convert hasDerivAt_poly_odd13 1 (-4 / 3) (6 / 5) (-4 / 7) (1 / 9) 0 0 u using 1
      ring
    rw [poly_integral_helper hderiv (by fun_prop)]
    norm_num
  · let P : ℝ → ℝ := fun v =>
      (x ^ 8 + 8 * x ^ 6 + 144 * x ^ 4 + 2880 * x ^ 2 + 40320) + 0 * v +
        (-4 * x ^ 8 - 72 * x ^ 6 - 1440 * x ^ 4 - 20160 * x ^ 2) * v ^ 2 + 0 * v ^ 3 +
        (6 * x ^ 8 + 120 * x ^ 6 + 1680 * x ^ 4) * v ^ 4 + 0 * v ^ 5 +
        (-4 * x ^ 8 - 56 * x ^ 6) * v ^ 6 + 0 * v ^ 7 +
        (x ^ 8) * v ^ 8 + 0 * v ^ 9
    let Q : ℝ → ℝ := fun v =>
      0 + (-8 * x ^ 7 - 144 * x ^ 5 - 2880 * x ^ 3 - 40320 * x) * v + 0 * v ^ 2 +
        (24 * x ^ 7 + 480 * x ^ 5 + 6720 * x ^ 3) * v ^ 3 + 0 * v ^ 4 +
        (-24 * x ^ 7 - 336 * x ^ 5) * v ^ 5 + 0 * v ^ 6 +
        (8 * x ^ 7) * v ^ 7 + 0 * v ^ 8 + 0 * v ^ 9
    let F : ℝ → ℝ := fun v => (P v * Real.sin (x * v) + Q v * Real.cos (x * v)) / x ^ 9
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - u ^ 2) ^ 4 * Real.cos (x * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun v : ℝ => x * v) x u := by
        simpa using (hasDerivAt_id' u).const_mul x
      have hP := hasDerivAt_poly9 (x ^ 8 + 8 * x ^ 6 + 144 * x ^ 4 + 2880 * x ^ 2 + 40320) 0
        (-4 * x ^ 8 - 72 * x ^ 6 - 1440 * x ^ 4 - 20160 * x ^ 2) 0
        (6 * x ^ 8 + 120 * x ^ 6 + 1680 * x ^ 4) 0 (-4 * x ^ 8 - 56 * x ^ 6) 0 (x ^ 8) 0 u
      have hQ := hasDerivAt_poly9 0 (-8 * x ^ 7 - 144 * x ^ 5 - 2880 * x ^ 3 - 40320 * x) 0
        (24 * x ^ 7 + 480 * x ^ 5 + 6720 * x ^ 3) 0 (-24 * x ^ 7 - 336 * x ^ 5) 0 (8 * x ^ 7) 0 0 u
      have htot := ((hP.mul hlin.sin).add (hQ.mul hlin.cos)).div_const (x ^ 9)
      change HasDerivAt F _ u at htot
      convert htot using 1
      field_simp [hx]
      ring
    rw [poly_integral_helper hderiv (by fun_prop)]
    dsimp only [F, P, Q]
    rw [omega11_of_ne_zero hx]
    simp only [mul_one, mul_neg, Real.sin_neg, Real.cos_neg]
    field_simp [hx]
    ring

theorem integral_one_sub_sq_cube :
    (∫ u in (-1 : ℝ)..1, ((1 : ℝ) - u ^ 2) ^ 3) = 32 / 35 := by
  have h := omega9_eq_integral 0
  simp only [omega9_zero, zero_mul, Real.cos_zero, mul_one] at h
  linarith

theorem integral_one_sub_sq_pow_four :
    (∫ u in (-1 : ℝ)..1, ((1 : ℝ) - u ^ 2) ^ 4) = 256 / 315 := by
  have h := omega11_eq_integral 0
  simp only [omega11_zero, zero_mul, Real.cos_zero, mul_one] at h
  linarith

theorem abs_omega9_le_one (x : ℝ) : |omega9 x| ≤ 1 := by
  rw [omega9_eq_integral, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 32)]
  have hle : |∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * Real.cos (x * u)| ≤
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) (by norm_num) ?_
      ((by fun_prop : Continuous fun u : ℝ => ((1 : ℝ) - u ^ 2) ^ 3).intervalIntegrable _ _)
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hu3 : 0 ≤ (1 - u ^ 2) ^ 3 := pow_nonneg hu1 3
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu3]
    exact mul_le_of_le_one_right hu3 (Real.abs_cos_le_one _)
  rw [integral_one_sub_sq_cube] at hle
  linarith

theorem abs_omega11_le_one (x : ℝ) : |omega11 x| ≤ 1 := by
  rw [omega11_eq_integral, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 315 / 256)]
  have hle : |∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * Real.cos (x * u)| ≤
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) (by norm_num) ?_
      ((by fun_prop : Continuous fun u : ℝ => ((1 : ℝ) - u ^ 2) ^ 4).intervalIntegrable _ _)
    refine Filter.Eventually.of_forall fun u _ => ?_
    have hu4 : 0 ≤ (1 - u ^ 2) ^ 4 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu4]
    exact mul_le_of_le_one_right hu4 (Real.abs_cos_le_one _)
  rw [integral_one_sub_sq_pow_four] at hle
  linarith

theorem abs_omega9_le_tail {x : ℝ} (hx : 0 < x) :
    |omega9 x| ≤ 105 * (x ^ 3 + 6 * x ^ 2 + 15 * x + 15) / x ^ 7 := by
  rw [omega9_of_ne_zero hx.ne', abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105),
    abs_of_pos (pow_pos hx 7)]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hx 7).le
  have h1 : |(15 - 6 * x ^ 2) * Real.sin x - (15 * x - x ^ 3) * Real.cos x| ≤
      |(15 - 6 * x ^ 2) * Real.sin x| + |(15 * x - x ^ 3) * Real.cos x| := abs_sub _ _
  have h2 : |(15 - 6 * x ^ 2) * Real.sin x| ≤ 6 * x ^ 2 + 15 := by
    rw [abs_mul]
    have ha : |15 - 6 * x ^ 2| ≤ 6 * x ^ 2 + 15 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    have hb : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    nlinarith [abs_nonneg (15 - 6 * x ^ 2)]
  have h3 : |(15 * x - x ^ 3) * Real.cos x| ≤ x ^ 3 + 15 * x := by
    rw [abs_mul]
    have ha : |15 * x - x ^ 3| ≤ x ^ 3 + 15 * x := by
      rw [abs_le]; constructor <;> nlinarith [pow_pos hx 3]
    have hb : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    nlinarith [abs_nonneg (15 * x - x ^ 3)]
  linarith

theorem abs_omega11_le_tail {x : ℝ} (hx : 0 < x) :
    |omega11 x| ≤ 945 * (x ^ 4 + 10 * x ^ 3 + 45 * x ^ 2 + 105 * x + 105) / x ^ 9 := by
  rw [omega11_of_ne_zero hx.ne', abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 945),
    abs_of_pos (pow_pos hx 9)]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hx 9).le
  have h1 : |(105 - 45 * x ^ 2 + x ^ 4) * Real.sin x - (105 * x - 10 * x ^ 3) * Real.cos x| ≤
      |(105 - 45 * x ^ 2 + x ^ 4) * Real.sin x| + |(105 * x - 10 * x ^ 3) * Real.cos x| :=
    abs_sub _ _
  have h2 : |(105 - 45 * x ^ 2 + x ^ 4) * Real.sin x| ≤ x ^ 4 + 45 * x ^ 2 + 105 := by
    rw [abs_mul]
    have ha : |105 - 45 * x ^ 2 + x ^ 4| ≤ x ^ 4 + 45 * x ^ 2 + 105 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, pow_nonneg hx.le 4]
    have hb : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    nlinarith [abs_nonneg (105 - 45 * x ^ 2 + x ^ 4)]
  have h3 : |(105 * x - 10 * x ^ 3) * Real.cos x| ≤ 10 * x ^ 3 + 105 * x := by
    rw [abs_mul]
    have ha : |105 * x - 10 * x ^ 3| ≤ 10 * x ^ 3 + 105 * x := by
      rw [abs_le]; constructor <;> nlinarith [pow_pos hx 3]
    have hb : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    nlinarith [abs_nonneg (105 * x - 10 * x ^ 3)]
  linarith

theorem hasDerivAt_omega9_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega9 (7 * (omega7 x - omega9 x) / x) x := by
  have hev : omega9 =ᶠ[nhds x]
      (fun y : ℝ => 105 * ((15 - 6 * y ^ 2) * Real.sin y - (15 * y - y ^ 3) * Real.cos y) / y ^ 7) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact omega9_of_ne_zero hy
  have hp : HasDerivAt (fun y : ℝ => 15 - 6 * y ^ 2 + 0 * y + 0 * y ^ 3 + 0 * y ^ 4 +
      0 * y ^ 5 + 0 * y ^ 6 + 0 * y ^ 7 + 0 * y ^ 8 + 0 * y ^ 9) (-12 * x) x := by
    convert hasDerivAt_poly9 15 0 (-6) 0 0 0 0 0 0 0 x using 1 <;> ring
  have hq_p : HasDerivAt (fun y : ℝ => 15 * y - y ^ 3) (15 - 3 * x ^ 2) x := by
    have h := ((hasDerivAt_id' x).const_mul 15).sub (hasDerivAt_pow 3 x)
    convert h using 1; push_cast; ring
  have hp_clean : HasDerivAt (fun y : ℝ => 15 - 6 * y ^ 2) (-12 * x) x := by
    have h := (hasDerivAt_const x (15 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 6)
    convert h using 1; push_cast; ring
  have hnum := (((hp_clean.mul (Real.hasDerivAt_sin x)).sub
    (hq_p.mul (Real.hasDerivAt_cos x))).const_mul 105)
  have hden : HasDerivAt (fun y : ℝ => y ^ 7) (7 * x ^ 6) x := by
    simpa using hasDerivAt_pow 7 x
  have hquot := hnum.div hden (pow_ne_zero 7 hx)
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [omega7_of_ne_zero hx, omega9_of_ne_zero hx]
  field_simp [hx]
  ring

theorem hasDerivAt_omega11_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega11 (9 * (omega9 x - omega11 x) / x) x := by
  have hev : omega11 =ᶠ[nhds x]
      (fun y : ℝ => 945 * ((105 - 45 * y ^ 2 + y ^ 4) * Real.sin y -
        (105 * y - 10 * y ^ 3) * Real.cos y) / y ^ 9) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact omega11_of_ne_zero hy
  have hp : HasDerivAt (fun y : ℝ => 105 - 45 * y ^ 2 + y ^ 4) (-90 * x + 4 * x ^ 3) x := by
    have h := ((hasDerivAt_const x (105 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 45)).add
      (hasDerivAt_pow 4 x)
    convert h using 1; push_cast; ring
  have hq : HasDerivAt (fun y : ℝ => 105 * y - 10 * y ^ 3) (105 - 30 * x ^ 2) x := by
    have h := ((hasDerivAt_id' x).const_mul 105).sub ((hasDerivAt_pow 3 x).const_mul 10)
    convert h using 1; push_cast; ring
  have hnum := (((hp.mul (Real.hasDerivAt_sin x)).sub
    (hq.mul (Real.hasDerivAt_cos x))).const_mul 945)
  have hden : HasDerivAt (fun y : ℝ => y ^ 9) (9 * x ^ 8) x := by
    simpa using hasDerivAt_pow 9 x
  have hquot := hnum.div hden (pow_ne_zero 9 hx)
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [omega9_of_ne_zero hx, omega11_of_ne_zero hx]
  field_simp [hx]
  ring

theorem hasDerivAt_omega9_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega9 (s * t))
      (7 * (omega7 (ρ * t) - omega9 (ρ * t)) / ρ) ρ := by
  by_cases ht : t = 0
  · subst ht
    have h0 : 7 * (omega7 (ρ * 0) - omega9 (ρ * 0)) / ρ = 0 := by simp
    rw [h0]
    simpa using hasDerivAt_const ρ (1 : ℝ)
  · have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
      simpa using (hasDerivAt_id' ρ).mul_const t
    have hcomp : HasDerivAt (omega9 ∘ fun s : ℝ => s * t)
        ((7 * (omega7 (ρ * t) - omega9 (ρ * t)) / (ρ * t)) * t) ρ :=
      (hasDerivAt_omega9_ne_zero (mul_ne_zero hρ ht)).comp ρ hlin
    change HasDerivAt (fun s : ℝ => omega9 (s * t)) _ ρ at hcomp
    convert hcomp using 1
    field_simp [hρ, ht]

theorem hasDerivAt_omega11_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega11 (s * t))
      (9 * (omega9 (ρ * t) - omega11 (ρ * t)) / ρ) ρ := by
  by_cases ht : t = 0
  · subst ht
    have h0 : 9 * (omega9 (ρ * 0) - omega11 (ρ * 0)) / ρ = 0 := by simp
    rw [h0]
    simpa using hasDerivAt_const ρ (1 : ℝ)
  · have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
      simpa using (hasDerivAt_id' ρ).mul_const t
    have hcomp : HasDerivAt (omega11 ∘ fun s : ℝ => s * t)
        ((9 * (omega9 (ρ * t) - omega11 (ρ * t)) / (ρ * t)) * t) ρ :=
      (hasDerivAt_omega11_ne_zero (mul_ne_zero hρ ht)).comp ρ hlin
    change HasDerivAt (fun s : ℝ => omega11 (s * t)) _ ρ at hcomp
    convert hcomp using 1
    field_simp [hρ, ht]

theorem abs_deriv_omega9_scale_le (t : ℝ) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    |7 * (omega7 (ρ * t) - omega9 (ρ * t)) / ρ| ≤ 28 := by
  have hρ_pos : 0 < ρ := by linarith
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7), abs_of_pos hρ_pos]
  have hnum : |omega7 (ρ * t) - omega9 (ρ * t)| ≤ 2 := by
    calc |omega7 (ρ * t) - omega9 (ρ * t)|
      _ ≤ |omega7 (ρ * t)| + |omega9 (ρ * t)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_omega7_le_one _) (abs_omega9_le_one _)
      _ = 2 := by norm_num
  rw [div_le_iff₀ hρ_pos]
  linarith

theorem abs_deriv_omega11_scale_le (t : ℝ) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    |9 * (omega9 (ρ * t) - omega11 (ρ * t)) / ρ| ≤ 36 := by
  have hρ_pos : 0 < ρ := by linarith
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9), abs_of_pos hρ_pos]
  have hnum : |omega9 (ρ * t) - omega11 (ρ * t)| ≤ 2 := by
    calc |omega9 (ρ * t) - omega11 (ρ * t)|
      _ ≤ |omega9 (ρ * t)| + |omega11 (ρ * t)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_omega9_le_one _) (abs_omega11_le_one _)
      _ = 2 := by norm_num
  rw [div_le_iff₀ hρ_pos]
  linarith

theorem integral_omega9_deriv_kernel {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    (35 / 32 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * (-u * Real.sin (y₀ * u))) =
      7 * (omega7 y₀ - omega9 y₀) / y₀ := by
  let C : ℝ → ℝ := fun v =>
    0 + (y₀ ^ 7 + 18 * y₀ ^ 5 + 360 * y₀ ^ 3 + 5040 * y₀) * v + 0 * v ^ 2 +
      (-3 * y₀ ^ 7 - 60 * y₀ ^ 5 - 840 * y₀ ^ 3) * v ^ 3 + 0 * v ^ 4 +
      (3 * y₀ ^ 7 + 42 * y₀ ^ 5) * v ^ 5 + 0 * v ^ 6 +
      (-y₀ ^ 7) * v ^ 7 + 0 * v ^ 8 + 0 * v ^ 9
  let S : ℝ → ℝ := fun v =>
    (-y₀ ^ 6 - 18 * y₀ ^ 4 - 360 * y₀ ^ 2 - 5040) + 0 * v +
      (9 * y₀ ^ 6 + 180 * y₀ ^ 4 + 2520 * y₀ ^ 2) * v ^ 2 + 0 * v ^ 3 +
      (-15 * y₀ ^ 6 - 210 * y₀ ^ 4) * v ^ 4 + 0 * v ^ 5 +
      (7 * y₀ ^ 6) * v ^ 6 + 0 * v ^ 7 + 0 * v ^ 8 + 0 * v ^ 9
  let F : ℝ → ℝ := fun v => (C v * Real.cos (y₀ * v) + S v * Real.sin (y₀ * v)) / y₀ ^ 8
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F ((1 - u ^ 2) ^ 3 * (-u * Real.sin (y₀ * u))) u := by
    intro u _
    have hlin : HasDerivAt (fun v : ℝ => y₀ * v) y₀ u := by
      simpa using (hasDerivAt_id' u).const_mul y₀
    have hC := hasDerivAt_poly9 0 (y₀ ^ 7 + 18 * y₀ ^ 5 + 360 * y₀ ^ 3 + 5040 * y₀) 0
      (-3 * y₀ ^ 7 - 60 * y₀ ^ 5 - 840 * y₀ ^ 3) 0 (3 * y₀ ^ 7 + 42 * y₀ ^ 5) 0 (-y₀ ^ 7) 0 0 u
    have hS := hasDerivAt_poly9 (-y₀ ^ 6 - 18 * y₀ ^ 4 - 360 * y₀ ^ 2 - 5040) 0
      (9 * y₀ ^ 6 + 180 * y₀ ^ 4 + 2520 * y₀ ^ 2) 0 (-15 * y₀ ^ 6 - 210 * y₀ ^ 4) 0 (7 * y₀ ^ 6) 0 0 0 u
    have htot := ((hC.mul hlin.cos).add (hS.mul hlin.sin)).div_const (y₀ ^ 8)
    change HasDerivAt F _ u at htot
    convert htot using 1
    field_simp [hy₀]
    ring
  rw [poly_integral_helper hd (by fun_prop)]
  dsimp only [F, C, S]
  rw [omega7_of_ne_zero hy₀, omega9_of_ne_zero hy₀]
  simp only [mul_one, mul_neg, Real.cos_neg, Real.sin_neg]
  field_simp [hy₀]
  ring

theorem integral_omega11_deriv_kernel {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    (315 / 256 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * (-u * Real.sin (y₀ * u))) =
      9 * (omega9 y₀ - omega11 y₀) / y₀ := by
  let C : ℝ → ℝ := fun v =>
    0 + (y₀ ^ 9 + 24 * y₀ ^ 7 + 720 * y₀ ^ 5 + 20160 * y₀ ^ 3 + 362880 * y₀) * v + 0 * v ^ 2 +
      (-4 * y₀ ^ 9 - 120 * y₀ ^ 7 - 3360 * y₀ ^ 5 - 60480 * y₀ ^ 3) * v ^ 3 + 0 * v ^ 4 +
      (6 * y₀ ^ 9 + 168 * y₀ ^ 7 + 3024 * y₀ ^ 5) * v ^ 5 + 0 * v ^ 6 +
      (-4 * y₀ ^ 9 - 72 * y₀ ^ 7) * v ^ 7 + 0 * v ^ 8 +
      (y₀ ^ 9) * v ^ 9
  let S : ℝ → ℝ := fun v =>
    (-y₀ ^ 8 - 24 * y₀ ^ 6 - 720 * y₀ ^ 4 - 20160 * y₀ ^ 2 - 362880) + 0 * v +
      (12 * y₀ ^ 8 + 360 * y₀ ^ 6 + 10080 * y₀ ^ 4 + 181440 * y₀ ^ 2) * v ^ 2 + 0 * v ^ 3 +
      (-30 * y₀ ^ 8 - 840 * y₀ ^ 6 - 15120 * y₀ ^ 4) * v ^ 4 + 0 * v ^ 5 +
      (28 * y₀ ^ 8 + 504 * y₀ ^ 6) * v ^ 6 + 0 * v ^ 7 +
      (-9 * y₀ ^ 8) * v ^ 8 + 0 * v ^ 9
  let F : ℝ → ℝ := fun v => (C v * Real.cos (y₀ * v) + S v * Real.sin (y₀ * v)) / y₀ ^ 10
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F ((1 - u ^ 2) ^ 4 * (-u * Real.sin (y₀ * u))) u := by
    intro u _
    have hlin : HasDerivAt (fun v : ℝ => y₀ * v) y₀ u := by
      simpa using (hasDerivAt_id' u).const_mul y₀
    have hC := hasDerivAt_poly9 0 (y₀ ^ 9 + 24 * y₀ ^ 7 + 720 * y₀ ^ 5 + 20160 * y₀ ^ 3 + 362880 * y₀) 0
      (-4 * y₀ ^ 9 - 120 * y₀ ^ 7 - 3360 * y₀ ^ 5 - 60480 * y₀ ^ 3) 0
      (6 * y₀ ^ 9 + 168 * y₀ ^ 7 + 3024 * y₀ ^ 5) 0 (-4 * y₀ ^ 9 - 72 * y₀ ^ 7) 0 (y₀ ^ 9) u
    have hS := hasDerivAt_poly9 (-y₀ ^ 8 - 24 * y₀ ^ 6 - 720 * y₀ ^ 4 - 20160 * y₀ ^ 2 - 362880) 0
      (12 * y₀ ^ 8 + 360 * y₀ ^ 6 + 10080 * y₀ ^ 4 + 181440 * y₀ ^ 2) 0
      (-30 * y₀ ^ 8 - 840 * y₀ ^ 6 - 15120 * y₀ ^ 4) 0 (28 * y₀ ^ 8 + 504 * y₀ ^ 6) 0 (-9 * y₀ ^ 8) 0 u
    have htot := ((hC.mul hlin.cos).add (hS.mul hlin.sin)).div_const (y₀ ^ 10)
    change HasDerivAt F _ u at htot
    convert htot using 1
    field_simp [hy₀]
    ring
  rw [poly_integral_helper hd (by fun_prop)]
  dsimp only [F, C, S]
  rw [omega9_of_ne_zero hy₀, omega11_of_ne_zero hy₀]
  simp only [mul_one, mul_neg, Real.cos_neg, Real.sin_neg]
  field_simp [hy₀]
  ring

theorem abs_omega9_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |omega9 y - omega9 y₀ - (7 * (omega7 y₀ - omega9 y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 18 := by
  have hdiff : omega9 y - omega9 y₀ - (7 * (omega7 y₀ - omega9 y₀) / y₀) * (y - y₀) =
      (35 / 32 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (1 - u ^ 2) ^ 3 *
          (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u)) := by
    rw [← integral_omega9_deriv_kernel hy₀, omega9_eq_integral y, omega9_eq_integral y₀]
    have hi1 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ 3 * Real.cos (y * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ 3 * Real.cos (y₀ * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ 3 * (-u * Real.sin (y₀ * u))) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlin : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 *
        (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u))) =
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * Real.cos (y * u)) -
          (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * Real.cos (y₀ * u)) -
          (y - y₀) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * (-u * Real.sin (y₀ * u)) := by
      have heq : (fun u : ℝ => (1 - u ^ 2) ^ 3 *
          (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u))) =
          (fun u : ℝ => ((1 - u ^ 2) ^ 3 * Real.cos (y * u) - (1 - u ^ 2) ^ 3 * Real.cos (y₀ * u)) -
            (y - y₀) * ((1 - u ^ 2) ^ 3 * (-u * Real.sin (y₀ * u)))) := by ext u; ring
      rw [heq, intervalIntegral.integral_sub (hi1.sub hi2) (hi3.const_mul (y - y₀)),
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    rw [hlin]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 32), ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    (f := fun u : ℝ => (1 - u ^ 2) ^ 3 * (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u)))
    (g := fun u : ℝ => (1 - u ^ 2) ^ 3 * ((y - y₀) ^ 2 * u ^ 2 / 2)) ?_
    ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ 3 * ((y - y₀) ^ 2 * u ^ 2 / 2)).intervalIntegrable _ _)
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * ((y - y₀) ^ 2 * u ^ 2 / 2)) =
        (16 / 315 : ℝ) * (y - y₀) ^ 2 := by
      have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun v : ℝ =>
            0 * v + ((y - y₀) ^ 2 / 6) * v ^ 3 + (-3 * (y - y₀) ^ 2 / 10) * v ^ 5 +
              (3 * (y - y₀) ^ 2 / 14) * v ^ 7 + (-(y - y₀) ^ 2 / 18) * v ^ 9 + 0 * v ^ 11 + 0 * v ^ 13)
            ((1 - u ^ 2) ^ 3 * ((y - y₀) ^ 2 * u ^ 2 / 2)) u := by
        intro u _
        convert hasDerivAt_poly_odd13 0 ((y - y₀) ^ 2 / 6) (-3 * (y - y₀) ^ 2 / 10)
          (3 * (y - y₀) ^ 2 / 14) (-(y - y₀) ^ 2 / 18) 0 0 u using 1
        ring
      rw [poly_integral_helper hd (by fun_prop)]; ring
    rw [hint] at hle; linarith
  · refine Filter.Eventually.of_forall fun u hu => ?_
    have hu1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hu3 : 0 ≤ (1 - u ^ 2) ^ 3 := pow_nonneg hu1 3
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu3]
    have hc := abs_cos_taylor1_sub_le (y₀ * u) (y * u)
    have hrew : (y * u - y₀ * u) ^ 2 / 2 = (y - y₀) ^ 2 * u ^ 2 / 2 := by ring
    rw [hrew] at hc
    exact mul_le_mul_of_nonneg_left hc hu3

theorem abs_omega11_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |omega11 y - omega11 y₀ - (9 * (omega9 y₀ - omega11 y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 22 := by
  have hdiff : omega11 y - omega11 y₀ - (9 * (omega9 y₀ - omega11 y₀) / y₀) * (y - y₀) =
      (315 / 256 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (1 - u ^ 2) ^ 4 *
          (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u)) := by
    rw [← integral_omega11_deriv_kernel hy₀, omega11_eq_integral y, omega11_eq_integral y₀]
    have hi1 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ 4 * Real.cos (y * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ 4 * Real.cos (y₀ * u)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ 4 * (-u * Real.sin (y₀ * u))) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlin : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 *
        (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u))) =
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * Real.cos (y * u)) -
          (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * Real.cos (y₀ * u)) -
          (y - y₀) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * (-u * Real.sin (y₀ * u)) := by
      have heq : (fun u : ℝ => (1 - u ^ 2) ^ 4 *
          (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u))) =
          (fun u : ℝ => ((1 - u ^ 2) ^ 4 * Real.cos (y * u) - (1 - u ^ 2) ^ 4 * Real.cos (y₀ * u)) -
            (y - y₀) * ((1 - u ^ 2) ^ 4 * (-u * Real.sin (y₀ * u)))) := by ext u; ring
      rw [heq, intervalIntegral.integral_sub (hi1.sub hi2) (hi3.const_mul (y - y₀)),
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    rw [hlin]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 315 / 256), ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    (f := fun u : ℝ => (1 - u ^ 2) ^ 4 * (Real.cos (y * u) - Real.cos (y₀ * u) + (y * u - y₀ * u) * Real.sin (y₀ * u)))
    (g := fun u : ℝ => (1 - u ^ 2) ^ 4 * ((y - y₀) ^ 2 * u ^ 2 / 2)) ?_
    ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ 4 * ((y - y₀) ^ 2 * u ^ 2 / 2)).intervalIntegrable _ _)
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * ((y - y₀) ^ 2 * u ^ 2 / 2)) =
        (128 / 3465 : ℝ) * (y - y₀) ^ 2 := by
      have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun v : ℝ =>
            0 * v + ((y - y₀) ^ 2 / 6) * v ^ 3 + (-2 * (y - y₀) ^ 2 / 5) * v ^ 5 +
              (3 * (y - y₀) ^ 2 / 7) * v ^ 7 + (-2 * (y - y₀) ^ 2 / 9) * v ^ 9 +
              ((y - y₀) ^ 2 / 22) * v ^ 11 + 0 * v ^ 13)
            ((1 - u ^ 2) ^ 4 * ((y - y₀) ^ 2 * u ^ 2 / 2)) u := by
        intro u _
        convert hasDerivAt_poly_odd13 0 ((y - y₀) ^ 2 / 6) (-2 * (y - y₀) ^ 2 / 5)
          (3 * (y - y₀) ^ 2 / 7) (-2 * (y - y₀) ^ 2 / 9) ((y - y₀) ^ 2 / 22) 0 u using 1
        ring
      rw [poly_integral_helper hd (by fun_prop)]; ring
    rw [hint] at hle; linarith
  · refine Filter.Eventually.of_forall fun u _ => ?_
    have hu4 : 0 ≤ (1 - u ^ 2) ^ 4 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu4]
    have hc := abs_cos_taylor1_sub_le (y₀ * u) (y * u)
    have hrew : (y * u - y₀ * u) ^ 2 / 2 = (y - y₀) ^ 2 * u ^ 2 / 2 := by ring
    rw [hrew] at hc
    exact mul_le_mul_of_nonneg_left hc hu4

theorem omega9_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 18 ≤ omega9 x ∧ omega9 x ≤ 1 - x ^ 2 / 18 + x ^ 4 / 792 := by
  rw [omega9_eq_integral]
  have hlo : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * (1 - (x * u) ^ 2 / 2)) =
      (32 / 35 : ℝ) * (1 - x ^ 2 / 18) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ =>
          1 * v + (-x ^ 2 / 6 - 1) * v ^ 3 + (3 * x ^ 2 / 10 + 3 / 5) * v ^ 5 +
            (-3 * x ^ 2 / 14 - 1 / 7) * v ^ 7 + (x ^ 2 / 18) * v ^ 9 + 0 * v ^ 11 + 0 * v ^ 13)
          ((1 - u ^ 2) ^ 3 * (1 - (x * u) ^ 2 / 2)) u := by
      intro u _
      convert hasDerivAt_poly_odd13 1 (-x ^ 2 / 6 - 1) (3 * x ^ 2 / 10 + 3 / 5)
        (-3 * x ^ 2 / 14 - 1 / 7) (x ^ 2 / 18) 0 0 u using 1
      ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  have hhi : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) =
      (32 / 35 : ℝ) * (1 - x ^ 2 / 18 + x ^ 4 / 792) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ =>
          1 * v + (-x ^ 2 / 6 - 1) * v ^ 3 + (x ^ 4 / 120 + 3 * x ^ 2 / 10 + 3 / 5) * v ^ 5 +
            (-x ^ 4 / 56 - 3 * x ^ 2 / 14 - 1 / 7) * v ^ 7 + (x ^ 4 / 72 + x ^ 2 / 18) * v ^ 9 +
            (-x ^ 4 / 264) * v ^ 11 + 0 * v ^ 13)
          ((1 - u ^ 2) ^ 3 * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) u := by
      intro u _
      convert hasDerivAt_poly_odd13 1 (-x ^ 2 / 6 - 1) (x ^ 4 / 120 + 3 * x ^ 2 / 10 + 3 / 5)
        (-x ^ 4 / 56 - 3 * x ^ 2 / 14 - 1 / 7) (x ^ 4 / 72 + x ^ 2 / 18) (-x ^ 4 / 264) 0 u using 1
      ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  constructor
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * (1 - (x * u) ^ 2 / 2)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * Real.cos (x * u) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u hu
      have hu1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      exact mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x * u)) (pow_nonneg hu1 3)
    linarith
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * Real.cos (x * u)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u hu
      have hu1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      exact mul_le_mul_of_nonneg_left (cos_le_one_sub_sq_add_pow_four (x * u)) (pow_nonneg hu1 3)
    linarith

theorem omega11_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 22 ≤ omega11 x ∧ omega11 x ≤ 1 - x ^ 2 / 22 + x ^ 4 / 1144 := by
  rw [omega11_eq_integral]
  have hlo : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * (1 - (x * u) ^ 2 / 2)) =
      (256 / 315 : ℝ) * (1 - x ^ 2 / 22) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ =>
          1 * v + (-x ^ 2 / 6 - 4 / 3) * v ^ 3 + (2 * x ^ 2 / 5 + 6 / 5) * v ^ 5 +
            (-3 * x ^ 2 / 7 - 4 / 7) * v ^ 7 + (2 * x ^ 2 / 9 + 1 / 9) * v ^ 9 +
            (-x ^ 2 / 22) * v ^ 11 + 0 * v ^ 13)
          ((1 - u ^ 2) ^ 4 * (1 - (x * u) ^ 2 / 2)) u := by
      intro u _
      convert hasDerivAt_poly_odd13 1 (-x ^ 2 / 6 - 4 / 3) (2 * x ^ 2 / 5 + 6 / 5)
        (-3 * x ^ 2 / 7 - 4 / 7) (2 * x ^ 2 / 9 + 1 / 9) (-x ^ 2 / 22) 0 u using 1
      ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  have hhi : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) =
      (256 / 315 : ℝ) * (1 - x ^ 2 / 22 + x ^ 4 / 1144) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ =>
          1 * v + (-x ^ 2 / 6 - 4 / 3) * v ^ 3 + (x ^ 4 / 120 + 2 * x ^ 2 / 5 + 6 / 5) * v ^ 5 +
            (-x ^ 4 / 42 - 3 * x ^ 2 / 7 - 4 / 7) * v ^ 7 +
            (x ^ 4 / 36 + 2 * x ^ 2 / 9 + 1 / 9) * v ^ 9 +
            (-x ^ 4 / 66 - x ^ 2 / 22) * v ^ 11 + (x ^ 4 / 312) * v ^ 13)
          ((1 - u ^ 2) ^ 4 * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) u := by
      intro u _
      convert hasDerivAt_poly_odd13 1 (-x ^ 2 / 6 - 4 / 3) (x ^ 4 / 120 + 2 * x ^ 2 / 5 + 6 / 5)
        (-x ^ 4 / 42 - 3 * x ^ 2 / 7 - 4 / 7) (x ^ 4 / 36 + 2 * x ^ 2 / 9 + 1 / 9)
        (-x ^ 4 / 66 - x ^ 2 / 22) (x ^ 4 / 312) u using 1
      ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  constructor
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * (1 - (x * u) ^ 2 / 2)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * Real.cos (x * u) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u _
      exact mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x * u)) (by positivity)
    linarith
  · have hint : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * Real.cos (x * u)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u _
      exact mul_le_mul_of_nonneg_left (cos_le_one_sub_sq_add_pow_four (x * u)) (by positivity)
    linarith

/-! ## Decaying Second-Derivative Taylor Remainder Envelopes on `[y_lo, ∞)` -/

/-- General second-order Taylor remainder bound on `[y_lo, ∞)` from a uniform bound `|f'' z| ≤ M`:
`|f y - f y₀ - f' y₀ * (y - y₀)| ≤ (M / 2) * (y - y₀) ^ 2`. -/
theorem abs_taylor1_of_deriv2_le {f f' f'' : ℝ → ℝ} {y_lo y₀ y M : ℝ}
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y)
    (hdf : ∀ z : ℝ, y_lo ≤ z → HasDerivAt f (f' z) z)
    (hdf' : ∀ z : ℝ, y_lo ≤ z → HasDerivAt f' (f'' z) z)
    (hbnd : ∀ z : ℝ, y_lo ≤ z → |f'' z| ≤ M) :
    |f y - f y₀ - f' y₀ * (y - y₀)| ≤ (M / 2) * (y - y₀) ^ 2 := by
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
  let G : ℝ → ℝ := fun u => f (y₀ + s * u) - f y₀ - f' y₀ * (s * u)
  let G' : ℝ → ℝ := fun u => s * (f' (y₀ + s * u) - f' y₀)
  have hGd : ∀ u ∈ Set.Icc (0 : ℝ) d, HasDerivAt G (G' u) u := by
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
      linarith [hG'_ub v (interior_subset hv)]
    have hle := hmono ⟨le_rfl, hd_nn⟩ ⟨hd_nn, le_rfl⟩ hd_nn
    rw [hK1_0] at hle
    dsimp [K1] at hle; linarith
  have hG_lb : -((M / 2) * d ^ 2) ≤ G d := by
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
      linarith [hG'_lb v (interior_subset hv)]
    have hle := hmono ⟨le_rfl, hd_nn⟩ ⟨hd_nn, le_rfl⟩ hd_nn
    rw [hK2_0] at hle
    dsimp [K2] at hle; linarith
  have hGd_eq : G d = f y - f y₀ - f' y₀ * (y - y₀) := by
    dsimp [G]
    rw [hs_mul_d]
    have hy_eq : y₀ + (y - y₀) = y := by ring
    rw [hy_eq]
  have hd_sq : d ^ 2 = (y - y₀) ^ 2 := sq_abs (y - y₀)
  rw [← hGd_eq, ← hd_sq]
  exact abs_le.mpr ⟨hG_lb, hG_ub⟩

theorem abs_sinc_taylor1_sub_le_decay {y_lo y₀ y : ℝ} (hylo : 0 < y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |Real.sinc y - Real.sinc y₀ - ((Real.cos y₀ - Real.sinc y₀) / y₀) * (y - y₀)| ≤
      ((y_lo + 4) / (2 * y_lo ^ 2)) * (y - y₀) ^ 2 := by
  have h := abs_taylor1_of_deriv2_le (f := Real.sinc)
    (f' := fun z => (Real.cos z - Real.sinc z) / z)
    (f'' := fun z => -Real.sinc z - 2 * (Real.cos z - Real.sinc z) / z ^ 2)
    (M := (y_lo + 4) / y_lo ^ 2) hy₀ hy
    (fun z hz => hasDerivAt_sinc_ne_zero (by linarith))
    (fun z hz => by
      have hz_ne : z ≠ 0 := by linarith
      have hnum := (Real.hasDerivAt_cos z).sub (hasDerivAt_sinc_ne_zero hz_ne)
      have hq := hnum.div (hasDerivAt_id' z) hz_ne
      change HasDerivAt (fun w => (Real.cos w - Real.sinc w) / w) _ z at hq
      refine hq.congr_deriv ?_
      simp only [Pi.sub_apply]
      rw [Real.sinc_of_ne_zero hz_ne]
      field_simp [hz_ne]
      ring)
    (fun z hz => by
      have hz_pos : 0 < z := by linarith
      have h1 : |-Real.sinc z - 2 * (Real.cos z - Real.sinc z) / z ^ 2| ≤
          |Real.sinc z| + |2 * (Real.cos z - Real.sinc z) / z ^ 2| := by
        have heq : -Real.sinc z - 2 * (Real.cos z - Real.sinc z) / z ^ 2 =
            (-Real.sinc z) + (-(2 * (Real.cos z - Real.sinc z) / z ^ 2)) := by ring
        rw [heq]
        simpa only [abs_neg] using abs_add_le (-Real.sinc z) (-(2 * (Real.cos z - Real.sinc z) / z ^ 2))
      have h2 : |Real.sinc z| ≤ 1 / y_lo :=
        le_trans (abs_sinc_le_inv hz_pos) (one_div_le_one_div_of_le hylo hz)
      have h3 : |2 * (Real.cos z - Real.sinc z) / z ^ 2| ≤ 4 / y_lo ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos hz_pos)]
        have hc : |Real.cos z - Real.sinc z| ≤ 2 := by
          calc |Real.cos z - Real.sinc z|
            _ ≤ |Real.cos z| + |Real.sinc z| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one z) (Real.abs_sinc_le_one z)
            _ = 2 := by norm_num
        have hsq : y_lo ^ 2 ≤ z ^ 2 := sq_le_sq' (by linarith) hz
        calc 2 * |Real.cos z - Real.sinc z| / z ^ 2
          _ ≤ 4 / z ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg z)
          _ ≤ 4 / y_lo ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo) hsq
      have hrew : 1 / y_lo + 4 / y_lo ^ 2 = (y_lo + 4) / y_lo ^ 2 := by
        field_simp [hylo.ne']
      linarith)
  have hm : ((y_lo + 4) / y_lo ^ 2) / 2 = (y_lo + 4) / (2 * y_lo ^ 2) := by ring
  rwa [hm] at h

/-- Helper for ladder second-derivative decay bounds on `[y_lo, ∞)`. -/
private theorem abs_ladder_taylor1_sub_le_decay {g f prev : ℝ → ℝ} {a : ℝ} {y_lo y₀ y : ℝ}
    (hylo : 0 < y_lo) (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) (ha : 0 < a) (ha2 : 0 ≤ a - 2)
    (hdg : ∀ z : ℝ, z ≠ 0 → HasDerivAt g ((a - 2) * (prev z - g z) / z) z)
    (hdf : ∀ z : ℝ, z ≠ 0 → HasDerivAt f (a * (g z - f z) / z) z)
    (hb_prev : ∀ z : ℝ, |prev z| ≤ 1)
    (hb_g : ∀ z : ℝ, |g z| ≤ 1)
    (hb_f : ∀ z : ℝ, |f z| ≤ 1) :
    |f y - f y₀ - (a * (g y₀ - f y₀) / y₀) * (y - y₀)| ≤
      ((a * (2 * a - 1)) / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have h := abs_taylor1_of_deriv2_le (f := f)
    (f' := fun z => a * (g z - f z) / z)
    (f'' := fun z => (a * (a - 2) * prev z - a * (2 * a - 1) * g z + a * (a + 1) * f z) / z ^ 2)
    (M := (2 * a * (2 * a - 1)) / y_lo ^ 2) hy₀ hy
    (fun z hz => hdf z (by linarith))
    (fun z hz => by
      have hz_ne : z ≠ 0 := by linarith
      have hnum := ((hdg z hz_ne).sub (hdf z hz_ne)).const_mul a
      have hq := hnum.div (hasDerivAt_id' z) hz_ne
      change HasDerivAt (fun w => a * (g w - f w) / w) _ z at hq
      refine hq.congr_deriv ?_
      simp only [Pi.sub_apply]
      field_simp [hz_ne]
      ring)
    (fun z hz => by
      have hz_pos : 0 < z := by linarith
      rw [abs_div, abs_of_pos (sq_pos_of_pos hz_pos)]
      have h1 := abs_add_le (a * (a - 2) * prev z - a * (2 * a - 1) * g z) (a * (a + 1) * f z)
      have h2 := abs_sub (a * (a - 2) * prev z) (a * (2 * a - 1) * g z)
      have hp1 : |a * (a - 2) * prev z| ≤ a * (a - 2) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg ha.le ha2)]
        exact mul_le_of_le_one_right (mul_nonneg ha.le ha2) (hb_prev z)
      have hp2 : |a * (2 * a - 1) * g z| ≤ a * (2 * a - 1) := by
        have hnn : 0 ≤ a * (2 * a - 1) := by nlinarith
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_of_le_one_right hnn (hb_g z)
      have hp3 : |a * (a + 1) * f z| ≤ a * (a + 1) := by
        have hnn : 0 ≤ a * (a + 1) := by nlinarith
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_of_le_one_right hnn (hb_f z)
      have hnum_le : |a * (a - 2) * prev z - a * (2 * a - 1) * g z + a * (a + 1) * f z| ≤
          2 * a * (2 * a - 1) := by nlinarith
      have hsq : y_lo ^ 2 ≤ z ^ 2 := sq_le_sq' (by linarith) hz
      calc |a * (a - 2) * prev z - a * (2 * a - 1) * g z + a * (a + 1) * f z| / z ^ 2
        _ ≤ (2 * a * (2 * a - 1)) / z ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg z)
        _ ≤ (2 * a * (2 * a - 1)) / y_lo ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos hylo) hsq)
  have hm : ((2 * a * (2 * a - 1)) / y_lo ^ 2) / 2 = (a * (2 * a - 1)) / y_lo ^ 2 := by ring
  rwa [hm] at h

theorem abs_omega5_taylor1_sub_le_decay {y_lo y₀ y : ℝ} (hylo : 0 < y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega5 y - omega5 y₀ - (3 * (Real.sinc y₀ - omega5 y₀) / y₀) * (y - y₀)| ≤
      (15 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have h := abs_ladder_taylor1_sub_le_decay (g := Real.sinc) (f := omega5) (prev := Real.cos)
    (a := 3) hylo hy₀ hy (by norm_num) (by norm_num)
    (fun z hz => by convert hasDerivAt_sinc_ne_zero hz using 1; ring)
    (fun z hz => hasDerivAt_omega5_ne_zero hz)
    Real.abs_cos_le_one Real.abs_sinc_le_one abs_omega5_le_one
  norm_num at h
  exact h

theorem abs_omega7_taylor1_sub_le_decay {y_lo y₀ y : ℝ} (hylo : 0 < y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega7 y - omega7 y₀ - (5 * (omega5 y₀ - omega7 y₀) / y₀) * (y - y₀)| ≤
      (45 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have h := abs_ladder_taylor1_sub_le_decay (g := omega5) (f := omega7) (prev := Real.sinc)
    (a := 5) hylo hy₀ hy (by norm_num) (by norm_num)
    (fun z hz => by convert hasDerivAt_omega5_ne_zero hz using 1; ring)
    (fun z hz => hasDerivAt_omega7_ne_zero hz)
    Real.abs_sinc_le_one abs_omega5_le_one abs_omega7_le_one
  norm_num at h
  exact h

theorem abs_omega9_taylor1_sub_le_decay {y_lo y₀ y : ℝ} (hylo : 0 < y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega9 y - omega9 y₀ - (7 * (omega7 y₀ - omega9 y₀) / y₀) * (y - y₀)| ≤
      (91 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have h := abs_ladder_taylor1_sub_le_decay (g := omega7) (f := omega9) (prev := omega5)
    (a := 7) hylo hy₀ hy (by norm_num) (by norm_num)
    (fun z hz => by convert hasDerivAt_omega7_ne_zero hz using 1; ring)
    (fun z hz => hasDerivAt_omega9_ne_zero hz)
    abs_omega5_le_one abs_omega7_le_one abs_omega9_le_one
  norm_num at h
  exact h

theorem abs_omega11_taylor1_sub_le_decay {y_lo y₀ y : ℝ} (hylo : 0 < y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega11 y - omega11 y₀ - (9 * (omega9 y₀ - omega11 y₀) / y₀) * (y - y₀)| ≤
      (153 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have h := abs_ladder_taylor1_sub_le_decay (g := omega9) (f := omega11) (prev := omega7)
    (a := 9) hylo hy₀ hy (by norm_num) (by norm_num)
    (fun z hz => by convert hasDerivAt_omega9_ne_zero hz using 1; ring)
    (fun z hz => hasDerivAt_omega11_ne_zero hz)
    abs_omega7_le_one abs_omega9_le_one abs_omega11_le_one
  norm_num at h
  exact h

end

end TruthMines.UnitDistanceDensity11D

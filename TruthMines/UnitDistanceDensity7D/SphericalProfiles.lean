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

namespace TruthMines.UnitDistanceDensity7D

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

end

end TruthMines.UnitDistanceDensity7D

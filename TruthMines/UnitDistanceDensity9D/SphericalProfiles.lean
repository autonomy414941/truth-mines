import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.Core.Geometry.TorusSpectralDual

/-!
# Nine-Dimensional Spherical Fourier Profile `Ω₉`, Four-Rung Bessel Ladder, and Alternating Envelopes

Defines the spherical Bessel radial Fourier kernel `Ω₅` for `S⁴ ⊂ ℝ⁵` together with its higher-order
companion `Ω₇`:

* `omega5 x = 3 * (sin x - x * cos x) / x³` (`omega5 0 = 1`),
* `omega7 x = 15 * ((3 - x²) * sin x - 3 * x * cos x) / x⁵` (`omega7 0 = 1`),

and proves:
1. Exact 1D ultraspherical integral representations for `Real.sinc`, `omega5`, and `omega7`.
2. Uniform `L^∞` bounds `|omega5 x| ≤ 1`, `|omega7 x| ≤ 1`, and asymptotic decay `|omega5 x| ≤ 3(x + 1)/x³`.
3. The two-rung radial scale-derivative ladder `omega5 → Real.sinc → Real.cos`, direct ultraspherical
   derivatives `sinc' x = -(x / 3) * omega5 x` and `omega5' x = -(x / 5) * omega7 x`, and unboundedness
   of the third scale-derivative `-x * sin x` on `(0, ∞)`.
4. Universal quadratic-quartic envelopes around `0`, continuity of `omega5` and `omega7`, and high-order
   alternating Taylor polynomial enclosures for `sin` and `cos` on `[0, ∞)`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity9D

noncomputable section

open MeasureTheory Set

/-- Five-dimensional spherical Fourier profile `Ω₅(x) = 3 (sin x - x cos x) / x³` (`Ω₅(0) = 1`). -/
def omega5 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 3 * (Real.sin x - x * Real.cos x) / x ^ 3

/-- Seven-dimensional spherical Fourier profile
`Ω₇(x) = 15 ((3 - x²) sin x - 3 x cos x) / x⁵` (`Ω₇(0) = 1`), governing `Ω₅'(x) = -(x / 5) Ω₇(x)`. -/
def omega7 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 5

@[simp] theorem omega5_zero : omega5 0 = 1 := by simp [omega5]
@[simp] theorem omega7_zero : omega7 0 = 1 := by simp [omega7]

theorem omega5_neg (x : ℝ) : omega5 (-x) = omega5 x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    simp only [omega5, hx, hnx, ↓reduceIte, Real.sin_neg, Real.cos_neg]
    ring

theorem omega5_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega5 x = 3 * (Real.sin x - x * Real.cos x) / x ^ 3 := by simp [omega5, hx]

theorem omega7_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega7 x = 15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 5 := by simp [omega7, hx]

private theorem poly_integral_helper {a b : ℝ} {F f : ℝ → ℝ}
    (hd : ∀ u ∈ Set.uIcc a b, HasDerivAt F (f u) u) (hf : Continuous f) :
    (∫ u in a..b, f u) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable a b)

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

/-! ## Derivatives, Scale-Derivative Ladder, and Third-Derivative Unboundedness -/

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

theorem hasDerivAt_sinc_omega5 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.sinc (-(x / 3) * omega5 x) x := by
  refine (hasDerivAt_sinc_ne_zero hx).congr_deriv ?_
  rw [Real.sinc_of_ne_zero hx, omega5_of_ne_zero hx]
  field_simp [hx]
  ring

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

theorem hasDerivAt_omega5_omega7 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega5 (-(x / 5) * omega7 x) x := by
  refine (hasDerivAt_omega5_ne_zero hx).congr_deriv ?_
  rw [Real.sinc_of_ne_zero hx, omega5_of_ne_zero hx, omega7_of_ne_zero hx]
  field_simp [hx]
  ring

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

/-- Scale derivative of the second radial rung `cos (ρ * t)` at `ρ = 1` equals `-t * sin t`,
which is unbounded on `(0, ∞)` (hence the bounded scale-derivative ladder in `ℝ⁵` terminates at
`(omega5, Real.sinc, Real.cos)`). -/
theorem hasDerivAt_cos_scale_at_one (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (s * t)) (-(t * Real.sin t)) 1 := by
  have hlin : HasDerivAt (fun s : ℝ => s * t) t 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const t
  have hcomp := (Real.hasDerivAt_cos (1 * t)).comp (1 : ℝ) hlin
  change HasDerivAt (fun s : ℝ => Real.cos (s * t)) _ 1 at hcomp
  convert hcomp using 1
  simp [mul_comm]

theorem radialThirdScaleDeriv_unbounded (M : ℝ) :
    ∃ t : ℝ, 0 < t ∧ M < |-(t * Real.sin t)| := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|M| / (2 * Real.pi) + 1)
  let t : ℝ := (2 * (k : ℝ) + 1 / 2) * Real.pi
  refine ⟨t, ?_, ?_⟩
  · have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · have hsin : Real.sin t = 1 := by
      have hrew : t = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by dsimp [t]; ring
      rw [hrew, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have ht_pos : 0 < t := by have := Real.pi_pos; positivity
    rw [hsin, mul_one, abs_neg, abs_of_pos ht_pos]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk' : |M| + 2 * Real.pi < (k : ℝ) * (2 * Real.pi) := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      have := (div_lt_iff₀ h2pi).mp (show |M| / (2 * Real.pi) < (k : ℝ) - 1 by linarith)
      linarith
    have hle : M ≤ |M| := le_abs_self M
    dsimp [t]
    linarith

/-! ## Alternating Trigonometric Taylor Envelopes and Continuity of `Ω₅`, `Ω₇` -/

private theorem mono_nonneg_from_zero {g g' : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hg0 : g 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 z, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Icc 0 z, 0 ≤ g' t) :
    0 ≤ g z := by
  have hmono : MonotoneOn g (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hnn t (interior_subset ht))
  rw [← hg0]
  exact hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz

theorem one_sub_sq_div_two_le_cos (z : ℝ) : 1 - z ^ 2 / 2 ≤ Real.cos z := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    rwa [Real.cos_neg, neg_sq] at h
  · have h := mono_nonneg_from_zero (g := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (g' := fun t => t - Real.sin t) hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
          have hd := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
          convert hd using 1; push_cast; ring
        convert (Real.hasDerivAt_cos t).sub hp using 1; ring)
      (fun t ht => by
        by_cases ht1 : 1 < t
        · linarith [Real.sin_le_one t]
        · push Not at ht1; linarith [Real.sin_le ht.1])
    linarith

theorem sin_ge_deg3 {z : ℝ} (hz : 0 ≤ z) : z - z ^ 3 / 6 ≤ Real.sin z := by
  have h := mono_nonneg_from_zero (g := fun t => Real.sin t - (t - t ^ 3 / 6))
    (g' := fun t => Real.cos t - (1 - t ^ 2 / 2)) hz (by simp)
    (fun t _ => by
      have hp : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        have hd := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)
        convert hd using 1; push_cast; ring
      exact (Real.hasDerivAt_sin t).sub hp)
    (fun t _ => by linarith [one_sub_sq_div_two_le_cos t])
  linarith

theorem cos_le_one_sub_sq_add_pow_four (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    rwa [Real.cos_neg, h2, h4] at h
  · have h := mono_nonneg_from_zero (g := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (g' := fun t => Real.sin t - (t - t ^ 3 / 6)) hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
          have hd := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)
          convert hd using 1; push_cast; ring
        convert hp.sub (Real.hasDerivAt_cos t) using 1; ring)
      (fun t ht => by linarith [sin_ge_deg3 ht.1])
    linarith

theorem sin_le_deg5 {z : ℝ} (hz : 0 ≤ z) : Real.sin z ≤ z - z ^ 3 / 6 + z ^ 5 / 120 := by
  have h := mono_nonneg_from_zero (g := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (g' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) hz (by simp)
    (fun t _ => by
      have hp : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        have hd := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)
        convert hd using 1; push_cast; ring
      exact hp.sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [cos_le_one_sub_sq_add_pow_four t])
  linarith

theorem cos_ge_deg6 (z : ℝ) :
    1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 ≤ Real.cos z := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    have h6 : (-z) ^ 6 = z ^ 6 := by ring
    rwa [Real.cos_neg, h2, h4, h6] at h
  · have h := mono_nonneg_from_zero
      (g := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (g' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120)) t := by
          have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
          convert hd using 1; push_cast; ring
        convert (Real.hasDerivAt_cos t).sub hp using 1; ring)
      (fun t ht => by linarith [sin_le_deg5 ht.1])
    linarith

theorem sin_ge_deg7 {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 ≤ Real.sin z := by
  have h := mono_nonneg_from_zero
    (g := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (g' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) hz (by simp)
    (fun t _ => by
      have hp : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        have hd := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)
        convert hd using 1; push_cast; ring
      exact (Real.hasDerivAt_sin t).sub hp)
    (fun t _ => by linarith [cos_ge_deg6 t])
  linarith

theorem cos_le_deg8 (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    have h6 : (-z) ^ 6 = z ^ 6 := by ring
    have h8 : (-z) ^ 8 = z ^ 8 := by ring
    rwa [Real.cos_neg, h2, h4, h6, h8] at h
  · have h := mono_nonneg_from_zero
      (g := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
      (g' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt
            (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t := by
          have hd := ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)
          convert hd using 1; push_cast; ring
        convert hp.sub (Real.hasDerivAt_cos t) using 1; ring)
      (fun t ht => by linarith [sin_ge_deg7 ht.1])
    linarith

theorem sin_le_deg9 {z : ℝ} (hz : 0 ≤ z) :
    Real.sin z ≤ z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 := by
  have h := mono_nonneg_from_zero
    (g := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (g' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    hz (by simp)
    (fun t _ => by
      have hp : HasDerivAt
          (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) t := by
        have hd := ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)
        convert hd using 1; push_cast; ring
      exact hp.sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [cos_le_deg8 t])
  linarith

theorem cos_ge_deg10 (z : ℝ) :
    1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800 ≤
      Real.cos z := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    have h6 : (-z) ^ 6 = z ^ 6 := by ring
    have h8 : (-z) ^ 8 = z ^ 8 := by ring
    have h10 : (-z) ^ 10 = z ^ 10 := by ring
    rwa [Real.cos_neg, h2, h4, h6, h8, h10] at h
  · have h := mono_nonneg_from_zero
      (g := fun t => Real.cos t -
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
      (g' := fun t =>
        (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
      hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt
            (fun u : ℝ =>
              1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880)) t := by
          have hd := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)
          convert hd using 1; push_cast; ring
        convert (Real.hasDerivAt_cos t).sub hp using 1; ring)
      (fun t ht => by linarith [sin_le_deg9 ht.1])
    linarith

theorem sin_ge_deg11 {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 - z ^ 11 / 39916800 ≤
      Real.sin z := by
  have h := mono_nonneg_from_zero
    (g := fun t => Real.sin t -
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
    (g' := fun t => Real.cos t -
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    hz (by simp)
    (fun t _ => by
      have hp : HasDerivAt
          (fun u : ℝ =>
            u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) t := by
        have hd := (((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800)
        convert hd using 1; push_cast; ring
      exact (Real.hasDerivAt_sin t).sub hp)
    (fun t _ => by linarith [cos_ge_deg10 t])
  linarith

theorem cos_le_deg12 (z : ℝ) :
    Real.cos z ≤
      1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800 +
        z ^ 12 / 479001600 := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (by linarith)
    have h2 : (-z) ^ 2 = z ^ 2 := by ring
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    have h6 : (-z) ^ 6 = z ^ 6 := by ring
    have h8 : (-z) ^ 8 = z ^ 8 := by ring
    have h10 : (-z) ^ 10 = z ^ 10 := by ring
    have h12 : (-z) ^ 12 = z ^ 12 := by ring
    rwa [Real.cos_neg, h2, h4, h6, h8, h10, h12] at h
  · have h := mono_nonneg_from_zero
      (g := fun t =>
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 +
          t ^ 12 / 479001600) - Real.cos t)
      (g' := fun t => Real.sin t -
        (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
      hz (by simp)
      (fun t _ => by
        have hp : HasDerivAt
            (fun u : ℝ =>
              1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800 +
                u ^ 12 / 479001600)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
              t ^ 11 / 39916800)) t := by
          have hd := ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).add
            ((hasDerivAt_pow 12 t).div_const 479001600)
          convert hd using 1; push_cast; ring
        convert hp.sub (Real.hasDerivAt_cos t) using 1; ring)
      (fun t ht => by linarith [sin_ge_deg11 ht.1])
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
      have h := ((hasDerivAt_id' u).sub
        (((hasDerivAt_pow 3 u).const_mul (2 + x ^ 2)).div_const 6)).add
        (((hasDerivAt_pow 5 u).const_mul (x ^ 2)).div_const 10)
      convert h using 1; push_cast; ring
    rw [poly_integral_helper hd (by fun_prop)]; ring
  have hhi : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) =
      (4 / 3 : ℝ) * (1 - x ^ 2 / 10 + x ^ 4 / 280) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ =>
          v - (2 + x ^ 2) * v ^ 3 / 6 + (12 * x ^ 2 + x ^ 4) * v ^ 5 / 120 -
            x ^ 4 * v ^ 7 / 168)
          ((1 - u ^ 2) * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24)) u := by
      intro u _
      have h := (((hasDerivAt_id' u).sub
        (((hasDerivAt_pow 3 u).const_mul (2 + x ^ 2)).div_const 6)).add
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
      have h := (((hasDerivAt_id' u).sub
        (((hasDerivAt_pow 3 u).const_mul (4 + x ^ 2)).div_const 6)).add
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
      have h := ((((hasDerivAt_id' u).sub
        (((hasDerivAt_pow 3 u).const_mul (4 + x ^ 2)).div_const 6)).add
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

theorem continuous_omega5 : Continuous omega5 :=
  TruthMines.Core.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := 10) (b := 280) (by norm_num) (by norm_num)
    omega5_zero omega5_quadratic_quartic_bounds
    (fun h => (hasDerivAt_omega5_ne_zero h).continuousAt)

theorem continuous_omega7 : Continuous omega7 :=
  TruthMines.Core.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := 14) (b := 504) (by norm_num) (by norm_num)
    omega7_zero omega7_quadratic_quartic_bounds
    (fun h => (hasDerivAt_omega7_ne_zero h).continuousAt)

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


theorem omega9_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega9 x = 105 * ((15 - 6 * x ^ 2) * Real.sin x - (15 * x - x ^ 3) * Real.cos x) / x ^ 7 := by
  simp [omega9, hx]

@[simp] theorem omega9_zero : omega9 0 = 1 := by simp [omega9]
@[simp] theorem omega11_zero : omega11 0 = 1 := by simp [omega11]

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


/-! ## High-Order Alternating Taylor Enclosures (Degrees 13 to 16) on `[0, ∞)` -/

theorem sin_le_deg13 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
        x ^ 11 / 39916800 + x ^ 13 / 6227020800 := by
  have h := mono_nonneg_from_zero
    (g := fun t =>
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800) - Real.sin t)
    (g' := fun t =>
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600) - Real.cos t)
    hx (by simp)
    (fun t _ => by
      have hp : HasDerivAt
          (fun u : ℝ =>
            u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 -
              u ^ 11 / 39916800 + u ^ 13 / 6227020800)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
            t ^ 10 / 3628800 + t ^ 12 / 479001600) t := by
        have hd := ((((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800)).add
          ((hasDerivAt_pow 13 t).div_const 6227020800)
        convert hd using 1; push_cast; ring
      exact hp.sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [cos_le_deg12 t])
  linarith

theorem cos_ge_deg14 (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 ≤ Real.cos x := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (by linarith)
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    have h8 : (-x) ^ 8 = x ^ 8 := by ring
    have h10 : (-x) ^ 10 = x ^ 10 := by ring
    have h12 : (-x) ^ 12 = x ^ 12 := by ring
    have h14 : (-x) ^ 14 = x ^ 14 := by ring
    rwa [Real.cos_neg, h2, h4, h6, h8, h10, h12, h14] at h
  · have h := mono_nonneg_from_zero
      (g := fun t => Real.cos t -
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
          t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200))
      (g' := fun t =>
        (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
          t ^ 11 / 39916800 + t ^ 13 / 6227020800) - Real.sin t)
      hx (by simp)
      (fun t _ => by
        have hp : HasDerivAt
            (fun u : ℝ =>
              1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 -
                u ^ 10 / 3628800 + u ^ 12 / 479001600 - u ^ 14 / 87178291200)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
              t ^ 11 / 39916800 + t ^ 13 / 6227020800)) t := by
          have hd := (((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).add
            ((hasDerivAt_pow 12 t).div_const 479001600)).sub
            ((hasDerivAt_pow 14 t).div_const 87178291200)
          convert hd using 1; push_cast; ring
        convert (Real.hasDerivAt_cos t).sub hp using 1; ring)
      (fun t ht => by linarith [sin_le_deg13 ht.1])
    linarith

theorem sin_ge_deg15 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 ≤ Real.sin x := by
  have h := mono_nonneg_from_zero
    (g := fun t => Real.sin t -
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 - t ^ 15 / 1307674368000))
    (g' := fun t => Real.cos t -
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200))
    hx (by simp)
    (fun t _ => by
      have hp : HasDerivAt
          (fun u : ℝ =>
            u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 -
              u ^ 11 / 39916800 + u ^ 13 / 6227020800 - u ^ 15 / 1307674368000)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
            t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200) t := by
        have hd := (((((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800)).add
          ((hasDerivAt_pow 13 t).div_const 6227020800)).sub
          ((hasDerivAt_pow 15 t).div_const 1307674368000)
        convert hd using 1; push_cast; ring
      exact (Real.hasDerivAt_sin t).sub hp)
    (fun t _ => by linarith [cos_ge_deg14 t])
  linarith

theorem cos_le_deg16 (x : ℝ) :
    Real.cos x ≤
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
        x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 +
          x ^ 16 / 20922789888000 := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (by linarith)
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    have h8 : (-x) ^ 8 = x ^ 8 := by ring
    have h10 : (-x) ^ 10 = x ^ 10 := by ring
    have h12 : (-x) ^ 12 = x ^ 12 := by ring
    have h14 : (-x) ^ 14 = x ^ 14 := by ring
    have h16 : (-x) ^ 16 = x ^ 16 := by ring
    rwa [Real.cos_neg, h2, h4, h6, h8, h10, h12, h14, h16] at h
  · have h := mono_nonneg_from_zero
      (g := fun t =>
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
          t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 +
            t ^ 16 / 20922789888000) - Real.cos t)
      (g' := fun t => Real.sin t -
        (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
          t ^ 11 / 39916800 + t ^ 13 / 6227020800 - t ^ 15 / 1307674368000))
      hx (by simp)
      (fun t _ => by
        have hp : HasDerivAt
            (fun u : ℝ =>
              1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 -
                u ^ 10 / 3628800 + u ^ 12 / 479001600 - u ^ 14 / 87178291200 +
                  u ^ 16 / 20922789888000)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
              t ^ 11 / 39916800 + t ^ 13 / 6227020800 - t ^ 15 / 1307674368000)) t := by
          have hd := ((((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).add
            ((hasDerivAt_pow 12 t).div_const 479001600)).sub
            ((hasDerivAt_pow 14 t).div_const 87178291200)).add
            ((hasDerivAt_pow 16 t).div_const 20922789888000)
          convert hd using 1; push_cast; ring
        convert hp.sub (Real.hasDerivAt_cos t) using 1; ring)
      (fun t ht => by linarith [sin_ge_deg15 ht.1])
    linarith



theorem continuous_omega9 : Continuous omega9 :=
  TruthMines.Core.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := 18) (b := 792) (by norm_num) (by norm_num)
    omega9_zero omega9_quadratic_quartic_bounds
    (fun h => (hasDerivAt_omega9_ne_zero h).continuousAt)

theorem continuous_omega11 : Continuous omega11 :=
  TruthMines.Core.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := 22) (b := 1144) (by norm_num) (by norm_num)
    omega11_zero omega11_quadratic_quartic_bounds
    (fun h => (hasDerivAt_omega11_ne_zero h).continuousAt)

/-! ## Direct Ultraspherical Derivatives and Three-Term Spherical Bessel Recurrences -/

theorem hasDerivAt_omega7_eq_omega9 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega7 (-(x / 7) * omega9 x) x := by
  convert hasDerivAt_omega7_ne_zero hx using 1
  rw [omega5_of_ne_zero hx, omega7_of_ne_zero hx, omega9_of_ne_zero hx]
  field_simp [hx]; ring

theorem hasDerivAt_omega9_eq_omega11 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega9 (-(x / 9) * omega11 x) x := by
  convert hasDerivAt_omega9_ne_zero hx using 1
  rw [omega7_of_ne_zero hx, omega9_of_ne_zero hx, omega11_of_ne_zero hx]
  field_simp [hx]; ring

theorem sinc_eq_omega5_sub_omega7 (x : ℝ) :
    Real.sinc x = omega5 x - x ^ 2 / 15 * omega7 x := by
  by_cases hx : x = 0
  · subst hx; simp [omega5, omega7]
  · rw [Real.sinc_of_ne_zero hx, omega5_of_ne_zero hx, omega7_of_ne_zero hx]
    field_simp [hx]; ring

theorem omega5_eq_omega7_sub_omega9 (x : ℝ) :
    omega5 x = omega7 x - x ^ 2 / 35 * omega9 x := by
  by_cases hx : x = 0
  · subst hx; simp [omega5, omega7, omega9]
  · rw [omega5_of_ne_zero hx, omega7_of_ne_zero hx, omega9_of_ne_zero hx]
    field_simp [hx]; ring

theorem omega7_eq_omega9_sub_omega11 (x : ℝ) :
    omega7 x = omega9 x - x ^ 2 / 63 * omega11 x := by
  by_cases hx : x = 0
  · subst hx; simp [omega7, omega9, omega11]
  · rw [omega7_of_ne_zero hx, omega9_of_ne_zero hx, omega11_of_ne_zero hx]
    field_simp [hx]; ring

end

end TruthMines.UnitDistanceDensity9D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.Core.Geometry.TorusSpectralDual

/-!
# Five-Dimensional Spherical Fourier Profile `Ω₅`, Derivative Ladder, and Alternating Envelopes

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

namespace TruthMines.UnitDistanceDensity5D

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

end

end TruthMines.UnitDistanceDensity5D

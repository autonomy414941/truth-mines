import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.Core.Geometry.TorusSpectralDual

/-!
# Odd-Dimensional Ultraspherical Fourier Profiles `Ω₅` through `Ω₁₅`

Defines the elementary spherical Bessel radial Fourier profiles for odd Euclidean dimensions
`d ∈ {5, 7, 9, 11, 13, 15}` (`omega5` through `omega15`, together with `Real.sinc` for
`d = 3` and `Real.cos` for `d = 1`), and establishes:

1. Exact one-dimensional ultraspherical integral representations
   `omega_d x = c_k * ∫ u in (-1)..1, (1 - u ^ 2) ^ k * cos (x * u)` (`d = 2k + 3`).
2. Uniform magnitude bounds `|omega_d x| ≤ 1`, universal quadratic-quartic envelopes
   `1 - x ^ 2 / (2 d) ≤ omega_d x ≤ 1 - x ^ 2 / (2 d) + 3 x ^ 4 / (24 d (d + 2))`,
   and global continuity `Continuous omega_d`.
3. Exact pointwise derivatives `d/dx omega_d x = -(x / d) * omega_{d+2} x`, three-term
   spherical Bessel recurrences `omega_{d-2} x - omega_d x = -(x ^ 2 / (d (d - 2))) * omega_{d+2} x`,
   and the six-rung radial scale-derivative ladder (`ρ ≠ 0`) from `omega13` down to `Real.cos`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity13D

noncomputable section

open MeasureTheory Set

/-- Five-dimensional spherical Fourier profile `Ω₅(x)`. -/
def omega5 (x : ℝ) : ℝ :=
  if x = 0 then 1 else (3 * Real.sin x - 3 * x * Real.cos x) / x ^ 3

/-- Seven-dimensional spherical Fourier profile `Ω₇(x)`. -/
def omega7 (x : ℝ) : ℝ :=
  if x = 0 then 1 else ((45 - 15 * x ^ 2) * Real.sin x - 45 * x * Real.cos x) / x ^ 5

/-- Nine-dimensional spherical Fourier profile `Ω₉(x)`. -/
def omega9 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else ((1575 - 630 * x ^ 2) * Real.sin x + (105 * x ^ 3 - 1575 * x) * Real.cos x) / x ^ 7

/-- Eleven-dimensional spherical Fourier profile `Ω₁₁(x)`. -/
def omega11 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else ((945 * x ^ 4 - 42525 * x ^ 2 + 99225) * Real.sin x +
      (9450 * x ^ 3 - 99225 * x) * Real.cos x) / x ^ 9

/-- Thirteen-dimensional spherical Fourier profile `Ω₁₃(x)`. -/
def omega13 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else ((155925 * x ^ 4 - 4365900 * x ^ 2 + 9823275) * Real.sin x +
      (-10395 * x ^ 5 + 1091475 * x ^ 3 - 9823275 * x) * Real.cos x) / x ^ 11

/-- Fifteen-dimensional spherical Fourier profile `Ω₁₅(x)`. -/
def omega15 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else ((-135135 * x ^ 6 + 28378350 * x ^ 4 - 638512875 * x ^ 2 + 1404728325) * Real.sin x +
      (-2837835 * x ^ 5 + 170270100 * x ^ 3 - 1404728325 * x) * Real.cos x) / x ^ 13

@[simp] theorem omega5_zero : omega5 0 = 1 := by simp [omega5]
@[simp] theorem omega7_zero : omega7 0 = 1 := by simp [omega7]
@[simp] theorem omega9_zero : omega9 0 = 1 := by simp [omega9]
@[simp] theorem omega11_zero : omega11 0 = 1 := by simp [omega11]
@[simp] theorem omega13_zero : omega13 0 = 1 := by simp [omega13]
@[simp] theorem omega15_zero : omega15 0 = 1 := by simp [omega15]

theorem omega5_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega5 x = (3 * Real.sin x - 3 * x * Real.cos x) / x ^ 3 := by simp [omega5, hx]

theorem omega7_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega7 x = ((45 - 15 * x ^ 2) * Real.sin x - 45 * x * Real.cos x) / x ^ 5 := by
  simp [omega7, hx]

theorem omega9_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega9 x =
      ((1575 - 630 * x ^ 2) * Real.sin x + (105 * x ^ 3 - 1575 * x) * Real.cos x) / x ^ 7 := by
  simp [omega9, hx]

theorem omega11_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega11 x =
      ((945 * x ^ 4 - 42525 * x ^ 2 + 99225) * Real.sin x +
        (9450 * x ^ 3 - 99225 * x) * Real.cos x) / x ^ 9 := by
  simp [omega11, hx]

theorem omega13_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega13 x =
      ((155925 * x ^ 4 - 4365900 * x ^ 2 + 9823275) * Real.sin x +
        (-10395 * x ^ 5 + 1091475 * x ^ 3 - 9823275 * x) * Real.cos x) / x ^ 11 := by
  simp [omega13, hx]

theorem omega15_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega15 x =
      ((-135135 * x ^ 6 + 28378350 * x ^ 4 - 638512875 * x ^ 2 + 1404728325) * Real.sin x +
        (-2837835 * x ^ 5 + 170270100 * x ^ 3 - 1404728325 * x) * Real.cos x) / x ^ 13 := by
  simp [omega15, hx]

theorem omega13_neg (x : ℝ) : omega13 (-x) = omega13 x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [omega13_of_ne_zero (neg_ne_zero.mpr hx), omega13_of_ne_zero hx,
      Real.sin_neg, Real.cos_neg]
    field_simp [hx]
    ring

/-! ## Universal `cos` Quadratic-Quartic Taylor Envelopes -/

theorem one_sub_sq_div_two_le_cos (z : ℝ) : 1 - z ^ 2 / 2 ≤ Real.cos z := by
  have h : |z| ^ 2 / 2 = z ^ 2 / 2 := by rw [sq_abs]
  have key : ∀ w : ℝ, 0 ≤ w → 1 - w ^ 2 / 2 ≤ Real.cos w := by
    intro w hw
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) w,
        HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 / 2)) (t - Real.sin t) t := by
      intro t _
      have hd := (Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
      convert hd using 1; ring
    have hmono : MonotoneOn (fun s => Real.cos s - (1 - s ^ 2 / 2)) (Set.Icc 0 w) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w) (by fun_prop)
        (fun t ht => (hdiff t (interior_subset ht)).hasDerivWithinAt) ?_
      intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht).1
      linarith [Real.sin_le ht0]
    have h0 := hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
    simp at h0
    linarith
  have habs := key |z| (abs_nonneg z)
  rwa [h, Real.cos_abs] at habs

theorem cos_le_one_sub_sq_add_pow_four (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 := by
  have key : ∀ w : ℝ, 0 ≤ w → Real.cos w ≤ 1 - w ^ 2 / 2 + w ^ 4 / 24 := by
    intro w hw
    have hsin_ge : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
      intro t ht
      have hdiff1 : ∀ s ∈ Set.Icc (0 : ℝ) t,
          HasDerivAt (fun r => Real.sin r - (r - r ^ 3 / 6))
            (Real.cos s - (1 - s ^ 2 / 2)) s := by
        intro s _
        have hd := (Real.hasDerivAt_sin s).sub
          ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6))
        convert hd using 1; ring
      have hmono1 : MonotoneOn (fun r => Real.sin r - (r - r ^ 3 / 6)) (Set.Icc 0 t) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) (by fun_prop)
          (fun s hs => (hdiff1 s (interior_subset hs)).hasDerivWithinAt)
          (fun s _ => sub_nonneg.mpr (one_sub_sq_div_two_le_cos s))
      have h0 := hmono1 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      simp at h0; linarith
    have hdiff2 : ∀ t ∈ Set.Icc (0 : ℝ) w,
        HasDerivAt (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
      intro t _
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      convert hd using 1; ring
    have hmono2 : MonotoneOn (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
        (Set.Icc 0 w) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w) (by fun_prop)
        (fun t ht => (hdiff2 t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => sub_nonneg.mpr (hsin_ge t (interior_subset ht).1))
    have h0 := hmono2 ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
    simp at h0; linarith
  have habs := key |z| (abs_nonneg z)
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h4 : |z| ^ 4 = z ^ 4 := by
    calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
      _ = (z ^ 2) ^ 2 := by rw [h2]
      _ = z ^ 4 := by ring
  rwa [h2, h4, Real.cos_abs] at habs

/-! ## Generic Ultraspherical Integral Representation and Moment Consequences -/

private theorem poly_integral_helper {a b : ℝ} {F f : ℝ → ℝ}
    (hd : ∀ u ∈ Set.uIcc a b, HasDerivAt F (f u) u) (hf : Continuous f) :
    (∫ u in a..b, f u) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable a b)

private theorem hasDerivAt_poly_trig (x : ℝ) {hx : x ≠ 0} (k : ℕ)
    (A B A' B' : ℝ → ℝ)
    (hA : ∀ u, HasDerivAt A (A' u) u)
    (hB : ∀ u, HasDerivAt B (B' u) u)
    (u : ℝ) :
    HasDerivAt
      (fun v => (A v * Real.sin (x * v) + B v * Real.cos (x * v)) / x ^ k)
      (((A' u - B u * x) * Real.sin (x * u) + (A u * x + B' u) * Real.cos (x * u)) / x ^ k) u := by
  have hlin : HasDerivAt (fun v : ℝ => x * v) x u := by
    simpa using (hasDerivAt_id' u).const_mul x
  have htot := (((hA u).mul hlin.sin).add ((hB u).mul hlin.cos)).div_const (x ^ k)
  convert htot using 1
  field_simp [hx]
  ring

private theorem ultraspherical_bounds_of_integral {f : ℝ → ℝ} {c mTwo mFour : ℝ} (hc : 0 < c)
    (k : ℕ)
    (hrep : ∀ x : ℝ, f x = c * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k * Real.cos (x * u))
    (hmZero : c * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k) = 1)
    (hmTwo : c * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ k) = mTwo)
    (hmFour : c * (∫ u in (-1 : ℝ)..1, u ^ 4 * (1 - u ^ 2) ^ k) = mFour) :
    (∀ x : ℝ, |f x| ≤ 1) ∧
    (∀ x : ℝ, 1 - mTwo / 2 * x ^ 2 ≤ f x ∧ f x ≤ 1 - mTwo / 2 * x ^ 2 + mFour / 24 * x ^ 4) := by
  have hw_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (1 - u ^ 2) ^ k := by
    intro u hu
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    exact pow_nonneg (by linarith) k
  constructor
  · intro x
    rw [hrep x, abs_mul, abs_of_pos hc]
    have hle1 : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k * Real.cos (x * u)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k := by
      refine intervalIntegral.integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u hu
      nlinarith [hw_nn u hu, Real.cos_le_one (x * u)]
    have hle2 : -(∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k * Real.cos (x * u) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u hu
      nlinarith [hw_nn u hu, Real.neg_one_le_cos (x * u)]
    have habs : |∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k * Real.cos (x * u)| ≤ ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k := abs_le.mpr ⟨hle2, hle1⟩
    nlinarith [hmZero, habs, hc]
  · intro x
    rw [hrep x]
    have hlo_int :
        (∫ u in (-1 : ℝ)..1,
          ((1 - u ^ 2) ^ k - (x ^ 2 / 2) * (u ^ 2 * (1 - u ^ 2) ^ k))) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k * Real.cos (x * u) := by
      refine intervalIntegral.integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u hu
      have hcos := one_sub_sq_div_two_le_cos (x * u)
      have hmul := mul_le_mul_of_nonneg_left hcos (hw_nn u hu)
      linarith [show (1 - u ^ 2) ^ k * (1 - (x * u) ^ 2 / 2) =
        (1 - u ^ 2) ^ k - (x ^ 2 / 2) * (u ^ 2 * (1 - u ^ 2) ^ k) by ring]
    have hhi_int :
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k * Real.cos (x * u)) ≤
        ∫ u in (-1 : ℝ)..1,
          (((1 - u ^ 2) ^ k - (x ^ 2 / 2) * (u ^ 2 * (1 - u ^ 2) ^ k)) +
            (x ^ 4 / 24) * (u ^ 4 * (1 - u ^ 2) ^ k)) := by
      refine intervalIntegral.integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro u hu
      have hcos := cos_le_one_sub_sq_add_pow_four (x * u)
      have hmul := mul_le_mul_of_nonneg_left hcos (hw_nn u hu)
      linarith [show (1 - u ^ 2) ^ k * (1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24) =
        ((1 - u ^ 2) ^ k - (x ^ 2 / 2) * (u ^ 2 * (1 - u ^ 2) ^ k)) +
          (x ^ 4 / 24) * (u ^ 4 * (1 - u ^ 2) ^ k) by ring]
    have hsplit1 :
        (∫ u in (-1 : ℝ)..1,
          ((1 - u ^ 2) ^ k - (x ^ 2 / 2) * (u ^ 2 * (1 - u ^ 2) ^ k))) =
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k) -
          (x ^ 2 / 2) * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ k) := by
      rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    have hsplit2 :
        (∫ u in (-1 : ℝ)..1,
          (((1 - u ^ 2) ^ k - (x ^ 2 / 2) * (u ^ 2 * (1 - u ^ 2) ^ k)) +
            (x ^ 4 / 24) * (u ^ 4 * (1 - u ^ 2) ^ k))) =
        ((∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k) -
          (x ^ 2 / 2) * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ k)) +
          (x ^ 4 / 24) * (∫ u in (-1 : ℝ)..1, u ^ 4 * (1 - u ^ 2) ^ k) := by
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _), hsplit1,
        intervalIntegral.integral_const_mul]
    rw [hsplit1] at hlo_int
    rw [hsplit2] at hhi_int
    have hlo_c := mul_le_mul_of_nonneg_left hlo_int hc.le
    have hhi_c := mul_le_mul_of_nonneg_left hhi_int hc.le
    have h1 : c * ((∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k) - (x ^ 2 / 2) * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ k)) = 1 - mTwo / 2 * x ^ 2 := by linear_combination hmZero - (x ^ 2 / 2) * hmTwo
    have h2 : c * (((∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ k) - (x ^ 2 / 2) * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ k)) + (x ^ 4 / 24) * (∫ u in (-1 : ℝ)..1, u ^ 4 * (1 - u ^ 2) ^ k)) = 1 - mTwo / 2 * x ^ 2 + mFour / 24 * x ^ 4 := by linear_combination hmZero - (x ^ 2 / 2) * hmTwo + (x ^ 4 / 24) * hmFour
    exact ⟨by linarith, by linarith⟩

private theorem even_pow_integral (n : ℕ) :
    (∫ u in (-1 : ℝ)..1, u ^ (2 * n)) = 2 / (2 * (n : ℝ) + 1) := by
  have hpos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => v ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) (u ^ (2 * n)) u := by
    intro u _
    have h := (hasDerivAt_pow (2 * n + 1) u).div_const (2 * (n : ℝ) + 1)
    convert h using 1
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp [hpos]
  rw [poly_integral_helper hd (by fun_prop)]
  have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [one_pow, hodd]
  ring

theorem sinc_eq_integral (x : ℝ) :
    Real.sinc x = (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx; simp; norm_num
  · let F : ℝ → ℝ := fun u => Real.sin (x * u) / x
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (Real.cos (x * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun v : ℝ => x * v) x u := by
        simpa using (hasDerivAt_id' u).const_mul x
      have h2 : HasDerivAt F (Real.cos (x * u) * x / x) u := h1.sin.div_const x
      rwa [mul_div_cancel_right₀ _ hx] at h2
    rw [poly_integral_helper hderiv (by fun_prop)]
    dsimp only [F]
    rw [Real.sinc_of_ne_zero hx, mul_one, mul_neg_one, Real.sin_neg]
    field_simp [hx]; ring

private theorem moment0_5 :
    (3 / 4 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 1) = 1 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((-1 : ℝ) * v ^ 3 + (3 : ℝ) * v ^ 1) / (3 : ℝ)) ((1 - u ^ 2) ^ 1) u := by
    intro u _
    have h := ((((hasDerivAt_pow 3 u).const_mul (-1 : ℝ)).add ((hasDerivAt_pow 1 u).const_mul (3 : ℝ)))).div_const (3 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment2_5 :
    (3 / 4 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ 1) = 1 / 5 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((-3 : ℝ) * v ^ 5 + (5 : ℝ) * v ^ 3) / (15 : ℝ)) (u ^ 2 * (1 - u ^ 2) ^ 1) u := by
    intro u _
    have h := ((((hasDerivAt_pow 5 u).const_mul (-3 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (5 : ℝ)))).div_const (15 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment4_5 :
    (3 / 4 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 4 * (1 - u ^ 2) ^ 1) = 3 / 35 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((-5 : ℝ) * v ^ 7 + (7 : ℝ) * v ^ 5) / (35 : ℝ)) (u ^ 4 * (1 - u ^ 2) ^ 1) u := by
    intro u _
    have h := ((((hasDerivAt_pow 7 u).const_mul (-5 : ℝ)).add ((hasDerivAt_pow 5 u).const_mul (7 : ℝ)))).div_const (35 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

theorem omega5_eq_integral (x : ℝ) :
    omega5 x = (3 / 4 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 1 * Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp only [omega5_zero, zero_mul, Real.cos_zero, mul_one]
    exact moment0_5.symm
  · let A : ℝ → ℝ := fun v => ((-1 : ℝ) * x ^ 2) * v ^ 2 + ((1 : ℝ) * x ^ 2 + (2 : ℝ))
    let B : ℝ → ℝ := fun v => ((-2 : ℝ) * x) * v
    have hA : ∀ u, HasDerivAt A (((-2 : ℝ) * x ^ 2) * u) u := by
      intro u
      have h := (((hasDerivAt_pow 2 u).const_mul ((-1 : ℝ) * x ^ 2)).add (hasDerivAt_const u ((1 : ℝ) * x ^ 2 + (2 : ℝ))))
      convert h using 1; ring
    have hB : ∀ u, HasDerivAt B (((-2 : ℝ) * x)) u := by
      intro u
      have h := ((hasDerivAt_id' u).const_mul ((-2 : ℝ) * x))
      convert h using 1; ring
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v => (A v * Real.sin (x * v) + B v * Real.cos (x * v)) / x ^ 3)
          ((1 - u ^ 2) ^ 1 * Real.cos (x * u)) u := by
      intro u _
      have h := hasDerivAt_poly_trig x (hx := hx) 3 A B
        (fun u => ((-2 : ℝ) * x ^ 2) * u) (fun u => ((-2 : ℝ) * x)) hA hB u
      convert h using 1
      dsimp only [A, B]
      field_simp [hx]; ring
    rw [poly_integral_helper hd (by fun_prop), omega5_of_ne_zero hx]
    dsimp only [A, B]
    rw [mul_one, mul_neg_one, Real.sin_neg, Real.cos_neg]
    field_simp [hx]; ring

theorem abs_omega5_le_one (x : ℝ) : |omega5 x| ≤ 1 :=
  (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 3 / 4)
    1 omega5_eq_integral
    moment0_5 moment2_5 moment4_5).1 x

theorem omega5_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 10 ≤ omega5 x ∧
      omega5 x ≤ 1 - x ^ 2 / 10 + x ^ 4 / 280 := by
  have h := (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 3 / 4)
    1 omega5_eq_integral
    moment0_5 moment2_5 moment4_5).2 x
  refine ⟨by linarith, by linarith⟩

theorem continuous_omega5 : Continuous omega5 := by
  refine TruthMines.Core.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := (10 : ℝ)) (b := (280 : ℝ)) (by norm_num) (by norm_num)
    omega5_zero omega5_quadratic_quartic_bounds ?_
  intro x hx
  have hg : ContinuousAt (fun y : ℝ => (3 * Real.sin y - 3 * y * Real.cos y) / y ^ 3) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 3 hx)
  have hcongr : (fun y : ℝ => (3 * Real.sin y - 3 * y * Real.cos y) / y ^ 3) =ᶠ[nhds x] omega5 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (omega5_of_ne_zero hy).symm
  exact hg.congr hcongr

private theorem moment0_7 :
    (15 / 16 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2) = 1 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((3 : ℝ) * v ^ 5 + (-10 : ℝ) * v ^ 3 + (15 : ℝ) * v ^ 1) / (15 : ℝ)) ((1 - u ^ 2) ^ 2) u := by
    intro u _
    have h := (((((hasDerivAt_pow 5 u).const_mul (3 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-10 : ℝ))).add ((hasDerivAt_pow 1 u).const_mul (15 : ℝ)))).div_const (15 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment2_7 :
    (15 / 16 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ 2) = 1 / 7 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((15 : ℝ) * v ^ 7 + (-42 : ℝ) * v ^ 5 + (35 : ℝ) * v ^ 3) / (105 : ℝ)) (u ^ 2 * (1 - u ^ 2) ^ 2) u := by
    intro u _
    have h := (((((hasDerivAt_pow 7 u).const_mul (15 : ℝ)).add ((hasDerivAt_pow 5 u).const_mul (-42 : ℝ))).add ((hasDerivAt_pow 3 u).const_mul (35 : ℝ)))).div_const (105 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment4_7 :
    (15 / 16 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 4 * (1 - u ^ 2) ^ 2) = 1 / 21 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((35 : ℝ) * v ^ 9 + (-90 : ℝ) * v ^ 7 + (63 : ℝ) * v ^ 5) / (315 : ℝ)) (u ^ 4 * (1 - u ^ 2) ^ 2) u := by
    intro u _
    have h := (((((hasDerivAt_pow 9 u).const_mul (35 : ℝ)).add ((hasDerivAt_pow 7 u).const_mul (-90 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (63 : ℝ)))).div_const (315 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

theorem omega7_eq_integral (x : ℝ) :
    omega7 x = (15 / 16 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp only [omega7_zero, zero_mul, Real.cos_zero, mul_one]
    exact moment0_7.symm
  · let A : ℝ → ℝ := fun v => ((1 : ℝ) * x ^ 4) * v ^ 4 + ((-2 : ℝ) * x ^ 4 + (-12 : ℝ) * x ^ 2) * v ^ 2 + ((1 : ℝ) * x ^ 4 + (4 : ℝ) * x ^ 2 + (24 : ℝ))
    let B : ℝ → ℝ := fun v => ((4 : ℝ) * x ^ 3) * v ^ 3 + ((-4 : ℝ) * x ^ 3 + (-24 : ℝ) * x) * v
    have hA : ∀ u, HasDerivAt A (((4 : ℝ) * x ^ 4) * u ^ 3 + ((-4 : ℝ) * x ^ 4 + (-24 : ℝ) * x ^ 2) * u) u := by
      intro u
      have h := ((((hasDerivAt_pow 4 u).const_mul ((1 : ℝ) * x ^ 4)).add ((hasDerivAt_pow 2 u).const_mul ((-2 : ℝ) * x ^ 4 + (-12 : ℝ) * x ^ 2))).add (hasDerivAt_const u ((1 : ℝ) * x ^ 4 + (4 : ℝ) * x ^ 2 + (24 : ℝ))))
      convert h using 1; ring
    have hB : ∀ u, HasDerivAt B (((12 : ℝ) * x ^ 3) * u ^ 2 + ((-4 : ℝ) * x ^ 3 + (-24 : ℝ) * x)) u := by
      intro u
      have h := (((hasDerivAt_pow 3 u).const_mul ((4 : ℝ) * x ^ 3)).add ((hasDerivAt_id' u).const_mul ((-4 : ℝ) * x ^ 3 + (-24 : ℝ) * x)))
      convert h using 1; ring
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v => (A v * Real.sin (x * v) + B v * Real.cos (x * v)) / x ^ 5)
          ((1 - u ^ 2) ^ 2 * Real.cos (x * u)) u := by
      intro u _
      have h := hasDerivAt_poly_trig x (hx := hx) 5 A B
        (fun u => ((4 : ℝ) * x ^ 4) * u ^ 3 + ((-4 : ℝ) * x ^ 4 + (-24 : ℝ) * x ^ 2) * u) (fun u => ((12 : ℝ) * x ^ 3) * u ^ 2 + ((-4 : ℝ) * x ^ 3 + (-24 : ℝ) * x)) hA hB u
      convert h using 1
      dsimp only [A, B]
      field_simp [hx]; ring
    rw [poly_integral_helper hd (by fun_prop), omega7_of_ne_zero hx]
    dsimp only [A, B]
    rw [mul_one, mul_neg_one, Real.sin_neg, Real.cos_neg]
    field_simp [hx]; ring

theorem abs_omega7_le_one (x : ℝ) : |omega7 x| ≤ 1 :=
  (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 15 / 16)
    2 omega7_eq_integral
    moment0_7 moment2_7 moment4_7).1 x

theorem omega7_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 14 ≤ omega7 x ∧
      omega7 x ≤ 1 - x ^ 2 / 14 + x ^ 4 / 504 := by
  have h := (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 15 / 16)
    2 omega7_eq_integral
    moment0_7 moment2_7 moment4_7).2 x
  refine ⟨by linarith, by linarith⟩

theorem continuous_omega7 : Continuous omega7 := by
  refine TruthMines.Core.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := (14 : ℝ)) (b := (504 : ℝ)) (by norm_num) (by norm_num)
    omega7_zero omega7_quadratic_quartic_bounds ?_
  intro x hx
  have hg : ContinuousAt (fun y : ℝ => ((45 - 15 * y ^ 2) * Real.sin y - 45 * y * Real.cos y) / y ^ 5) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 5 hx)
  have hcongr : (fun y : ℝ => ((45 - 15 * y ^ 2) * Real.sin y - 45 * y * Real.cos y) / y ^ 5) =ᶠ[nhds x] omega7 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (omega7_of_ne_zero hy).symm
  exact hg.congr hcongr

private theorem moment0_9 :
    (35 / 32 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3) = 1 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((-5 : ℝ) * v ^ 7 + (21 : ℝ) * v ^ 5 + (-35 : ℝ) * v ^ 3 + (35 : ℝ) * v ^ 1) / (35 : ℝ)) ((1 - u ^ 2) ^ 3) u := by
    intro u _
    have h := ((((((hasDerivAt_pow 7 u).const_mul (-5 : ℝ)).add ((hasDerivAt_pow 5 u).const_mul (21 : ℝ))).add ((hasDerivAt_pow 3 u).const_mul (-35 : ℝ))).add ((hasDerivAt_pow 1 u).const_mul (35 : ℝ)))).div_const (35 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment2_9 :
    (35 / 32 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ 3) = 1 / 9 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((-35 : ℝ) * v ^ 9 + (135 : ℝ) * v ^ 7 + (-189 : ℝ) * v ^ 5 + (105 : ℝ) * v ^ 3) / (315 : ℝ)) (u ^ 2 * (1 - u ^ 2) ^ 3) u := by
    intro u _
    have h := ((((((hasDerivAt_pow 9 u).const_mul (-35 : ℝ)).add ((hasDerivAt_pow 7 u).const_mul (135 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-189 : ℝ))).add ((hasDerivAt_pow 3 u).const_mul (105 : ℝ)))).div_const (315 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment4_9 :
    (35 / 32 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 4 * (1 - u ^ 2) ^ 3) = 1 / 33 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((-105 : ℝ) * v ^ 11 + (385 : ℝ) * v ^ 9 + (-495 : ℝ) * v ^ 7 + (231 : ℝ) * v ^ 5) / (1155 : ℝ)) (u ^ 4 * (1 - u ^ 2) ^ 3) u := by
    intro u _
    have h := ((((((hasDerivAt_pow 11 u).const_mul (-105 : ℝ)).add ((hasDerivAt_pow 9 u).const_mul (385 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-495 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (231 : ℝ)))).div_const (1155 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

theorem omega9_eq_integral (x : ℝ) :
    omega9 x = (35 / 32 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp only [omega9_zero, zero_mul, Real.cos_zero, mul_one]
    exact moment0_9.symm
  · let A : ℝ → ℝ := fun v => ((-1 : ℝ) * x ^ 6) * v ^ 6 + ((3 : ℝ) * x ^ 6 + (30 : ℝ) * x ^ 4) * v ^ 4 + ((-3 : ℝ) * x ^ 6 + (-36 : ℝ) * x ^ 4 + (-360 : ℝ) * x ^ 2) * v ^ 2 + ((1 : ℝ) * x ^ 6 + (6 : ℝ) * x ^ 4 + (72 : ℝ) * x ^ 2 + (720 : ℝ))
    let B : ℝ → ℝ := fun v => ((-6 : ℝ) * x ^ 5) * v ^ 5 + ((12 : ℝ) * x ^ 5 + (120 : ℝ) * x ^ 3) * v ^ 3 + ((-6 : ℝ) * x ^ 5 + (-72 : ℝ) * x ^ 3 + (-720 : ℝ) * x) * v
    have hA : ∀ u, HasDerivAt A (((-6 : ℝ) * x ^ 6) * u ^ 5 + ((12 : ℝ) * x ^ 6 + (120 : ℝ) * x ^ 4) * u ^ 3 + ((-6 : ℝ) * x ^ 6 + (-72 : ℝ) * x ^ 4 + (-720 : ℝ) * x ^ 2) * u) u := by
      intro u
      have h := (((((hasDerivAt_pow 6 u).const_mul ((-1 : ℝ) * x ^ 6)).add ((hasDerivAt_pow 4 u).const_mul ((3 : ℝ) * x ^ 6 + (30 : ℝ) * x ^ 4))).add ((hasDerivAt_pow 2 u).const_mul ((-3 : ℝ) * x ^ 6 + (-36 : ℝ) * x ^ 4 + (-360 : ℝ) * x ^ 2))).add (hasDerivAt_const u ((1 : ℝ) * x ^ 6 + (6 : ℝ) * x ^ 4 + (72 : ℝ) * x ^ 2 + (720 : ℝ))))
      convert h using 1; ring
    have hB : ∀ u, HasDerivAt B (((-30 : ℝ) * x ^ 5) * u ^ 4 + ((36 : ℝ) * x ^ 5 + (360 : ℝ) * x ^ 3) * u ^ 2 + ((-6 : ℝ) * x ^ 5 + (-72 : ℝ) * x ^ 3 + (-720 : ℝ) * x)) u := by
      intro u
      have h := ((((hasDerivAt_pow 5 u).const_mul ((-6 : ℝ) * x ^ 5)).add ((hasDerivAt_pow 3 u).const_mul ((12 : ℝ) * x ^ 5 + (120 : ℝ) * x ^ 3))).add ((hasDerivAt_id' u).const_mul ((-6 : ℝ) * x ^ 5 + (-72 : ℝ) * x ^ 3 + (-720 : ℝ) * x)))
      convert h using 1; ring
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v => (A v * Real.sin (x * v) + B v * Real.cos (x * v)) / x ^ 7)
          ((1 - u ^ 2) ^ 3 * Real.cos (x * u)) u := by
      intro u _
      have h := hasDerivAt_poly_trig x (hx := hx) 7 A B
        (fun u => ((-6 : ℝ) * x ^ 6) * u ^ 5 + ((12 : ℝ) * x ^ 6 + (120 : ℝ) * x ^ 4) * u ^ 3 + ((-6 : ℝ) * x ^ 6 + (-72 : ℝ) * x ^ 4 + (-720 : ℝ) * x ^ 2) * u) (fun u => ((-30 : ℝ) * x ^ 5) * u ^ 4 + ((36 : ℝ) * x ^ 5 + (360 : ℝ) * x ^ 3) * u ^ 2 + ((-6 : ℝ) * x ^ 5 + (-72 : ℝ) * x ^ 3 + (-720 : ℝ) * x)) hA hB u
      convert h using 1
      dsimp only [A, B]
      field_simp [hx]; ring
    rw [poly_integral_helper hd (by fun_prop), omega9_of_ne_zero hx]
    dsimp only [A, B]
    rw [mul_one, mul_neg_one, Real.sin_neg, Real.cos_neg]
    field_simp [hx]; ring

theorem abs_omega9_le_one (x : ℝ) : |omega9 x| ≤ 1 :=
  (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 35 / 32)
    3 omega9_eq_integral
    moment0_9 moment2_9 moment4_9).1 x

theorem omega9_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 18 ≤ omega9 x ∧
      omega9 x ≤ 1 - x ^ 2 / 18 + x ^ 4 / 792 := by
  have h := (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 35 / 32)
    3 omega9_eq_integral
    moment0_9 moment2_9 moment4_9).2 x
  refine ⟨by linarith, by linarith⟩

theorem continuous_omega9 : Continuous omega9 := by
  refine TruthMines.Core.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := (18 : ℝ)) (b := (792 : ℝ)) (by norm_num) (by norm_num)
    omega9_zero omega9_quadratic_quartic_bounds ?_
  intro x hx
  have hg : ContinuousAt (fun y : ℝ => ((1575 - 630 * y ^ 2) * Real.sin y + (105 * y ^ 3 - 1575 * y) * Real.cos y) / y ^ 7) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 7 hx)
  have hcongr : (fun y : ℝ => ((1575 - 630 * y ^ 2) * Real.sin y + (105 * y ^ 3 - 1575 * y) * Real.cos y) / y ^ 7) =ᶠ[nhds x] omega9 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (omega9_of_ne_zero hy).symm
  exact hg.congr hcongr

private theorem moment0_11 :
    (315 / 256 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4) = 1 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((35 : ℝ) * v ^ 9 + (-180 : ℝ) * v ^ 7 + (378 : ℝ) * v ^ 5 + (-420 : ℝ) * v ^ 3 + (315 : ℝ) * v ^ 1) / (315 : ℝ)) ((1 - u ^ 2) ^ 4) u := by
    intro u _
    have h := (((((((hasDerivAt_pow 9 u).const_mul (35 : ℝ)).add ((hasDerivAt_pow 7 u).const_mul (-180 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (378 : ℝ))).add ((hasDerivAt_pow 3 u).const_mul (-420 : ℝ))).add ((hasDerivAt_pow 1 u).const_mul (315 : ℝ)))).div_const (315 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment2_11 :
    (315 / 256 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ 4) = 1 / 11 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((315 : ℝ) * v ^ 11 + (-1540 : ℝ) * v ^ 9 + (2970 : ℝ) * v ^ 7 + (-2772 : ℝ) * v ^ 5 + (1155 : ℝ) * v ^ 3) / (3465 : ℝ)) (u ^ 2 * (1 - u ^ 2) ^ 4) u := by
    intro u _
    have h := (((((((hasDerivAt_pow 11 u).const_mul (315 : ℝ)).add ((hasDerivAt_pow 9 u).const_mul (-1540 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (2970 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-2772 : ℝ))).add ((hasDerivAt_pow 3 u).const_mul (1155 : ℝ)))).div_const (3465 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment4_11 :
    (315 / 256 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 4 * (1 - u ^ 2) ^ 4) = 3 / 143 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((1155 : ℝ) * v ^ 13 + (-5460 : ℝ) * v ^ 11 + (10010 : ℝ) * v ^ 9 + (-8580 : ℝ) * v ^ 7 + (3003 : ℝ) * v ^ 5) / (15015 : ℝ)) (u ^ 4 * (1 - u ^ 2) ^ 4) u := by
    intro u _
    have h := (((((((hasDerivAt_pow 13 u).const_mul (1155 : ℝ)).add ((hasDerivAt_pow 11 u).const_mul (-5460 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (10010 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-8580 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (3003 : ℝ)))).div_const (15015 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

theorem omega11_eq_integral (x : ℝ) :
    omega11 x = (315 / 256 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp only [omega11_zero, zero_mul, Real.cos_zero, mul_one]
    exact moment0_11.symm
  · let A : ℝ → ℝ := fun v => ((1 : ℝ) * x ^ 8) * v ^ 8 + ((-4 : ℝ) * x ^ 8 + (-56 : ℝ) * x ^ 6) * v ^ 6 + ((6 : ℝ) * x ^ 8 + (120 : ℝ) * x ^ 6 + (1680 : ℝ) * x ^ 4) * v ^ 4 + ((-4 : ℝ) * x ^ 8 + (-72 : ℝ) * x ^ 6 + (-1440 : ℝ) * x ^ 4 + (-20160 : ℝ) * x ^ 2) * v ^ 2 + ((1 : ℝ) * x ^ 8 + (8 : ℝ) * x ^ 6 + (144 : ℝ) * x ^ 4 + (2880 : ℝ) * x ^ 2 + (40320 : ℝ))
    let B : ℝ → ℝ := fun v => ((8 : ℝ) * x ^ 7) * v ^ 7 + ((-24 : ℝ) * x ^ 7 + (-336 : ℝ) * x ^ 5) * v ^ 5 + ((24 : ℝ) * x ^ 7 + (480 : ℝ) * x ^ 5 + (6720 : ℝ) * x ^ 3) * v ^ 3 + ((-8 : ℝ) * x ^ 7 + (-144 : ℝ) * x ^ 5 + (-2880 : ℝ) * x ^ 3 + (-40320 : ℝ) * x) * v
    have hA : ∀ u, HasDerivAt A (((8 : ℝ) * x ^ 8) * u ^ 7 + ((-24 : ℝ) * x ^ 8 + (-336 : ℝ) * x ^ 6) * u ^ 5 + ((24 : ℝ) * x ^ 8 + (480 : ℝ) * x ^ 6 + (6720 : ℝ) * x ^ 4) * u ^ 3 + ((-8 : ℝ) * x ^ 8 + (-144 : ℝ) * x ^ 6 + (-2880 : ℝ) * x ^ 4 + (-40320 : ℝ) * x ^ 2) * u) u := by
      intro u
      have h := ((((((hasDerivAt_pow 8 u).const_mul ((1 : ℝ) * x ^ 8)).add ((hasDerivAt_pow 6 u).const_mul ((-4 : ℝ) * x ^ 8 + (-56 : ℝ) * x ^ 6))).add ((hasDerivAt_pow 4 u).const_mul ((6 : ℝ) * x ^ 8 + (120 : ℝ) * x ^ 6 + (1680 : ℝ) * x ^ 4))).add ((hasDerivAt_pow 2 u).const_mul ((-4 : ℝ) * x ^ 8 + (-72 : ℝ) * x ^ 6 + (-1440 : ℝ) * x ^ 4 + (-20160 : ℝ) * x ^ 2))).add (hasDerivAt_const u ((1 : ℝ) * x ^ 8 + (8 : ℝ) * x ^ 6 + (144 : ℝ) * x ^ 4 + (2880 : ℝ) * x ^ 2 + (40320 : ℝ))))
      convert h using 1; ring
    have hB : ∀ u, HasDerivAt B (((56 : ℝ) * x ^ 7) * u ^ 6 + ((-120 : ℝ) * x ^ 7 + (-1680 : ℝ) * x ^ 5) * u ^ 4 + ((72 : ℝ) * x ^ 7 + (1440 : ℝ) * x ^ 5 + (20160 : ℝ) * x ^ 3) * u ^ 2 + ((-8 : ℝ) * x ^ 7 + (-144 : ℝ) * x ^ 5 + (-2880 : ℝ) * x ^ 3 + (-40320 : ℝ) * x)) u := by
      intro u
      have h := (((((hasDerivAt_pow 7 u).const_mul ((8 : ℝ) * x ^ 7)).add ((hasDerivAt_pow 5 u).const_mul ((-24 : ℝ) * x ^ 7 + (-336 : ℝ) * x ^ 5))).add ((hasDerivAt_pow 3 u).const_mul ((24 : ℝ) * x ^ 7 + (480 : ℝ) * x ^ 5 + (6720 : ℝ) * x ^ 3))).add ((hasDerivAt_id' u).const_mul ((-8 : ℝ) * x ^ 7 + (-144 : ℝ) * x ^ 5 + (-2880 : ℝ) * x ^ 3 + (-40320 : ℝ) * x)))
      convert h using 1; ring
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v => (A v * Real.sin (x * v) + B v * Real.cos (x * v)) / x ^ 9)
          ((1 - u ^ 2) ^ 4 * Real.cos (x * u)) u := by
      intro u _
      have h := hasDerivAt_poly_trig x (hx := hx) 9 A B
        (fun u => ((8 : ℝ) * x ^ 8) * u ^ 7 + ((-24 : ℝ) * x ^ 8 + (-336 : ℝ) * x ^ 6) * u ^ 5 + ((24 : ℝ) * x ^ 8 + (480 : ℝ) * x ^ 6 + (6720 : ℝ) * x ^ 4) * u ^ 3 + ((-8 : ℝ) * x ^ 8 + (-144 : ℝ) * x ^ 6 + (-2880 : ℝ) * x ^ 4 + (-40320 : ℝ) * x ^ 2) * u) (fun u => ((56 : ℝ) * x ^ 7) * u ^ 6 + ((-120 : ℝ) * x ^ 7 + (-1680 : ℝ) * x ^ 5) * u ^ 4 + ((72 : ℝ) * x ^ 7 + (1440 : ℝ) * x ^ 5 + (20160 : ℝ) * x ^ 3) * u ^ 2 + ((-8 : ℝ) * x ^ 7 + (-144 : ℝ) * x ^ 5 + (-2880 : ℝ) * x ^ 3 + (-40320 : ℝ) * x)) hA hB u
      convert h using 1
      dsimp only [A, B]
      field_simp [hx]; ring
    rw [poly_integral_helper hd (by fun_prop), omega11_of_ne_zero hx]
    dsimp only [A, B]
    rw [mul_one, mul_neg_one, Real.sin_neg, Real.cos_neg]
    field_simp [hx]; ring

theorem abs_omega11_le_one (x : ℝ) : |omega11 x| ≤ 1 :=
  (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 315 / 256)
    4 omega11_eq_integral
    moment0_11 moment2_11 moment4_11).1 x

theorem omega11_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 22 ≤ omega11 x ∧
      omega11 x ≤ 1 - x ^ 2 / 22 + x ^ 4 / 1144 := by
  have h := (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 315 / 256)
    4 omega11_eq_integral
    moment0_11 moment2_11 moment4_11).2 x
  refine ⟨by linarith, by linarith⟩

theorem continuous_omega11 : Continuous omega11 := by
  refine TruthMines.Core.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := (22 : ℝ)) (b := (1144 : ℝ)) (by norm_num) (by norm_num)
    omega11_zero omega11_quadratic_quartic_bounds ?_
  intro x hx
  have hg : ContinuousAt (fun y : ℝ => ((945 * y ^ 4 - 42525 * y ^ 2 + 99225) * Real.sin y + (9450 * y ^ 3 - 99225 * y) * Real.cos y) / y ^ 9) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 9 hx)
  have hcongr : (fun y : ℝ => ((945 * y ^ 4 - 42525 * y ^ 2 + 99225) * Real.sin y + (9450 * y ^ 3 - 99225 * y) * Real.cos y) / y ^ 9) =ᶠ[nhds x] omega11 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (omega11_of_ne_zero hy).symm
  exact hg.congr hcongr

private theorem moment0_13 :
    (693 / 512 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 5) = 1 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((-63 : ℝ) * v ^ 11 + (385 : ℝ) * v ^ 9 + (-990 : ℝ) * v ^ 7 + (1386 : ℝ) * v ^ 5 + (-1155 : ℝ) * v ^ 3 + (693 : ℝ) * v ^ 1) / (693 : ℝ)) ((1 - u ^ 2) ^ 5) u := by
    intro u _
    have h := ((((((((hasDerivAt_pow 11 u).const_mul (-63 : ℝ)).add ((hasDerivAt_pow 9 u).const_mul (385 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-990 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (1386 : ℝ))).add ((hasDerivAt_pow 3 u).const_mul (-1155 : ℝ))).add ((hasDerivAt_pow 1 u).const_mul (693 : ℝ)))).div_const (693 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment2_13 :
    (693 / 512 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ 5) = 1 / 13 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((-693 : ℝ) * v ^ 13 + (4095 : ℝ) * v ^ 11 + (-10010 : ℝ) * v ^ 9 + (12870 : ℝ) * v ^ 7 + (-9009 : ℝ) * v ^ 5 + (3003 : ℝ) * v ^ 3) / (9009 : ℝ)) (u ^ 2 * (1 - u ^ 2) ^ 5) u := by
    intro u _
    have h := ((((((((hasDerivAt_pow 13 u).const_mul (-693 : ℝ)).add ((hasDerivAt_pow 11 u).const_mul (4095 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-10010 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (12870 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-9009 : ℝ))).add ((hasDerivAt_pow 3 u).const_mul (3003 : ℝ)))).div_const (9009 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment4_13 :
    (693 / 512 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 4 * (1 - u ^ 2) ^ 5) = 1 / 65 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((-3003 : ℝ) * v ^ 15 + (17325 : ℝ) * v ^ 13 + (-40950 : ℝ) * v ^ 11 + (50050 : ℝ) * v ^ 9 + (-32175 : ℝ) * v ^ 7 + (9009 : ℝ) * v ^ 5) / (45045 : ℝ)) (u ^ 4 * (1 - u ^ 2) ^ 5) u := by
    intro u _
    have h := ((((((((hasDerivAt_pow 15 u).const_mul (-3003 : ℝ)).add ((hasDerivAt_pow 13 u).const_mul (17325 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (-40950 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (50050 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-32175 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (9009 : ℝ)))).div_const (45045 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

theorem omega13_eq_integral (x : ℝ) :
    omega13 x = (693 / 512 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 5 * Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp only [omega13_zero, zero_mul, Real.cos_zero, mul_one]
    exact moment0_13.symm
  · let A : ℝ → ℝ := fun v => ((-1 : ℝ) * x ^ 10) * v ^ 10 + ((5 : ℝ) * x ^ 10 + (90 : ℝ) * x ^ 8) * v ^ 8 + ((-10 : ℝ) * x ^ 10 + (-280 : ℝ) * x ^ 8 + (-5040 : ℝ) * x ^ 6) * v ^ 6 + ((10 : ℝ) * x ^ 10 + (300 : ℝ) * x ^ 8 + (8400 : ℝ) * x ^ 6 + (151200 : ℝ) * x ^ 4) * v ^ 4 + ((-5 : ℝ) * x ^ 10 + (-120 : ℝ) * x ^ 8 + (-3600 : ℝ) * x ^ 6 + (-100800 : ℝ) * x ^ 4 + (-1814400 : ℝ) * x ^ 2) * v ^ 2 + ((1 : ℝ) * x ^ 10 + (10 : ℝ) * x ^ 8 + (240 : ℝ) * x ^ 6 + (7200 : ℝ) * x ^ 4 + (201600 : ℝ) * x ^ 2 + (3628800 : ℝ))
    let B : ℝ → ℝ := fun v => ((-10 : ℝ) * x ^ 9) * v ^ 9 + ((40 : ℝ) * x ^ 9 + (720 : ℝ) * x ^ 7) * v ^ 7 + ((-60 : ℝ) * x ^ 9 + (-1680 : ℝ) * x ^ 7 + (-30240 : ℝ) * x ^ 5) * v ^ 5 + ((40 : ℝ) * x ^ 9 + (1200 : ℝ) * x ^ 7 + (33600 : ℝ) * x ^ 5 + (604800 : ℝ) * x ^ 3) * v ^ 3 + ((-10 : ℝ) * x ^ 9 + (-240 : ℝ) * x ^ 7 + (-7200 : ℝ) * x ^ 5 + (-201600 : ℝ) * x ^ 3 + (-3628800 : ℝ) * x) * v
    have hA : ∀ u, HasDerivAt A (((-10 : ℝ) * x ^ 10) * u ^ 9 + ((40 : ℝ) * x ^ 10 + (720 : ℝ) * x ^ 8) * u ^ 7 + ((-60 : ℝ) * x ^ 10 + (-1680 : ℝ) * x ^ 8 + (-30240 : ℝ) * x ^ 6) * u ^ 5 + ((40 : ℝ) * x ^ 10 + (1200 : ℝ) * x ^ 8 + (33600 : ℝ) * x ^ 6 + (604800 : ℝ) * x ^ 4) * u ^ 3 + ((-10 : ℝ) * x ^ 10 + (-240 : ℝ) * x ^ 8 + (-7200 : ℝ) * x ^ 6 + (-201600 : ℝ) * x ^ 4 + (-3628800 : ℝ) * x ^ 2) * u) u := by
      intro u
      have h := (((((((hasDerivAt_pow 10 u).const_mul ((-1 : ℝ) * x ^ 10)).add ((hasDerivAt_pow 8 u).const_mul ((5 : ℝ) * x ^ 10 + (90 : ℝ) * x ^ 8))).add ((hasDerivAt_pow 6 u).const_mul ((-10 : ℝ) * x ^ 10 + (-280 : ℝ) * x ^ 8 + (-5040 : ℝ) * x ^ 6))).add ((hasDerivAt_pow 4 u).const_mul ((10 : ℝ) * x ^ 10 + (300 : ℝ) * x ^ 8 + (8400 : ℝ) * x ^ 6 + (151200 : ℝ) * x ^ 4))).add ((hasDerivAt_pow 2 u).const_mul ((-5 : ℝ) * x ^ 10 + (-120 : ℝ) * x ^ 8 + (-3600 : ℝ) * x ^ 6 + (-100800 : ℝ) * x ^ 4 + (-1814400 : ℝ) * x ^ 2))).add (hasDerivAt_const u ((1 : ℝ) * x ^ 10 + (10 : ℝ) * x ^ 8 + (240 : ℝ) * x ^ 6 + (7200 : ℝ) * x ^ 4 + (201600 : ℝ) * x ^ 2 + (3628800 : ℝ))))
      convert h using 1; ring
    have hB : ∀ u, HasDerivAt B (((-90 : ℝ) * x ^ 9) * u ^ 8 + ((280 : ℝ) * x ^ 9 + (5040 : ℝ) * x ^ 7) * u ^ 6 + ((-300 : ℝ) * x ^ 9 + (-8400 : ℝ) * x ^ 7 + (-151200 : ℝ) * x ^ 5) * u ^ 4 + ((120 : ℝ) * x ^ 9 + (3600 : ℝ) * x ^ 7 + (100800 : ℝ) * x ^ 5 + (1814400 : ℝ) * x ^ 3) * u ^ 2 + ((-10 : ℝ) * x ^ 9 + (-240 : ℝ) * x ^ 7 + (-7200 : ℝ) * x ^ 5 + (-201600 : ℝ) * x ^ 3 + (-3628800 : ℝ) * x)) u := by
      intro u
      have h := ((((((hasDerivAt_pow 9 u).const_mul ((-10 : ℝ) * x ^ 9)).add ((hasDerivAt_pow 7 u).const_mul ((40 : ℝ) * x ^ 9 + (720 : ℝ) * x ^ 7))).add ((hasDerivAt_pow 5 u).const_mul ((-60 : ℝ) * x ^ 9 + (-1680 : ℝ) * x ^ 7 + (-30240 : ℝ) * x ^ 5))).add ((hasDerivAt_pow 3 u).const_mul ((40 : ℝ) * x ^ 9 + (1200 : ℝ) * x ^ 7 + (33600 : ℝ) * x ^ 5 + (604800 : ℝ) * x ^ 3))).add ((hasDerivAt_id' u).const_mul ((-10 : ℝ) * x ^ 9 + (-240 : ℝ) * x ^ 7 + (-7200 : ℝ) * x ^ 5 + (-201600 : ℝ) * x ^ 3 + (-3628800 : ℝ) * x)))
      convert h using 1; ring
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v => (A v * Real.sin (x * v) + B v * Real.cos (x * v)) / x ^ 11)
          ((1 - u ^ 2) ^ 5 * Real.cos (x * u)) u := by
      intro u _
      have h := hasDerivAt_poly_trig x (hx := hx) 11 A B
        (fun u => ((-10 : ℝ) * x ^ 10) * u ^ 9 + ((40 : ℝ) * x ^ 10 + (720 : ℝ) * x ^ 8) * u ^ 7 + ((-60 : ℝ) * x ^ 10 + (-1680 : ℝ) * x ^ 8 + (-30240 : ℝ) * x ^ 6) * u ^ 5 + ((40 : ℝ) * x ^ 10 + (1200 : ℝ) * x ^ 8 + (33600 : ℝ) * x ^ 6 + (604800 : ℝ) * x ^ 4) * u ^ 3 + ((-10 : ℝ) * x ^ 10 + (-240 : ℝ) * x ^ 8 + (-7200 : ℝ) * x ^ 6 + (-201600 : ℝ) * x ^ 4 + (-3628800 : ℝ) * x ^ 2) * u) (fun u => ((-90 : ℝ) * x ^ 9) * u ^ 8 + ((280 : ℝ) * x ^ 9 + (5040 : ℝ) * x ^ 7) * u ^ 6 + ((-300 : ℝ) * x ^ 9 + (-8400 : ℝ) * x ^ 7 + (-151200 : ℝ) * x ^ 5) * u ^ 4 + ((120 : ℝ) * x ^ 9 + (3600 : ℝ) * x ^ 7 + (100800 : ℝ) * x ^ 5 + (1814400 : ℝ) * x ^ 3) * u ^ 2 + ((-10 : ℝ) * x ^ 9 + (-240 : ℝ) * x ^ 7 + (-7200 : ℝ) * x ^ 5 + (-201600 : ℝ) * x ^ 3 + (-3628800 : ℝ) * x)) hA hB u
      convert h using 1
      dsimp only [A, B]
      field_simp [hx]; ring
    rw [poly_integral_helper hd (by fun_prop), omega13_of_ne_zero hx]
    dsimp only [A, B]
    rw [mul_one, mul_neg_one, Real.sin_neg, Real.cos_neg]
    field_simp [hx]; ring

theorem abs_omega13_le_one (x : ℝ) : |omega13 x| ≤ 1 :=
  (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 693 / 512)
    5 omega13_eq_integral
    moment0_13 moment2_13 moment4_13).1 x

theorem omega13_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 26 ≤ omega13 x ∧
      omega13 x ≤ 1 - x ^ 2 / 26 + x ^ 4 / 1560 := by
  have h := (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 693 / 512)
    5 omega13_eq_integral
    moment0_13 moment2_13 moment4_13).2 x
  refine ⟨by linarith, by linarith⟩

theorem continuous_omega13 : Continuous omega13 := by
  refine TruthMines.Core.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := (26 : ℝ)) (b := (1560 : ℝ)) (by norm_num) (by norm_num)
    omega13_zero omega13_quadratic_quartic_bounds ?_
  intro x hx
  have hg : ContinuousAt (fun y : ℝ => ((155925 * y ^ 4 - 4365900 * y ^ 2 + 9823275) * Real.sin y + (-10395 * y ^ 5 + 1091475 * y ^ 3 - 9823275 * y) * Real.cos y) / y ^ 11) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 11 hx)
  have hcongr : (fun y : ℝ => ((155925 * y ^ 4 - 4365900 * y ^ 2 + 9823275) * Real.sin y + (-10395 * y ^ 5 + 1091475 * y ^ 3 - 9823275 * y) * Real.cos y) / y ^ 11) =ᶠ[nhds x] omega13 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (omega13_of_ne_zero hy).symm
  exact hg.congr hcongr

private theorem moment0_15 :
    (3003 / 2048 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 6) = 1 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((231 : ℝ) * v ^ 13 + (-1638 : ℝ) * v ^ 11 + (5005 : ℝ) * v ^ 9 + (-8580 : ℝ) * v ^ 7 + (9009 : ℝ) * v ^ 5 + (-6006 : ℝ) * v ^ 3 + (3003 : ℝ) * v ^ 1) / (3003 : ℝ)) ((1 - u ^ 2) ^ 6) u := by
    intro u _
    have h := (((((((((hasDerivAt_pow 13 u).const_mul (231 : ℝ)).add ((hasDerivAt_pow 11 u).const_mul (-1638 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (5005 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-8580 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (9009 : ℝ))).add ((hasDerivAt_pow 3 u).const_mul (-6006 : ℝ))).add ((hasDerivAt_pow 1 u).const_mul (3003 : ℝ)))).div_const (3003 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment2_15 :
    (3003 / 2048 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ 6) = 1 / 15 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((3003 : ℝ) * v ^ 15 + (-20790 : ℝ) * v ^ 13 + (61425 : ℝ) * v ^ 11 + (-100100 : ℝ) * v ^ 9 + (96525 : ℝ) * v ^ 7 + (-54054 : ℝ) * v ^ 5 + (15015 : ℝ) * v ^ 3) / (45045 : ℝ)) (u ^ 2 * (1 - u ^ 2) ^ 6) u := by
    intro u _
    have h := (((((((((hasDerivAt_pow 15 u).const_mul (3003 : ℝ)).add ((hasDerivAt_pow 13 u).const_mul (-20790 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (61425 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-100100 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (96525 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-54054 : ℝ))).add ((hasDerivAt_pow 3 u).const_mul (15015 : ℝ)))).div_const (45045 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

private theorem moment4_15 :
    (3003 / 2048 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ 4 * (1 - u ^ 2) ^ 6) = 1 / 85 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ((15015 : ℝ) * v ^ 17 + (-102102 : ℝ) * v ^ 15 + (294525 : ℝ) * v ^ 13 + (-464100 : ℝ) * v ^ 11 + (425425 : ℝ) * v ^ 9 + (-218790 : ℝ) * v ^ 7 + (51051 : ℝ) * v ^ 5) / (255255 : ℝ)) (u ^ 4 * (1 - u ^ 2) ^ 6) u := by
    intro u _
    have h := (((((((((hasDerivAt_pow 17 u).const_mul (15015 : ℝ)).add ((hasDerivAt_pow 15 u).const_mul (-102102 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (294525 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (-464100 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (425425 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-218790 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (51051 : ℝ)))).div_const (255255 : ℝ)
    convert h using 1; ring
  rw [poly_integral_helper hd (by fun_prop)]
  norm_num

theorem omega15_eq_integral (x : ℝ) :
    omega15 x = (3003 / 2048 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 6 * Real.cos (x * u) := by
  by_cases hx : x = 0
  · subst hx
    simp only [omega15_zero, zero_mul, Real.cos_zero, mul_one]
    exact moment0_15.symm
  · let A : ℝ → ℝ := fun v => ((1 : ℝ) * x ^ 12) * v ^ 12 + ((-6 : ℝ) * x ^ 12 + (-132 : ℝ) * x ^ 10) * v ^ 10 + ((15 : ℝ) * x ^ 12 + (540 : ℝ) * x ^ 10 + (11880 : ℝ) * x ^ 8) * v ^ 8 + ((-20 : ℝ) * x ^ 12 + (-840 : ℝ) * x ^ 10 + (-30240 : ℝ) * x ^ 8 + (-665280 : ℝ) * x ^ 6) * v ^ 6 + ((15 : ℝ) * x ^ 12 + (600 : ℝ) * x ^ 10 + (25200 : ℝ) * x ^ 8 + (907200 : ℝ) * x ^ 6 + (19958400 : ℝ) * x ^ 4) * v ^ 4 + ((-6 : ℝ) * x ^ 12 + (-180 : ℝ) * x ^ 10 + (-7200 : ℝ) * x ^ 8 + (-302400 : ℝ) * x ^ 6 + (-10886400 : ℝ) * x ^ 4 + (-239500800 : ℝ) * x ^ 2) * v ^ 2 + ((1 : ℝ) * x ^ 12 + (12 : ℝ) * x ^ 10 + (360 : ℝ) * x ^ 8 + (14400 : ℝ) * x ^ 6 + (604800 : ℝ) * x ^ 4 + (21772800 : ℝ) * x ^ 2 + (479001600 : ℝ))
    let B : ℝ → ℝ := fun v => ((12 : ℝ) * x ^ 11) * v ^ 11 + ((-60 : ℝ) * x ^ 11 + (-1320 : ℝ) * x ^ 9) * v ^ 9 + ((120 : ℝ) * x ^ 11 + (4320 : ℝ) * x ^ 9 + (95040 : ℝ) * x ^ 7) * v ^ 7 + ((-120 : ℝ) * x ^ 11 + (-5040 : ℝ) * x ^ 9 + (-181440 : ℝ) * x ^ 7 + (-3991680 : ℝ) * x ^ 5) * v ^ 5 + ((60 : ℝ) * x ^ 11 + (2400 : ℝ) * x ^ 9 + (100800 : ℝ) * x ^ 7 + (3628800 : ℝ) * x ^ 5 + (79833600 : ℝ) * x ^ 3) * v ^ 3 + ((-12 : ℝ) * x ^ 11 + (-360 : ℝ) * x ^ 9 + (-14400 : ℝ) * x ^ 7 + (-604800 : ℝ) * x ^ 5 + (-21772800 : ℝ) * x ^ 3 + (-479001600 : ℝ) * x) * v
    have hA : ∀ u, HasDerivAt A (((12 : ℝ) * x ^ 12) * u ^ 11 + ((-60 : ℝ) * x ^ 12 + (-1320 : ℝ) * x ^ 10) * u ^ 9 + ((120 : ℝ) * x ^ 12 + (4320 : ℝ) * x ^ 10 + (95040 : ℝ) * x ^ 8) * u ^ 7 + ((-120 : ℝ) * x ^ 12 + (-5040 : ℝ) * x ^ 10 + (-181440 : ℝ) * x ^ 8 + (-3991680 : ℝ) * x ^ 6) * u ^ 5 + ((60 : ℝ) * x ^ 12 + (2400 : ℝ) * x ^ 10 + (100800 : ℝ) * x ^ 8 + (3628800 : ℝ) * x ^ 6 + (79833600 : ℝ) * x ^ 4) * u ^ 3 + ((-12 : ℝ) * x ^ 12 + (-360 : ℝ) * x ^ 10 + (-14400 : ℝ) * x ^ 8 + (-604800 : ℝ) * x ^ 6 + (-21772800 : ℝ) * x ^ 4 + (-479001600 : ℝ) * x ^ 2) * u) u := by
      intro u
      have h := ((((((((hasDerivAt_pow 12 u).const_mul ((1 : ℝ) * x ^ 12)).add ((hasDerivAt_pow 10 u).const_mul ((-6 : ℝ) * x ^ 12 + (-132 : ℝ) * x ^ 10))).add ((hasDerivAt_pow 8 u).const_mul ((15 : ℝ) * x ^ 12 + (540 : ℝ) * x ^ 10 + (11880 : ℝ) * x ^ 8))).add ((hasDerivAt_pow 6 u).const_mul ((-20 : ℝ) * x ^ 12 + (-840 : ℝ) * x ^ 10 + (-30240 : ℝ) * x ^ 8 + (-665280 : ℝ) * x ^ 6))).add ((hasDerivAt_pow 4 u).const_mul ((15 : ℝ) * x ^ 12 + (600 : ℝ) * x ^ 10 + (25200 : ℝ) * x ^ 8 + (907200 : ℝ) * x ^ 6 + (19958400 : ℝ) * x ^ 4))).add ((hasDerivAt_pow 2 u).const_mul ((-6 : ℝ) * x ^ 12 + (-180 : ℝ) * x ^ 10 + (-7200 : ℝ) * x ^ 8 + (-302400 : ℝ) * x ^ 6 + (-10886400 : ℝ) * x ^ 4 + (-239500800 : ℝ) * x ^ 2))).add (hasDerivAt_const u ((1 : ℝ) * x ^ 12 + (12 : ℝ) * x ^ 10 + (360 : ℝ) * x ^ 8 + (14400 : ℝ) * x ^ 6 + (604800 : ℝ) * x ^ 4 + (21772800 : ℝ) * x ^ 2 + (479001600 : ℝ))))
      convert h using 1; ring
    have hB : ∀ u, HasDerivAt B (((132 : ℝ) * x ^ 11) * u ^ 10 + ((-540 : ℝ) * x ^ 11 + (-11880 : ℝ) * x ^ 9) * u ^ 8 + ((840 : ℝ) * x ^ 11 + (30240 : ℝ) * x ^ 9 + (665280 : ℝ) * x ^ 7) * u ^ 6 + ((-600 : ℝ) * x ^ 11 + (-25200 : ℝ) * x ^ 9 + (-907200 : ℝ) * x ^ 7 + (-19958400 : ℝ) * x ^ 5) * u ^ 4 + ((180 : ℝ) * x ^ 11 + (7200 : ℝ) * x ^ 9 + (302400 : ℝ) * x ^ 7 + (10886400 : ℝ) * x ^ 5 + (239500800 : ℝ) * x ^ 3) * u ^ 2 + ((-12 : ℝ) * x ^ 11 + (-360 : ℝ) * x ^ 9 + (-14400 : ℝ) * x ^ 7 + (-604800 : ℝ) * x ^ 5 + (-21772800 : ℝ) * x ^ 3 + (-479001600 : ℝ) * x)) u := by
      intro u
      have h := (((((((hasDerivAt_pow 11 u).const_mul ((12 : ℝ) * x ^ 11)).add ((hasDerivAt_pow 9 u).const_mul ((-60 : ℝ) * x ^ 11 + (-1320 : ℝ) * x ^ 9))).add ((hasDerivAt_pow 7 u).const_mul ((120 : ℝ) * x ^ 11 + (4320 : ℝ) * x ^ 9 + (95040 : ℝ) * x ^ 7))).add ((hasDerivAt_pow 5 u).const_mul ((-120 : ℝ) * x ^ 11 + (-5040 : ℝ) * x ^ 9 + (-181440 : ℝ) * x ^ 7 + (-3991680 : ℝ) * x ^ 5))).add ((hasDerivAt_pow 3 u).const_mul ((60 : ℝ) * x ^ 11 + (2400 : ℝ) * x ^ 9 + (100800 : ℝ) * x ^ 7 + (3628800 : ℝ) * x ^ 5 + (79833600 : ℝ) * x ^ 3))).add ((hasDerivAt_id' u).const_mul ((-12 : ℝ) * x ^ 11 + (-360 : ℝ) * x ^ 9 + (-14400 : ℝ) * x ^ 7 + (-604800 : ℝ) * x ^ 5 + (-21772800 : ℝ) * x ^ 3 + (-479001600 : ℝ) * x)))
      convert h using 1; ring
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v => (A v * Real.sin (x * v) + B v * Real.cos (x * v)) / x ^ 13)
          ((1 - u ^ 2) ^ 6 * Real.cos (x * u)) u := by
      intro u _
      have h := hasDerivAt_poly_trig x (hx := hx) 13 A B
        (fun u => ((12 : ℝ) * x ^ 12) * u ^ 11 + ((-60 : ℝ) * x ^ 12 + (-1320 : ℝ) * x ^ 10) * u ^ 9 + ((120 : ℝ) * x ^ 12 + (4320 : ℝ) * x ^ 10 + (95040 : ℝ) * x ^ 8) * u ^ 7 + ((-120 : ℝ) * x ^ 12 + (-5040 : ℝ) * x ^ 10 + (-181440 : ℝ) * x ^ 8 + (-3991680 : ℝ) * x ^ 6) * u ^ 5 + ((60 : ℝ) * x ^ 12 + (2400 : ℝ) * x ^ 10 + (100800 : ℝ) * x ^ 8 + (3628800 : ℝ) * x ^ 6 + (79833600 : ℝ) * x ^ 4) * u ^ 3 + ((-12 : ℝ) * x ^ 12 + (-360 : ℝ) * x ^ 10 + (-14400 : ℝ) * x ^ 8 + (-604800 : ℝ) * x ^ 6 + (-21772800 : ℝ) * x ^ 4 + (-479001600 : ℝ) * x ^ 2) * u) (fun u => ((132 : ℝ) * x ^ 11) * u ^ 10 + ((-540 : ℝ) * x ^ 11 + (-11880 : ℝ) * x ^ 9) * u ^ 8 + ((840 : ℝ) * x ^ 11 + (30240 : ℝ) * x ^ 9 + (665280 : ℝ) * x ^ 7) * u ^ 6 + ((-600 : ℝ) * x ^ 11 + (-25200 : ℝ) * x ^ 9 + (-907200 : ℝ) * x ^ 7 + (-19958400 : ℝ) * x ^ 5) * u ^ 4 + ((180 : ℝ) * x ^ 11 + (7200 : ℝ) * x ^ 9 + (302400 : ℝ) * x ^ 7 + (10886400 : ℝ) * x ^ 5 + (239500800 : ℝ) * x ^ 3) * u ^ 2 + ((-12 : ℝ) * x ^ 11 + (-360 : ℝ) * x ^ 9 + (-14400 : ℝ) * x ^ 7 + (-604800 : ℝ) * x ^ 5 + (-21772800 : ℝ) * x ^ 3 + (-479001600 : ℝ) * x)) hA hB u
      convert h using 1
      dsimp only [A, B]
      field_simp [hx]; ring
    rw [poly_integral_helper hd (by fun_prop), omega15_of_ne_zero hx]
    dsimp only [A, B]
    rw [mul_one, mul_neg_one, Real.sin_neg, Real.cos_neg]
    field_simp [hx]; ring

theorem abs_omega15_le_one (x : ℝ) : |omega15 x| ≤ 1 :=
  (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 3003 / 2048)
    6 omega15_eq_integral
    moment0_15 moment2_15 moment4_15).1 x

theorem omega15_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 30 ≤ omega15 x ∧
      omega15 x ≤ 1 - x ^ 2 / 30 + x ^ 4 / 2040 := by
  have h := (ultraspherical_bounds_of_integral (by norm_num : (0 : ℝ) < 3003 / 2048)
    6 omega15_eq_integral
    moment0_15 moment2_15 moment4_15).2 x
  refine ⟨by linarith, by linarith⟩

theorem continuous_omega15 : Continuous omega15 := by
  refine TruthMines.Core.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := (30 : ℝ)) (b := (2040 : ℝ)) (by norm_num) (by norm_num)
    omega15_zero omega15_quadratic_quartic_bounds ?_
  intro x hx
  have hg : ContinuousAt (fun y : ℝ => ((-135135 * y ^ 6 + 28378350 * y ^ 4 - 638512875 * y ^ 2 + 1404728325) * Real.sin y + (-2837835 * y ^ 5 + 170270100 * y ^ 3 - 1404728325 * y) * Real.cos y) / y ^ 13) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 13 hx)
  have hcongr : (fun y : ℝ => ((-135135 * y ^ 6 + 28378350 * y ^ 4 - 638512875 * y ^ 2 + 1404728325) * Real.sin y + (-2837835 * y ^ 5 + 170270100 * y ^ 3 - 1404728325 * y) * Real.cos y) / y ^ 13) =ᶠ[nhds x] omega15 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (omega15_of_ne_zero hy).symm
  exact hg.congr hcongr

/-! ## Three-Term Spherical Bessel Recurrences, Pointwise Derivatives, and Scale Ladder -/

theorem cos_sub_sinc_eq_omega5 (x : ℝ) :
    Real.cos x - Real.sinc x = -(x ^ 2 / 3) * omega5 x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx, omega5_of_ne_zero hx]
    field_simp [hx]; ring

theorem sinc_sub_omega5_eq_omega7 (x : ℝ) :
    Real.sinc x - omega5 x = -(x ^ 2 / 15) * omega7 x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx, omega5_of_ne_zero hx, omega7_of_ne_zero hx]
    field_simp [hx]; ring

theorem omega5_sub_omega7_eq_omega9 (x : ℝ) :
    omega5 x - omega7 x = -(x ^ 2 / 35) * omega9 x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [omega5_of_ne_zero hx, omega7_of_ne_zero hx, omega9_of_ne_zero hx]
    field_simp [hx]; ring

theorem omega7_sub_omega9_eq_omega11 (x : ℝ) :
    omega7 x - omega9 x = -(x ^ 2 / 63) * omega11 x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [omega7_of_ne_zero hx, omega9_of_ne_zero hx, omega11_of_ne_zero hx]
    field_simp [hx]; ring

theorem omega9_sub_omega11_eq_omega13 (x : ℝ) :
    omega9 x - omega11 x = -(x ^ 2 / 99) * omega13 x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [omega9_of_ne_zero hx, omega11_of_ne_zero hx, omega13_of_ne_zero hx]
    field_simp [hx]; ring

theorem omega11_sub_omega13_eq_omega15 (x : ℝ) :
    omega11 x - omega13 x = -(x ^ 2 / 143) * omega15 x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [omega11_of_ne_zero hx, omega13_of_ne_zero hx, omega15_of_ne_zero hx]
    field_simp [hx]; ring

private theorem hasDerivAt_zero_of_quadratic_quartic {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hfZero : f 0 = 1)
    (hlo : ∀ x : ℝ, 1 - x ^ 2 / a ≤ f x)
    (hhi : ∀ x : ℝ, f x ≤ 1 - x ^ 2 / a + x ^ 4 / b) :
    HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ => |t| / a + |t| ^ 3 / b) ?_ ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, smul_eq_mul, zero_add, hfZero]
    by_cases ht : t = 0
    · subst ht; simp
    · have h1 := hlo t
      have h2 := hhi t
      have h2a : 0 ≤ t ^ 2 / a := div_nonneg (sq_nonneg t) ha.le
      have h4b : 0 ≤ t ^ 4 / b := div_nonneg (by positivity) hb.le
      have habs_sub : |f t - 1| ≤ t ^ 2 / a + t ^ 4 / b := by
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      calc |t⁻¹ * (f t - 1)| = |t|⁻¹ * |f t - 1| := by rw [abs_mul, abs_inv]
        _ ≤ |t|⁻¹ * (t ^ 2 / a + t ^ 4 / b) :=
            mul_le_mul_of_nonneg_left habs_sub (inv_nonneg.mpr (abs_nonneg t))
        _ = |t| / a + |t| ^ 3 / b := by
            have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht
            have h2_eq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
            have h4_eq : t ^ 4 = |t| ^ 4 := by
              calc t ^ 4 = (t ^ 2) ^ 2 := by ring
                _ = (|t| ^ 2) ^ 2 := by rw [h2_eq]
                _ = |t| ^ 4 := by ring
            rw [h2_eq, h4_eq]
            field_simp [ht_abs, ha.ne', hb.ne']
  · have hcont : Continuous (fun t : ℝ => |t| / a + |t| ^ 3 / b) := by fun_prop
    have hlim := hcont.tendsto 0
    have hz : (|0| / a + |0| ^ 3 / b : ℝ) = 0 := by simp
    rw [hz] at hlim
    exact hlim.mono_left inf_le_left

theorem hasDerivAt_sinc_all (x : ℝ) :
    HasDerivAt Real.sinc (-(x / 3) * omega5 x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_div, neg_zero, zero_mul]
    have hqq : ∀ t : ℝ, 1 - t ^ 2 / 6 ≤ Real.sinc t ∧ Real.sinc t ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 := by
      intro t
      rw [sinc_eq_integral t]
      have hlo : (∫ u in (-1 : ℝ)..1, (1 - (t ^ 2 / 2) * u ^ 2)) ≤
          ∫ u in (-1 : ℝ)..1, Real.cos (t * u) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
        intro u _
        linarith [one_sub_sq_div_two_le_cos (t * u),
          show 1 - (t * u) ^ 2 / 2 = 1 - (t ^ 2 / 2) * u ^ 2 by ring]
      have hhi : (∫ u in (-1 : ℝ)..1, Real.cos (t * u)) ≤
          ∫ u in (-1 : ℝ)..1, ((1 - (t ^ 2 / 2) * u ^ 2) + (t ^ 4 / 24) * u ^ 4) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
        intro u _
        linarith [cos_le_one_sub_sq_add_pow_four (t * u),
          show 1 - (t * u) ^ 2 / 2 + (t * u) ^ 4 / 24 =
            (1 - (t ^ 2 / 2) * u ^ 2) + (t ^ 4 / 24) * u ^ 4 by ring]
      have hi0 : (∫ u in (-1 : ℝ)..1, (1 : ℝ)) = 2 := by simp; norm_num
      have hi2 : (∫ u in (-1 : ℝ)..1, u ^ 2) = 2 / 3 := by
        have h := even_pow_integral 1; norm_num at h ⊢; exact h
      have hi4 : (∫ u in (-1 : ℝ)..1, u ^ 4) = 2 / 5 := by
        have h := even_pow_integral 2; norm_num at h ⊢; exact h
      rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, hi0, hi2] at hlo
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hi0, hi2, hi4] at hhi
      exact ⟨by linarith, by linarith⟩
    exact hasDerivAt_zero_of_quadratic_quartic (by norm_num) (by norm_num)
      Real.sinc_zero (fun t => (hqq t).1) (fun t => (hqq t).2)
  · have hg : HasDerivAt (fun y : ℝ => Real.sin y / y)
        ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx
    have hcongr : Real.sinc =ᶠ[nhds x] fun y : ℝ => Real.sin y / y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact Real.sinc_of_ne_zero hy
    refine (hg.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [omega5_of_ne_zero hx]
    field_simp [hx]; ring

theorem hasDerivAt_omega5_all (x : ℝ) :
    HasDerivAt omega5 (-(x / 5) * omega7 x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_div, neg_zero, zero_mul]
    exact hasDerivAt_zero_of_quadratic_quartic (by norm_num) (by norm_num)
      omega5_zero
      (fun t => (omega5_quadratic_quartic_bounds t).1)
      (fun t => (omega5_quadratic_quartic_bounds t).2)
  · have hg := (((hasDerivAt_const x (3 : ℝ)).mul (Real.hasDerivAt_sin x)).sub (((hasDerivAt_id' x).const_mul (3 : ℝ)).mul (Real.hasDerivAt_cos x))).div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx)
    have hcongr : omega5 =ᶠ[nhds x] fun y : ℝ => (3 * Real.sin y - 3 * y * Real.cos y) / y ^ 3 := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact omega5_of_ne_zero hy
    refine (hg.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [omega7_of_ne_zero hx]
    simp only [Pi.sub_apply, Pi.mul_apply]
    push_cast
    field_simp [hx]; ring

theorem hasDerivAt_omega7_all (x : ℝ) :
    HasDerivAt omega7 (-(x / 7) * omega9 x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_div, neg_zero, zero_mul]
    exact hasDerivAt_zero_of_quadratic_quartic (by norm_num) (by norm_num)
      omega7_zero
      (fun t => (omega7_quadratic_quartic_bounds t).1)
      (fun t => (omega7_quadratic_quartic_bounds t).2)
  · have hg := (((((hasDerivAt_const x (45 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (15 : ℝ))).mul (Real.hasDerivAt_sin x)).sub (((hasDerivAt_id' x).const_mul (45 : ℝ)).mul (Real.hasDerivAt_cos x)))).div (hasDerivAt_pow 5 x) (pow_ne_zero 5 hx)
    have hcongr : omega7 =ᶠ[nhds x] fun y : ℝ => ((45 - 15 * y ^ 2) * Real.sin y - 45 * y * Real.cos y) / y ^ 5 := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact omega7_of_ne_zero hy
    refine (hg.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [omega9_of_ne_zero hx]
    simp only [Pi.sub_apply, Pi.mul_apply]
    push_cast
    field_simp [hx]; ring

theorem hasDerivAt_omega9_all (x : ℝ) :
    HasDerivAt omega9 (-(x / 9) * omega11 x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_div, neg_zero, zero_mul]
    exact hasDerivAt_zero_of_quadratic_quartic (by norm_num) (by norm_num)
      omega9_zero
      (fun t => (omega9_quadratic_quartic_bounds t).1)
      (fun t => (omega9_quadratic_quartic_bounds t).2)
  · have hg := (((((hasDerivAt_const x (1575 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (630 : ℝ))).mul (Real.hasDerivAt_sin x)).add ((((hasDerivAt_pow 3 x).const_mul (105 : ℝ)).sub ((hasDerivAt_id' x).const_mul (1575 : ℝ))).mul (Real.hasDerivAt_cos x)))).div (hasDerivAt_pow 7 x) (pow_ne_zero 7 hx)
    have hcongr : omega9 =ᶠ[nhds x] fun y : ℝ => ((1575 - 630 * y ^ 2) * Real.sin y + (105 * y ^ 3 - 1575 * y) * Real.cos y) / y ^ 7 := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact omega9_of_ne_zero hy
    refine (hg.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [omega11_of_ne_zero hx]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    push_cast
    field_simp [hx]; ring

theorem hasDerivAt_omega11_all (x : ℝ) :
    HasDerivAt omega11 (-(x / 11) * omega13 x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_div, neg_zero, zero_mul]
    exact hasDerivAt_zero_of_quadratic_quartic (by norm_num) (by norm_num)
      omega11_zero
      (fun t => (omega11_quadratic_quartic_bounds t).1)
      (fun t => (omega11_quadratic_quartic_bounds t).2)
  · have hg := (((((((hasDerivAt_pow 4 x).const_mul (945 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (42525 : ℝ))).add (hasDerivAt_const x (99225 : ℝ))).mul (Real.hasDerivAt_sin x)).add ((((hasDerivAt_pow 3 x).const_mul (9450 : ℝ)).sub ((hasDerivAt_id' x).const_mul (99225 : ℝ))).mul (Real.hasDerivAt_cos x)))).div (hasDerivAt_pow 9 x) (pow_ne_zero 9 hx)
    have hcongr : omega11 =ᶠ[nhds x] fun y : ℝ => ((945 * y ^ 4 - 42525 * y ^ 2 + 99225) * Real.sin y + (9450 * y ^ 3 - 99225 * y) * Real.cos y) / y ^ 9 := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact omega11_of_ne_zero hy
    refine (hg.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [omega13_of_ne_zero hx]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    push_cast
    field_simp [hx]; ring

theorem hasDerivAt_omega13_all (x : ℝ) :
    HasDerivAt omega13 (-(x / 13) * omega15 x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_div, neg_zero, zero_mul]
    exact hasDerivAt_zero_of_quadratic_quartic (by norm_num) (by norm_num)
      omega13_zero
      (fun t => (omega13_quadratic_quartic_bounds t).1)
      (fun t => (omega13_quadratic_quartic_bounds t).2)
  · have hg := (((((((hasDerivAt_pow 4 x).const_mul (155925 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (4365900 : ℝ))).add (hasDerivAt_const x (9823275 : ℝ))).mul (Real.hasDerivAt_sin x)).add ((((((hasDerivAt_pow 5 x).const_mul (-10395 : ℝ)).add ((hasDerivAt_pow 3 x).const_mul (1091475 : ℝ))).sub ((hasDerivAt_id' x).const_mul (9823275 : ℝ)))).mul (Real.hasDerivAt_cos x)))).div (hasDerivAt_pow 11 x) (pow_ne_zero 11 hx)
    have hcongr : omega13 =ᶠ[nhds x] fun y : ℝ => ((155925 * y ^ 4 - 4365900 * y ^ 2 + 9823275) * Real.sin y + (-10395 * y ^ 5 + 1091475 * y ^ 3 - 9823275 * y) * Real.cos y) / y ^ 11 := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact omega13_of_ne_zero hy
    refine (hg.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [omega15_of_ne_zero hx]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    push_cast
    field_simp [hx]; ring

theorem hasDerivAt_sinc_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => Real.sinc (r * t))
      ((1 : ℝ) * (Real.cos (ρ * t) - Real.sinc (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun r : ℝ => r * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_sinc_all (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  rw [cos_sub_sinc_eq_omega5 (ρ * t)]
  field_simp [hρ]

theorem hasDerivAt_omega5_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => omega5 (r * t))
      ((3 : ℝ) * (Real.sinc (ρ * t) - omega5 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun r : ℝ => r * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega5_all (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  rw [sinc_sub_omega5_eq_omega7 (ρ * t)]
  field_simp [hρ]; ring

theorem hasDerivAt_omega7_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => omega7 (r * t))
      ((5 : ℝ) * (omega5 (ρ * t) - omega7 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun r : ℝ => r * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega7_all (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  rw [omega5_sub_omega7_eq_omega9 (ρ * t)]
  field_simp [hρ]; ring

theorem hasDerivAt_omega9_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => omega9 (r * t))
      ((7 : ℝ) * (omega7 (ρ * t) - omega9 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun r : ℝ => r * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega9_all (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  rw [omega7_sub_omega9_eq_omega11 (ρ * t)]
  field_simp [hρ]; ring

theorem hasDerivAt_omega11_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => omega11 (r * t))
      ((9 : ℝ) * (omega9 (ρ * t) - omega11 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun r : ℝ => r * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega11_all (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  rw [omega9_sub_omega11_eq_omega13 (ρ * t)]
  field_simp [hρ]; ring

theorem hasDerivAt_omega13_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => omega13 (r * t))
      ((11 : ℝ) * (omega11 (ρ * t) - omega13 (ρ * t)) / ρ) ρ := by
  have hlin : HasDerivAt (fun r : ℝ => r * t) t ρ := by
    simpa using (hasDerivAt_id' ρ).mul_const t
  have hcomp := (hasDerivAt_omega13_all (ρ * t)).comp ρ hlin
  refine hcomp.congr_deriv ?_
  rw [omega11_sub_omega13_eq_omega15 (ρ * t)]
  field_simp [hρ]; ring

end

end TruthMines.UnitDistanceDensity13D

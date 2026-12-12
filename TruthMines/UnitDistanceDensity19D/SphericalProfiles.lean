import TruthMines.Core.SphericalRotationalAverage
import TruthMines.Core.BesselIntervalSoundness

/-!
# Odd-Dimensional Spherical Bessel Profiles `Ω₃, Ω₅, Ω₇, Ω₉, Ω₁₁, Ω₁₃, Ω₁₅, Ω₁₇, Ω₁₉`

Analytic identities and quantitative bounds for the 19D spherical Bessel ladder:

1. Exact closed-form `(sin x, cos x)` representations for `sphericalOmega d x` (`x ≠ 0`,
   `d ∈ {3, 5, 7, 9, 11, 13, 15, 17, 19}`) derived algebraically from `sphericalOmega_three`,
   `mul_sphericalOmega_add_two`, and `sq_mul_sphericalOmega_add_two`.
2. Near-origin quadratic deviation `|Ω_d(x) - 1| ≤ x² / (2d)` (`d ≥ 2`), monotone polynomial
   tail envelopes `|Ω_d(x)|` (`x > 0`), curvature bounds `|Ω_d''(x)| ≤ |Ω_d(x)| + |Ω_{d+2}(x)|`,
   and large-argument (`x ≥ 11`) trigonometric sensitivity bounds `≤ 1 / 10`.
3. Exact 30-term even/odd Horner decomposition
   `sphericalOmegaSeries d 30 y = realPosHorner (z²) (omEvenDens d) - (z / d) * realPosHorner (z²) (omOddDens d)`
   (`z = y² / 2`) and truncation remainder `|Ω_d(y) - sphericalOmegaSeries d 30 y| ≤ 2⁻⁶⁰` on `|y| ≤ 11`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity19D

noncomputable section

open TruthMines.Core.SphericalRotationalAverage
open TruthMines.Core.BesselIntervalSoundness

/-! ## Section 1: Closed-Form Trigonometric Identities (`d = 3, …, 19`) -/

theorem sphericalOmega_3_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 3 x = Real.sin x / x := by
  simp [sphericalOmega_three, hx]

theorem mul_sphericalOmegaDeriv_3 (x : ℝ) :
    x * sphericalOmegaDeriv 3 x = Real.cos x - sphericalOmega 3 x := by
  by_cases hx : x = 0
  · subst hx
    simp [sphericalOmega_zero]
  · have h_ev : (fun u : ℝ => Real.sin u / u) =ᶠ[nhds x] sphericalOmega 3 := by
      filter_upwards [eventually_ne_nhds hx] with u hu
      exact (sphericalOmega_3_eq hu).symm
    have hd_quot : HasDerivAt (fun u : ℝ => Real.sin u / u)
        ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx
    have hd_eq : sphericalOmegaDeriv 3 x = (Real.cos x * x - Real.sin x * 1) / x ^ 2 :=
      (hasDerivAt_sphericalOmega 3 x).unique (hd_quot.congr_of_eventuallyEq h_ev.symm)
    rw [hd_eq, sphericalOmega_3_eq hx]
    field_simp [hx]

theorem sphericalOmega_5_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 5 x = 3 * (Real.sin x - x * Real.cos x) / x ^ 3 := by
  have h1 := mul_sphericalOmega_add_two (d := 3) (by omega) x
  have h2 := mul_sphericalOmegaDeriv_3 x
  have hsq : x ^ 2 * sphericalOmega 5 x = 3 * (sphericalOmega 3 x - Real.cos x) := by
    calc x ^ 2 * sphericalOmega 5 x
      _ = x * (x * sphericalOmega 5 x) := by ring
      _ = x * (-(3 : ℝ) * sphericalOmegaDeriv 3 x) := by rw [h1]; norm_num
      _ = -(3 : ℝ) * (x * sphericalOmegaDeriv 3 x) := by ring
      _ = 3 * (sphericalOmega 3 x - Real.cos x) := by rw [h2]; ring
  rw [sphericalOmega_3_eq hx] at hsq
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hsq]
  field_simp [hx]

theorem sphericalOmega_7_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 7 x =
      15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 5 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 5) (by omega) x
  rw [sphericalOmega_5_eq hx, sphericalOmega_3_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

theorem sphericalOmega_9_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 9 x =
      105 * ((15 - 6 * x ^ 2) * Real.sin x - x * (15 - x ^ 2) * Real.cos x) / x ^ 7 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 7) (by omega) x
  rw [sphericalOmega_7_eq hx, sphericalOmega_5_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

theorem sphericalOmega_11_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 11 x =
      945 * ((105 - 45 * x ^ 2 + x ^ 4) * Real.sin x -
        x * (105 - 10 * x ^ 2) * Real.cos x) / x ^ 9 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 9) (by omega) x
  rw [sphericalOmega_9_eq hx, sphericalOmega_7_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

theorem sphericalOmega_13_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 13 x =
      10395 * ((945 - 420 * x ^ 2 + 15 * x ^ 4) * Real.sin x -
        x * (945 - 105 * x ^ 2 + x ^ 4) * Real.cos x) / x ^ 11 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 11) (by omega) x
  rw [sphericalOmega_11_eq hx, sphericalOmega_9_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

theorem sphericalOmega_15_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 15 x =
      135135 * ((10395 - 4725 * x ^ 2 + 210 * x ^ 4 - x ^ 6) * Real.sin x -
        x * (10395 - 1260 * x ^ 2 + 21 * x ^ 4) * Real.cos x) / x ^ 13 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 13) (by omega) x
  rw [sphericalOmega_13_eq hx, sphericalOmega_11_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

theorem sphericalOmega_17_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 17 x =
      2027025 * ((135135 - 62370 * x ^ 2 + 3150 * x ^ 4 - 28 * x ^ 6) * Real.sin x -
        x * (135135 - 17325 * x ^ 2 + 378 * x ^ 4 - x ^ 6) * Real.cos x) / x ^ 15 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 15) (by omega) x
  rw [sphericalOmega_15_eq hx, sphericalOmega_13_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

theorem sphericalOmega_19_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 19 x =
      34459425 * ((2027025 - 945945 * x ^ 2 + 51975 * x ^ 4 - 630 * x ^ 6 + x ^ 8) * Real.sin x -
        x * (2027025 - 270270 * x ^ 2 + 6930 * x ^ 4 - 36 * x ^ 6) * Real.cos x) / x ^ 17 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 17) (by omega) x
  rw [sphericalOmega_17_eq hx, sphericalOmega_15_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

/-! ## Section 2: Near-Origin, Tail, Curvature, and Large-Argument Sensitivity Bounds -/

theorem abs_sphericalOmega_sub_one_le {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    |sphericalOmega d x - 1| ≤ x ^ 2 / (2 * (d : ℝ)) := by
  have h := abs_sphericalOmega_sub_series_le hd 1 x
  have hs : sphericalOmegaSeries d 1 x = 1 := by
    simp [sphericalOmegaSeries, sphericalOmegaCoeff]
  have hc : sphericalOmegaCoeff d 1 = 1 / (2 * (d : ℝ)) := by
    simp [sphericalOmegaCoeff]
  rw [hs, hc] at h
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h

theorem abs_sphericalOmegaDeriv2_le_sum {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    |sphericalOmegaDeriv2 d x| ≤ |sphericalOmega d x| + |sphericalOmega (d + 2) x| := by
  rw [sphericalOmegaDeriv2_eq hd x]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hfrac_nn : 0 ≤ ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by positivity
  have hfrac_le : ((d - 1 : ℕ) : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]
    exact_mod_cast Nat.sub_le d 1
  calc |-sphericalOmega d x + (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * sphericalOmega (d + 2) x|
    _ ≤ |-sphericalOmega d x| +
          |(((d - 1 : ℕ) : ℝ) / (d : ℝ)) * sphericalOmega (d + 2) x| := abs_add_le _ _
    _ = |sphericalOmega d x| +
          (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * |sphericalOmega (d + 2) x| := by
        rw [abs_neg, abs_mul, abs_of_nonneg hfrac_nn]
    _ ≤ |sphericalOmega d x| + 1 * |sphericalOmega (d + 2) x| := by
        gcongr
    _ = |sphericalOmega d x| + |sphericalOmega (d + 2) x| := by rw [one_mul]

theorem abs_sphericalOmega_21_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 21 x| ≤
      323 * (|sphericalOmega 19 x| + |sphericalOmega 17 x|) / x ^ 2 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 19) (by omega) x
  norm_num at hrec
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have heq : sphericalOmega 21 x =
      323 * (sphericalOmega 19 x - sphericalOmega 17 x) / x ^ 2 := by
    rw [eq_div_iff hx2.ne']
    linarith
  rw [heq, abs_div, abs_of_pos hx2, abs_mul, show |(323 : ℝ)| = 323 by norm_num]
  gcongr
  exact abs_sub _ _

private theorem abs_lin_sin_cos_le {A B x : ℝ} :
    |A * Real.sin x - B * Real.cos x| ≤ |A| + |B| := by
  calc |A * Real.sin x - B * Real.cos x|
    _ ≤ |A * Real.sin x| + |B * Real.cos x| := abs_sub _ _
    _ = |A| * |Real.sin x| + |B| * |Real.cos x| := by rw [abs_mul, abs_mul]
    _ ≤ |A| * 1 + |B| * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (abs_nonneg A))
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg B))
    _ = |A| + |B| := by ring

theorem abs_sphericalOmega_3_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 3 x| ≤ 1 / x := by
  rw [sphericalOmega_3_eq hx.ne', abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hx.le

theorem abs_sphericalOmega_5_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 5 x| ≤ 3 * (x + 1) / x ^ 3 := by
  rw [sphericalOmega_5_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 3), abs_mul,
    show |(3 : ℝ)| = 3 by norm_num]
  gcongr
  have h1 : |1 * Real.sin x - x * Real.cos x| ≤ |1| + |x| := abs_lin_sin_cos_le
  rw [one_mul, abs_one, abs_of_pos hx] at h1
  linarith

theorem abs_sphericalOmega_7_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 7 x| ≤ 15 * (x ^ 2 + 3 * x + 3) / x ^ 5 := by
  rw [sphericalOmega_7_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 5), abs_mul,
    show |(15 : ℝ)| = 15 by norm_num]
  gcongr
  have h1 : |(3 - x ^ 2) * Real.sin x - (3 * x) * Real.cos x| ≤ |3 - x ^ 2| + |3 * x| := by
    simpa [mul_assoc] using (abs_lin_sin_cos_le (A := 3 - x ^ 2) (B := 3 * x) (x := x))
  have h2 : |3 - x ^ 2| ≤ 3 + x ^ 2 := by
    calc |3 - x ^ 2| ≤ |(3 : ℝ)| + |x ^ 2| := abs_sub _ _
      _ = 3 + x ^ 2 := by norm_num [abs_of_nonneg (sq_nonneg x)]
  have h3 : |3 * x| = 3 * x := abs_of_pos (by positivity)
  linarith

theorem abs_sphericalOmega_9_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 9 x| ≤ 105 * (x ^ 3 + 6 * x ^ 2 + 15 * x + 15) / x ^ 7 := by
  rw [sphericalOmega_9_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 7), abs_mul,
    show |(105 : ℝ)| = 105 by norm_num]
  gcongr
  have h1 := abs_lin_sin_cos_le (A := 15 - 6 * x ^ 2) (B := x * (15 - x ^ 2)) (x := x)
  have h2 : |15 - 6 * x ^ 2| ≤ 15 + 6 * x ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have h3 : |x * (15 - x ^ 2)| ≤ 15 * x + x ^ 3 := by
    rw [abs_mul, abs_of_pos hx]
    have h4 : |15 - x ^ 2| ≤ 15 + x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    nlinarith
  linarith

theorem abs_sphericalOmega_11_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 11 x| ≤
      945 * (x ^ 4 + 10 * x ^ 3 + 45 * x ^ 2 + 105 * x + 105) / x ^ 9 := by
  rw [sphericalOmega_11_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 9), abs_mul,
    show |(945 : ℝ)| = 945 by norm_num]
  gcongr
  have h1 := abs_lin_sin_cos_le (A := 105 - 45 * x ^ 2 + x ^ 4)
    (B := x * (105 - 10 * x ^ 2)) (x := x)
  have h2 : |105 - 45 * x ^ 2 + x ^ 4| ≤ 105 + 45 * x ^ 2 + x ^ 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have h3 : |x * (105 - 10 * x ^ 2)| ≤ 105 * x + 10 * x ^ 3 := by
    rw [abs_mul, abs_of_pos hx]
    have h4 : |105 - 10 * x ^ 2| ≤ 105 + 10 * x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    nlinarith
  linarith

theorem abs_sphericalOmega_13_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 13 x| ≤
      10395 * (x ^ 5 + 15 * x ^ 4 + 105 * x ^ 3 + 420 * x ^ 2 + 945 * x + 945) / x ^ 11 := by
  rw [sphericalOmega_13_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 11), abs_mul,
    show |(10395 : ℝ)| = 10395 by norm_num]
  gcongr
  have h1 := abs_lin_sin_cos_le (A := 945 - 420 * x ^ 2 + 15 * x ^ 4)
    (B := x * (945 - 105 * x ^ 2 + x ^ 4)) (x := x)
  have h2 : |945 - 420 * x ^ 2 + 15 * x ^ 4| ≤ 945 + 420 * x ^ 2 + 15 * x ^ 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have h3 : |x * (945 - 105 * x ^ 2 + x ^ 4)| ≤ 945 * x + 105 * x ^ 3 + x ^ 5 := by
    rw [abs_mul, abs_of_pos hx]
    have h4 : |945 - 105 * x ^ 2 + x ^ 4| ≤ 945 + 105 * x ^ 2 + x ^ 4 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    nlinarith
  linarith

theorem abs_sphericalOmega_15_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 15 x| ≤
      135135 * (x ^ 6 + 21 * x ^ 5 + 210 * x ^ 4 + 1260 * x ^ 3 +
        4725 * x ^ 2 + 10395 * x + 10395) / x ^ 13 := by
  rw [sphericalOmega_15_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 13), abs_mul,
    show |(135135 : ℝ)| = 135135 by norm_num]
  gcongr
  have h1 := abs_lin_sin_cos_le
    (A := 10395 - 4725 * x ^ 2 + 210 * x ^ 4 - x ^ 6)
    (B := x * (10395 - 1260 * x ^ 2 + 21 * x ^ 4)) (x := x)
  have hx6 : 0 ≤ x ^ 6 := Even.pow_nonneg (by decide) x
  have h2 : |10395 - 4725 * x ^ 2 + 210 * x ^ 4 - x ^ 6| ≤
      10395 + 4725 * x ^ 2 + 210 * x ^ 4 + x ^ 6 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), hx6]
  have h3 : |x * (10395 - 1260 * x ^ 2 + 21 * x ^ 4)| ≤
      10395 * x + 1260 * x ^ 3 + 21 * x ^ 5 := by
    rw [abs_mul, abs_of_pos hx]
    have h4 : |10395 - 1260 * x ^ 2 + 21 * x ^ 4| ≤ 10395 + 1260 * x ^ 2 + 21 * x ^ 4 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    nlinarith
  linarith

theorem abs_sphericalOmega_17_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 17 x| ≤
      2027025 * (x ^ 7 + 28 * x ^ 6 + 378 * x ^ 5 + 3150 * x ^ 4 +
        17325 * x ^ 3 + 62370 * x ^ 2 + 135135 * x + 135135) / x ^ 15 := by
  rw [sphericalOmega_17_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 15), abs_mul,
    show |(2027025 : ℝ)| = 2027025 by norm_num]
  gcongr
  have h1 := abs_lin_sin_cos_le
    (A := 135135 - 62370 * x ^ 2 + 3150 * x ^ 4 - 28 * x ^ 6)
    (B := x * (135135 - 17325 * x ^ 2 + 378 * x ^ 4 - x ^ 6)) (x := x)
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx4 : 0 ≤ x ^ 4 := Even.pow_nonneg (by decide) x
  have hx6 : 0 ≤ x ^ 6 := Even.pow_nonneg (by decide) x
  have h2 : |135135 - 62370 * x ^ 2 + 3150 * x ^ 4 - 28 * x ^ 6| ≤
      135135 + 62370 * x ^ 2 + 3150 * x ^ 4 + 28 * x ^ 6 := by
    rw [abs_le]; constructor <;> linarith
  have h3 : |x * (135135 - 17325 * x ^ 2 + 378 * x ^ 4 - x ^ 6)| ≤
      135135 * x + 17325 * x ^ 3 + 378 * x ^ 5 + x ^ 7 := by
    rw [abs_mul, abs_of_pos hx]
    have h4 : |135135 - 17325 * x ^ 2 + 378 * x ^ 4 - x ^ 6| ≤
        135135 + 17325 * x ^ 2 + 378 * x ^ 4 + x ^ 6 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith
  linarith

theorem abs_sphericalOmega_19_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 19 x| ≤
      34459425 * (x ^ 8 + 36 * x ^ 7 + 630 * x ^ 6 + 6930 * x ^ 5 + 51975 * x ^ 4 +
        270270 * x ^ 3 + 945945 * x ^ 2 + 2027025 * x + 2027025) / x ^ 17 := by
  rw [sphericalOmega_19_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 17), abs_mul,
    show |(34459425 : ℝ)| = 34459425 by norm_num]
  gcongr
  have h1 := abs_lin_sin_cos_le
    (A := 2027025 - 945945 * x ^ 2 + 51975 * x ^ 4 - 630 * x ^ 6 + x ^ 8)
    (B := x * (2027025 - 270270 * x ^ 2 + 6930 * x ^ 4 - 36 * x ^ 6)) (x := x)
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx4 : 0 ≤ x ^ 4 := Even.pow_nonneg (by decide) x
  have hx6 : 0 ≤ x ^ 6 := Even.pow_nonneg (by decide) x
  have hx8 : 0 ≤ x ^ 8 := Even.pow_nonneg (by decide) x
  have h2 : |2027025 - 945945 * x ^ 2 + 51975 * x ^ 4 - 630 * x ^ 6 + x ^ 8| ≤
      2027025 + 945945 * x ^ 2 + 51975 * x ^ 4 + 630 * x ^ 6 + x ^ 8 := by
    rw [abs_le]; constructor <;> linarith
  have h3 : |x * (2027025 - 270270 * x ^ 2 + 6930 * x ^ 4 - 36 * x ^ 6)| ≤
      2027025 * x + 270270 * x ^ 3 + 6930 * x ^ 5 + 36 * x ^ 7 := by
    rw [abs_mul, abs_of_pos hx]
    have h4 : |2027025 - 270270 * x ^ 2 + 6930 * x ^ 4 - 36 * x ^ 6| ≤
        2027025 + 270270 * x ^ 2 + 6930 * x ^ 4 + 36 * x ^ 6 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith
  linarith

/-! ### Large-Argument (`11 * dy ≤ n`) Homogenized Sensitivity Envelopes -/

theorem homog_omega_3_sens_le {n dy : ℝ} (hdy : 0 < dy) (h11 : 11 * dy ≤ n) :
    dy / n ≤ 1 / 10 := by
  have hn : 0 < n := by linarith
  rw [div_le_div_iff₀ hn (by norm_num)]
  linarith

theorem homog_omega_5_sens_le {n dy : ℝ} (hdy : 0 < dy) (h11 : 11 * dy ≤ n) :
    3 * dy ^ 2 * (dy + n) / n ^ 3 ≤ 1 / 10 := by
  have hn : 0 < n := by linarith
  let t : ℝ := n - 11 * dy
  have ht : 0 ≤ t := sub_nonneg.mpr h11
  have hneq : n = 11 * dy + t := by dsimp [t]; ring
  rw [div_le_div_iff₀ (pow_pos hn 3) (by norm_num)]
  suffices h : 0 ≤ n ^ 3 - 10 * (3 * dy ^ 2 * (dy + n)) by linarith
  have hid : n ^ 3 - 10 * (3 * dy ^ 2 * (dy + n)) =
      971 * dy ^ 3 + 333 * dy ^ 2 * t + 33 * dy * t ^ 2 + t ^ 3 := by
    rw [hneq]; ring
  rw [hid]; positivity

theorem homog_omega_7_sens_le {n dy : ℝ} (hdy : 0 < dy) (h11 : 11 * dy ≤ n) :
    15 * dy ^ 2 * (dy * |3 * dy ^ 2 - n ^ 2| + 3 * n * dy ^ 2) / n ^ 5 ≤ 1 / 10 := by
  have hn : 0 < n := by linarith
  let t : ℝ := n - 11 * dy
  have ht : 0 ≤ t := sub_nonneg.mpr h11
  have hneq : n = 11 * dy + t := by dsimp [t]; ring
  have habs : |3 * dy ^ 2 - n ^ 2| ≤ 3 * dy ^ 2 + n ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg dy, sq_nonneg n]
  calc 15 * dy ^ 2 * (dy * |3 * dy ^ 2 - n ^ 2| + 3 * n * dy ^ 2) / n ^ 5
    _ ≤ 15 * dy ^ 2 * (dy * (3 * dy ^ 2 + n ^ 2) + 3 * n * dy ^ 2) / n ^ 5 := by gcongr
    _ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (pow_pos hn 5) (by norm_num)]
        suffices h : 0 ≤ n ^ 5 - 10 * (15 * dy ^ 2 * (dy * (3 * dy ^ 2 + n ^ 2) + 3 * n * dy ^ 2)) by
          linarith
        have hid : n ^ 5 - 10 * (15 * dy ^ 2 * (dy * (3 * dy ^ 2 + n ^ 2) + 3 * n * dy ^ 2)) =
            137501 * dy ^ 5 + 69455 * dy ^ 4 * t + 13160 * dy ^ 3 * t ^ 2 +
              1210 * dy ^ 2 * t ^ 3 + 55 * dy * t ^ 4 + t ^ 5 := by
          rw [hneq]; ring
        rw [hid]; positivity

theorem homog_omega_9_sens_le {n dy : ℝ} (hdy : 0 < dy) (h11 : 11 * dy ≤ n) :
    105 * dy ^ 4 * (dy * |15 * dy ^ 2 - 6 * n ^ 2| + n * |15 * dy ^ 2 - n ^ 2|) / n ^ 7 ≤
      1 / 10 := by
  have hn : 0 < n := by linarith
  let t : ℝ := n - 11 * dy
  have ht : 0 ≤ t := sub_nonneg.mpr h11
  have hneq : n = 11 * dy + t := by dsimp [t]; ring
  have ha : |15 * dy ^ 2 - 6 * n ^ 2| ≤ 15 * dy ^ 2 + 6 * n ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg dy, sq_nonneg n]
  have hb : |15 * dy ^ 2 - n ^ 2| ≤ 15 * dy ^ 2 + n ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg dy, sq_nonneg n]
  calc 105 * dy ^ 4 * (dy * |15 * dy ^ 2 - 6 * n ^ 2| + n * |15 * dy ^ 2 - n ^ 2|) / n ^ 7
    _ ≤ 105 * dy ^ 4 * (dy * (15 * dy ^ 2 + 6 * n ^ 2) + n * (15 * dy ^ 2 + n ^ 2)) / n ^ 7 := by
        gcongr
    _ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (pow_pos hn 7) (by norm_num)]
        suffices h : 0 ≤ n ^ 7 -
            10 * (105 * dy ^ 4 * (dy * (15 * dy ^ 2 + 6 * n ^ 2) + n * (15 * dy ^ 2 + n ^ 2))) by
          linarith
        have hid : n ^ 7 -
            10 * (105 * dy ^ 4 * (dy * (15 * dy ^ 2 + 6 * n ^ 2) + n * (15 * dy ^ 2 + n ^ 2))) =
            17138321 * dy ^ 7 + 11865427 * dy ^ 6 * t + 3341121 * dy ^ 5 * t ^ 2 +
              511385 * dy ^ 4 * t ^ 3 + 46585 * dy ^ 3 * t ^ 4 + 2541 * dy ^ 2 * t ^ 5 +
              77 * dy * t ^ 6 + t ^ 7 := by
          rw [hneq]; ring
        rw [hid]; positivity

theorem homog_omega_11_sens_le {n dy : ℝ} (hdy : 0 < dy) (h11 : 11 * dy ≤ n) :
    945 * dy ^ 5 * (|105 * dy ^ 4 + n ^ 4 - 45 * n ^ 2 * dy ^ 2| +
      n * dy * |105 * dy ^ 2 - 10 * n ^ 2|) / n ^ 9 ≤ 1 / 10 := by
  have hn : 0 < n := by linarith
  let t : ℝ := n - 11 * dy
  have ht : 0 ≤ t := sub_nonneg.mpr h11
  have hneq : n = 11 * dy + t := by dsimp [t]; ring
  have ha : |105 * dy ^ 4 + n ^ 4 - 45 * n ^ 2 * dy ^ 2| ≤
      105 * dy ^ 4 + n ^ 4 + 45 * n ^ 2 * dy ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (dy ^ 2), sq_nonneg (n ^ 2), sq_nonneg (n * dy)]
  have hb : |105 * dy ^ 2 - 10 * n ^ 2| ≤ 105 * dy ^ 2 + 10 * n ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg dy, sq_nonneg n]
  calc 945 * dy ^ 5 * (|105 * dy ^ 4 + n ^ 4 - 45 * n ^ 2 * dy ^ 2| +
          n * dy * |105 * dy ^ 2 - 10 * n ^ 2|) / n ^ 9
    _ ≤ 945 * dy ^ 5 * ((105 * dy ^ 4 + n ^ 4 + 45 * n ^ 2 * dy ^ 2) +
          n * dy * (105 * dy ^ 2 + 10 * n ^ 2)) / n ^ 9 := by gcongr
    _ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (pow_pos hn 9) (by norm_num)]
        suffices h : 0 ≤ n ^ 9 -
            10 * (945 * dy ^ 5 * ((105 * dy ^ 4 + n ^ 4 + 45 * n ^ 2 * dy ^ 2) +
              n * dy * (105 * dy ^ 2 + 10 * n ^ 2))) by linarith
        have hid : n ^ 9 -
            10 * (945 * dy ^ 5 * ((105 * dy ^ 4 + n ^ 4 + 45 * n ^ 2 * dy ^ 2) +
              n * dy * (105 * dy ^ 2 + 10 * n ^ 2))) =
            2030448491 * dy ^ 9 + 1834266879 * dy ^ 8 * t + 691133706 * dy ^ 7 * t ^ 2 +
              148300824 * dy ^ 6 * t ^ 3 + 20282976 * dy ^ 5 * t ^ 4 + 1844766 * dy ^ 4 * t ^ 5 +
              111804 * dy ^ 3 * t ^ 6 + 4356 * dy ^ 2 * t ^ 7 + 99 * dy * t ^ 8 + t ^ 9 := by
          rw [hneq]; ring
        rw [hid]; positivity

theorem homog_omega_13_sens_le {n dy : ℝ} (hdy : 0 < dy) (h11 : 11 * dy ≤ n) :
    10395 * dy ^ 6 * (dy * |945 * dy ^ 4 + 15 * n ^ 4 - 420 * n ^ 2 * dy ^ 2| +
      n * |945 * dy ^ 4 + n ^ 4 - 105 * n ^ 2 * dy ^ 2|) / n ^ 11 ≤ 1 / 10 := by
  have hn : 0 < n := by linarith
  let t : ℝ := n - 11 * dy
  have ht : 0 ≤ t := sub_nonneg.mpr h11
  have hneq : n = 11 * dy + t := by dsimp [t]; ring
  have ha : |945 * dy ^ 4 + 15 * n ^ 4 - 420 * n ^ 2 * dy ^ 2| ≤
      945 * dy ^ 4 + 15 * n ^ 4 + 420 * n ^ 2 * dy ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (dy ^ 2), sq_nonneg (n ^ 2), sq_nonneg (n * dy)]
  have hb : |945 * dy ^ 4 + n ^ 4 - 105 * n ^ 2 * dy ^ 2| ≤
      945 * dy ^ 4 + n ^ 4 + 105 * n ^ 2 * dy ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (dy ^ 2), sq_nonneg (n ^ 2), sq_nonneg (n * dy)]
  calc 10395 * dy ^ 6 * (dy * |945 * dy ^ 4 + 15 * n ^ 4 - 420 * n ^ 2 * dy ^ 2| +
          n * |945 * dy ^ 4 + n ^ 4 - 105 * n ^ 2 * dy ^ 2|) / n ^ 11
    _ ≤ 10395 * dy ^ 6 * (dy * (945 * dy ^ 4 + 15 * n ^ 4 + 420 * n ^ 2 * dy ^ 2) +
          n * (945 * dy ^ 4 + n ^ 4 + 105 * n ^ 2 * dy ^ 2)) / n ^ 11 := by gcongr
    _ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (pow_pos hn 11) (by norm_num)]
        suffices h : 0 ≤ n ^ 11 -
            10 * (10395 * dy ^ 6 * (dy * (945 * dy ^ 4 + 15 * n ^ 4 + 420 * n ^ 2 * dy ^ 2) +
              n * (945 * dy ^ 4 + n ^ 4 + 105 * n ^ 2 * dy ^ 2))) by linarith
        have hid : n ^ 11 -
            10 * (10395 * dy ^ 6 * (dy * (945 * dy ^ 4 + 15 * n ^ 4 + 420 * n ^ 2 * dy ^ 2) +
              n * (945 * dy ^ 4 + n ^ 4 + 105 * n ^ 2 * dy ^ 2))) =
            224752375661 * dy ^ 11 + 264379778861 * dy ^ 10 * t + 126767687255 * dy ^ 9 * t ^ 2 +
              35163914115 * dy ^ 8 * t ^ 3 + 6423489930 * dy ^ 7 * t ^ 4 +
              818357232 * dy ^ 6 * t ^ 5 + 74405562 * dy ^ 5 * t ^ 6 +
              4831530 * dy ^ 4 * t ^ 7 + 219615 * dy ^ 3 * t ^ 8 +
              6655 * dy ^ 2 * t ^ 9 + 121 * dy * t ^ 10 + t ^ 11 := by
          rw [hneq]; ring
        rw [hid]; positivity

theorem homog_omega_15_sens_le {n dy : ℝ} (hdy : 0 < dy) (h11 : 11 * dy ≤ n) :
    135135 * dy ^ 7 * (|(10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2) -
        (4725 * n ^ 2 * dy ^ 4 + n ^ 6)| +
      n * dy * |(10395 * dy ^ 4 + 21 * n ^ 4) - 1260 * n ^ 2 * dy ^ 2|) / n ^ 13 ≤ 1 / 10 := by
  have hn : 0 < n := by linarith
  let t : ℝ := n - 11 * dy
  have ht : 0 ≤ t := sub_nonneg.mpr h11
  have hneq : n = 11 * dy + t := by dsimp [t]; ring
  have ha : |(10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2) - (4725 * n ^ 2 * dy ^ 4 + n ^ 6)| ≤
      10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2 + 4725 * n ^ 2 * dy ^ 4 + n ^ 6 := by
    have hp1 : 0 ≤ 10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2 := by positivity
    have hp2 : 0 ≤ 4725 * n ^ 2 * dy ^ 4 + n ^ 6 := by positivity
    rw [abs_le]; constructor <;> linarith
  have hb : |(10395 * dy ^ 4 + 21 * n ^ 4) - 1260 * n ^ 2 * dy ^ 2| ≤
      10395 * dy ^ 4 + 21 * n ^ 4 + 1260 * n ^ 2 * dy ^ 2 := by
    have hp1 : 0 ≤ 10395 * dy ^ 4 + 21 * n ^ 4 := by positivity
    have hp2 : 0 ≤ 1260 * n ^ 2 * dy ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  calc 135135 * dy ^ 7 * (|(10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2) -
            (4725 * n ^ 2 * dy ^ 4 + n ^ 6)| +
          n * dy * |(10395 * dy ^ 4 + 21 * n ^ 4) - 1260 * n ^ 2 * dy ^ 2|) / n ^ 13
    _ ≤ 135135 * dy ^ 7 * ((10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2 + 4725 * n ^ 2 * dy ^ 4 + n ^ 6) +
          n * dy * (10395 * dy ^ 4 + 21 * n ^ 4 + 1260 * n ^ 2 * dy ^ 2)) / n ^ 13 := by gcongr
    _ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (pow_pos hn 13) (by norm_num)]
        suffices h : 0 ≤ n ^ 13 -
            10 * (135135 * dy ^ 7 *
              ((10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2 + 4725 * n ^ 2 * dy ^ 4 + n ^ 6) +
                n * dy * (10395 * dy ^ 4 + 21 * n ^ 4 + 1260 * n ^ 2 * dy ^ 2))) by linarith
        have hid : n ^ 13 -
            10 * (135135 * dy ^ 7 *
              ((10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2 + 4725 * n ^ 2 * dy ^ 4 + n ^ 6) +
                n * dy * (10395 * dy ^ 4 + 21 * n ^ 4 + 1260 * n ^ 2 * dy ^ 2))) =
            20196014308481 * dy ^ 13 + 35132850239773 * dy ^ 12 * t +
              21311216656158 * dy ^ 11 * t ^ 2 + 7333603520386 * dy ^ 10 * t ^ 3 +
              1681635306065 * dy ^ 9 * t ^ 4 + 275762312397 * dy ^ 8 * t ^ 5 +
              33438634086 * dy ^ 7 * t ^ 6 + 3039998676 * dy ^ 6 * t ^ 7 +
              207272637 * dy ^ 5 * t ^ 8 + 10468315 * dy ^ 4 * t ^ 9 +
              380666 * dy ^ 3 * t ^ 10 + 9438 * dy ^ 2 * t ^ 11 +
              143 * dy * t ^ 12 + t ^ 13 := by
          rw [hneq]; ring
        rw [hid]; positivity

private theorem abs_add_abs_le_of_four {u v c : ℝ}
    (hpp : u + v ≤ c) (hpm : u - v ≤ c) (hmp : -u + v ≤ c) (hmm : -u - v ≤ c) :
    |u| + |v| ≤ c := by
  rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv]; exact hpp
  · rw [abs_of_nonneg hu, abs_of_neg hv]; linarith
  · rw [abs_of_neg hu, abs_of_nonneg hv]; linarith
  · rw [abs_of_neg hu, abs_of_neg hv]; linarith

theorem homog_omega_17_sens_le {n dy : ℝ} (hdy : 0 < dy) (h11 : 11 * dy ≤ n) :
    2027025 * dy ^ 8 * (dy * |(135135 * dy ^ 6 + 3150 * n ^ 4 * dy ^ 2) -
        (62370 * n ^ 2 * dy ^ 4 + 28 * n ^ 6)| +
      n * |(135135 * dy ^ 6 + 378 * n ^ 4 * dy ^ 2) -
        (17325 * n ^ 2 * dy ^ 4 + n ^ 6)|) / n ^ 15 ≤ 1 / 10 := by
  have hn : 0 < n := by linarith
  let t : ℝ := n - 11 * dy
  have ht : 0 ≤ t := sub_nonneg.mpr h11
  have hneq : n = 11 * dy + t := by dsimp [t]; ring
  let u : ℝ := 2027025 * dy ^ 8 * (dy * ((135135 * dy ^ 6 + 3150 * n ^ 4 * dy ^ 2) -
    (62370 * n ^ 2 * dy ^ 4 + 28 * n ^ 6)))
  let v : ℝ := 2027025 * dy ^ 8 * (n * ((135135 * dy ^ 6 + 378 * n ^ 4 * dy ^ 2) -
    (17325 * n ^ 2 * dy ^ 4 + n ^ 6)))
  have hrew : 2027025 * dy ^ 8 * (dy * |(135135 * dy ^ 6 + 3150 * n ^ 4 * dy ^ 2) -
        (62370 * n ^ 2 * dy ^ 4 + 28 * n ^ 6)| +
      n * |(135135 * dy ^ 6 + 378 * n ^ 4 * dy ^ 2) -
        (17325 * n ^ 2 * dy ^ 4 + n ^ 6)|) = |u| + |v| := by
    have hc8 : 0 < 2027025 * dy ^ 8 := by positivity
    dsimp only [u, v]
    rw [abs_mul, abs_of_pos hc8, abs_mul, abs_of_pos hdy,
      abs_mul (2027025 * dy ^ 8), abs_of_pos hc8, abs_mul, abs_of_pos hn]
    ring
  rw [hrew, div_le_div_iff₀ (pow_pos hn 15) (by norm_num), one_mul]
  suffices h4 : |u| + |v| ≤ n ^ 15 / 10 by linarith
  apply abs_add_abs_le_of_four
  · suffices h : 0 ≤ n ^ 15 - 10 * (u + v) by linarith
    have hid : n ^ 15 - 10 * (u + v) =
        3996420836729651 * dy ^ 15 + 5747762013044865 * dy ^ 14 * t +
          3682600379559255 * dy ^ 13 * t ^ 2 + 1441751248993055 * dy ^ 12 * t ^ 3 +
          390939584300265 * dy ^ 11 * t ^ 4 + 77971390049553 * dy ^ 10 * t ^ 5 +
          11803656569705 * dy ^ 9 * t ^ 6 + 1379419669485 * dy ^ 8 * t ^ 7 +
          125399945385 * dy ^ 7 * t ^ 8 + 8866662805 * dy ^ 6 * t ^ 9 +
          483636153 * dy ^ 5 * t ^ 10 + 19984965 * dy ^ 4 * t ^ 11 +
          605605 * dy ^ 3 * t ^ 12 + 12705 * dy ^ 2 * t ^ 13 +
          165 * dy * t ^ 14 + t ^ 15 := by dsimp [u, v]; rw [hneq]; ring
    rw [hid]; positivity
  · suffices h : 0 ≤ n ^ 15 - 10 * (u - v) by linarith
    have hid : n ^ 15 - 10 * (u - v) =
        4799812614418151 * dy ^ 15 + 6117358521826365 * dy ^ 14 * t +
          3726278065611255 * dy ^ 13 * t ^ 2 + 1438816927603055 * dy ^ 12 * t ^ 3 +
          389893842102765 * dy ^ 11 * t ^ 4 + 77883700948053 * dy ^ 10 * t ^ 5 +
          11800534951205 * dy ^ 9 * t ^ 6 + 1379379128985 * dy ^ 8 * t ^ 7 +
          125399945385 * dy ^ 7 * t ^ 8 + 8866662805 * dy ^ 6 * t ^ 9 +
          483636153 * dy ^ 5 * t ^ 10 + 19984965 * dy ^ 4 * t ^ 11 +
          605605 * dy ^ 3 * t ^ 12 + 12705 * dy ^ 2 * t ^ 13 +
          165 * dy * t ^ 14 + t ^ 15 := by dsimp [u, v]; rw [hneq]; ring
    rw [hid]; positivity
  · suffices h : 0 ≤ n ^ 15 - 10 * (-u + v) by linarith
    have hid : n ^ 15 - 10 * (-u + v) =
        3554683724413151 * dy ^ 15 + 5275136485670865 * dy ^ 14 * t +
          3523491484614255 * dy ^ 13 * t ^ 2 + 1417152895213055 * dy ^ 12 * t ^ 3 +
          389007018665265 * dy ^ 11 * t ^ 4 + 77896471205553 * dy ^ 10 * t ^ 5 +
          11802521435705 * dy ^ 9 * t ^ 6 + 1379419669485 * dy ^ 8 * t ^ 7 +
          125399945385 * dy ^ 7 * t ^ 8 + 8866662805 * dy ^ 6 * t ^ 9 +
          483636153 * dy ^ 5 * t ^ 10 + 19984965 * dy ^ 4 * t ^ 11 +
          605605 * dy ^ 3 * t ^ 12 + 12705 * dy ^ 2 * t ^ 13 +
          165 * dy * t ^ 14 + t ^ 15 := by dsimp [u, v]; rw [hneq]; ring
    rw [hid]; positivity
  · suffices h : 0 ≤ n ^ 15 - 10 * (-u - v) by linarith
    have hid : n ^ 15 - 10 * (-u - v) =
        4358075502101651 * dy ^ 15 + 5644732994452365 * dy ^ 14 * t +
          3567169170666255 * dy ^ 13 * t ^ 2 + 1414218573823055 * dy ^ 12 * t ^ 3 +
          387961276467765 * dy ^ 11 * t ^ 4 + 77808782104053 * dy ^ 10 * t ^ 5 +
          11799399817205 * dy ^ 9 * t ^ 6 + 1379379128985 * dy ^ 8 * t ^ 7 +
          125399945385 * dy ^ 7 * t ^ 8 + 8866662805 * dy ^ 6 * t ^ 9 +
          483636153 * dy ^ 5 * t ^ 10 + 19984965 * dy ^ 4 * t ^ 11 +
          605605 * dy ^ 3 * t ^ 12 + 12705 * dy ^ 2 * t ^ 13 +
          165 * dy * t ^ 14 + t ^ 15 := by dsimp [u, v]; rw [hneq]; ring
    rw [hid]; positivity

theorem homog_omega_19_sens_le {n dy : ℝ} (hdy : 0 < dy) (h11 : 11 * dy ≤ n) :
    34459425 * dy ^ 9 * (|(2027025 * dy ^ 8 + 51975 * n ^ 4 * dy ^ 4 + n ^ 8) -
        (945945 * n ^ 2 * dy ^ 6 + 630 * n ^ 6 * dy ^ 2)| +
      n * dy * |(2027025 * dy ^ 6 + 6930 * n ^ 4 * dy ^ 2) -
        (270270 * n ^ 2 * dy ^ 4 + 36 * n ^ 6)|) / n ^ 17 ≤ 1 / 10 := by
  have hn : 0 < n := by linarith
  let t : ℝ := n - 11 * dy
  have ht : 0 ≤ t := sub_nonneg.mpr h11
  have hneq : n = 11 * dy + t := by dsimp [t]; ring
  let u : ℝ := 34459425 * dy ^ 9 * ((2027025 * dy ^ 8 + 51975 * n ^ 4 * dy ^ 4 + n ^ 8) -
    (945945 * n ^ 2 * dy ^ 6 + 630 * n ^ 6 * dy ^ 2))
  let v : ℝ := 34459425 * dy ^ 9 * (n * dy * ((2027025 * dy ^ 6 + 6930 * n ^ 4 * dy ^ 2) -
    (270270 * n ^ 2 * dy ^ 4 + 36 * n ^ 6)))
  have hrew : 34459425 * dy ^ 9 * (|(2027025 * dy ^ 8 + 51975 * n ^ 4 * dy ^ 4 + n ^ 8) -
        (945945 * n ^ 2 * dy ^ 6 + 630 * n ^ 6 * dy ^ 2)| +
      n * dy * |(2027025 * dy ^ 6 + 6930 * n ^ 4 * dy ^ 2) -
        (270270 * n ^ 2 * dy ^ 4 + 36 * n ^ 6)|) = |u| + |v| := by
    have hc9 : 0 < 34459425 * dy ^ 9 := by positivity
    have hndy : 0 < n * dy := mul_pos hn hdy
    dsimp only [u, v]
    rw [abs_mul, abs_of_pos hc9, abs_mul (34459425 * dy ^ 9), abs_of_pos hc9,
      abs_mul (n * dy), abs_of_pos hndy]
    ring
  rw [hrew, div_le_div_iff₀ (pow_pos hn 17) (by norm_num), one_mul]
  suffices h4 : |u| + |v| ≤ n ^ 17 / 10 by linarith
  apply abs_add_abs_le_of_four
  · suffices h : 0 ≤ n ^ 17 - 10 * (u + v) by linarith
    have hid : n ^ 17 - 10 * (u + v) =
        566122396641432521 * dy ^ 17 + 861151580775824987 * dy ^ 16 * t +
          599257416868561286 * dy ^ 15 * t ^ 2 + 263673605541528380 * dy ^ 14 * t ^ 3 +
          82633569737094530 * dy ^ 13 * t ^ 4 + 19438372412507048 * dy ^ 12 * t ^ 5 +
          3531022059801236 * dy ^ 11 * t ^ 6 + 504413114739248 * dy ^ 10 * t ^ 7 +
          57321363773960 * dy ^ 9 * t ^ 8 + 5211064397110 * dy ^ 8 * t ^ 9 +
          378986501608 * dy ^ 7 * t ^ 10 + 21924838936 * dy ^ 6 * t ^ 11 +
          996583588 * dy ^ 5 * t ^ 12 + 34845580 * dy ^ 4 * t ^ 13 +
          905080 * dy ^ 3 * t ^ 14 + 16456 * dy ^ 2 * t ^ 15 +
          187 * dy * t ^ 16 + t ^ 17 := by dsimp [u, v]; rw [hneq]; ring
    rw [hid]; positivity
  · suffices h : 0 ≤ n ^ 17 - 10 * (u - v) by linarith
    have hid : n ^ 17 - 10 * (u - v) =
        619267912806674021 * dy ^ 17 + 836889590754055487 * dy ^ 16 * t +
          572768342465770286 * dy ^ 15 * t ^ 2 + 256552475770773380 * dy ^ 14 * t ^ 3 +
          81740443468059530 * dy ^ 13 * t ^ 4 + 19380104281586048 * dy ^ 12 * t ^ 5 +
          3529111629279236 * dy ^ 11 * t ^ 6 + 504388303953248 * dy ^ 10 * t ^ 7 +
          57321363773960 * dy ^ 9 * t ^ 8 + 5211064397110 * dy ^ 8 * t ^ 9 +
          378986501608 * dy ^ 7 * t ^ 10 + 21924838936 * dy ^ 6 * t ^ 11 +
          996583588 * dy ^ 5 * t ^ 12 + 34845580 * dy ^ 4 * t ^ 13 +
          905080 * dy ^ 3 * t ^ 14 + 16456 * dy ^ 2 * t ^ 15 +
          187 * dy * t ^ 16 + t ^ 17 := by dsimp [u, v]; rw [hneq]; ring
    rw [hid]; positivity
  · suffices h : 0 ≤ n ^ 17 - 10 * (-u + v) by linarith
    have hid : n ^ 17 - 10 * (-u + v) =
        391626144191913521 * dy ^ 17 + 725401224607397987 * dy ^ 16 * t +
          563443159615286786 * dy ^ 15 * t ^ 2 + 259907297902434380 * dy ^ 14 * t ^ 3 +
          82587666337052030 * dy ^ 13 * t ^ 4 + 19461085308713048 * dy ^ 12 * t ^ 5 +
          3532922841684236 * dy ^ 11 * t ^ 6 + 504473763327248 * dy ^ 10 * t ^ 7 +
          57322052962460 * dy ^ 9 * t ^ 8 + 5211064397110 * dy ^ 8 * t ^ 9 +
          378986501608 * dy ^ 7 * t ^ 10 + 21924838936 * dy ^ 6 * t ^ 11 +
          996583588 * dy ^ 5 * t ^ 12 + 34845580 * dy ^ 4 * t ^ 13 +
          905080 * dy ^ 3 * t ^ 14 + 16456 * dy ^ 2 * t ^ 15 +
          187 * dy * t ^ 16 + t ^ 17 := by dsimp [u, v]; rw [hneq]; ring
    rw [hid]; positivity
  · suffices h : 0 ≤ n ^ 17 - 10 * (-u - v) by linarith
    have hid : n ^ 17 - 10 * (-u - v) =
        444771660357155021 * dy ^ 17 + 701139234585628487 * dy ^ 16 * t +
          536954085212495786 * dy ^ 15 * t ^ 2 + 252786168131679380 * dy ^ 14 * t ^ 3 +
          81694540068017030 * dy ^ 13 * t ^ 4 + 19402817177792048 * dy ^ 12 * t ^ 5 +
          3531012411162236 * dy ^ 11 * t ^ 6 + 504448952541248 * dy ^ 10 * t ^ 7 +
          57322052962460 * dy ^ 9 * t ^ 8 + 5211064397110 * dy ^ 8 * t ^ 9 +
          378986501608 * dy ^ 7 * t ^ 10 + 21924838936 * dy ^ 6 * t ^ 11 +
          996583588 * dy ^ 5 * t ^ 12 + 34845580 * dy ^ 4 * t ^ 13 +
          905080 * dy ^ 3 * t ^ 14 + 16456 * dy ^ 2 * t ^ 15 +
          187 * dy * t ^ 16 + t ^ 17 := by dsimp [u, v]; rw [hneq]; ring
    rw [hid]; positivity

/-! ## Section 3: 30-Term Even/Odd Horner Decomposition and Series Truncation (`|y| ≤ 11`) -/

/-- Recursive nested-ratio denominator generator for the even branch of `sphericalOmega d`. -/
def omEvenDensFrom (d : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, n + 1 =>
    ((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d)) :: omEvenDensFrom d (m + 1) n

/-- Recursive nested-ratio denominator generator for the odd branch of `sphericalOmega d`. -/
def omOddDensFrom (d : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, n + 1 =>
    ((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d)) :: omOddDensFrom d (m + 1) n

private theorem sphericalOmegaCoeff_step_even (d m : Nat) (hd : 1 ≤ d) (y : ℝ) :
    sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
      (((y ^ 2 / 2) ^ 2) /
        (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ)) =
    sphericalOmegaCoeff d (2 * (m + 1)) * y ^ (4 * (m + 1)) := by
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  conv_rhs => rw [h1, sphericalOmegaCoeff, sphericalOmegaCoeff]
  have hden1 : ((2 * (2 * m + 1) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden2 : ((2 * (2 * m + 1) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m + 1) + d := by omega
    positivity
  have hden3 : ((2 * (2 * m) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden4 : ((2 * (2 * m) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m) + d := by omega
    positivity
  have hden_big : (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ) ≠ 0 := by
    have hp : 0 < (2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    exact Nat.cast_ne_zero.mpr hp.ne'
  have hpow : y ^ (4 * (m + 1)) = y ^ (4 * m) * y ^ 4 := by ring
  rw [hpow]
  field_simp [hden1, hden2, hden3, hden4, hden_big]
  push_cast
  ring

private theorem sphericalOmegaCoeff_step_odd (d m : Nat) (hd : 1 ≤ d) (y : ℝ) :
    sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
      (((y ^ 2 / 2) ^ 2) /
        (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ)) =
    sphericalOmegaCoeff d (2 * (m + 1) + 1) * y ^ (4 * (m + 1) + 2) := by
  have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
  have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  conv_rhs => rw [h1, sphericalOmegaCoeff, h2, sphericalOmegaCoeff]
  have hden1 : ((2 * (2 * m + 1 + 1) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden2 : ((2 * (2 * m + 1 + 1) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m + 1 + 1) + d := by omega
    positivity
  have hden3 : ((2 * (2 * m + 1) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden4 : ((2 * (2 * m + 1) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m + 1) + d := by omega
    positivity
  have hden_big : (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ) ≠ 0 := by
    have hp : 0 < (2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    exact Nat.cast_ne_zero.mpr hp.ne'
  have hpow : y ^ (4 * (m + 1) + 2) = y ^ (4 * m + 2) * y ^ 4 := by ring
  rw [hpow]
  field_simp [hden1, hden2, hden3, hden4, hden_big]
  push_cast
  ring

private theorem evenOddHornerFrom_eq_sum (d : Nat) (hd : 1 ≤ d) (y : ℝ) :
    ∀ (N m : Nat),
      sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d m N) -
        sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d m N) =
      ∑ j ∈ Finset.range (2 * N + 2),
        (-1 : ℝ) ^ (2 * m + j) * sphericalOmegaCoeff d (2 * m + j) * y ^ (2 * (2 * m + j))
  | 0, m => by
    simp only [omEvenDensFrom, omOddDensFrom, realPosHorner, mul_one,
      Nat.mul_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      add_zero, zero_add]
    have hneg_ev : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
    have hneg_od : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have hp0 : 2 * (2 * m) = 4 * m := by omega
    have hp1 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
    rw [hneg_ev, hneg_od, hp0, hp1]
    ring
  | N + 1, m => by
    simp only [omEvenDensFrom, omOddDensFrom, realPosHorner]
    have hstepE := sphericalOmegaCoeff_step_even d m hd y
    have hstepO := sphericalOmegaCoeff_step_odd d m hd y
    have ih := evenOddHornerFrom_eq_sum d hd y N (m + 1)
    have hexp :
        sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
          (1 + ((y ^ 2 / 2) ^ 2 /
            (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ)) *
            realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d (m + 1) N)) -
        sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
          (1 + ((y ^ 2 / 2) ^ 2 /
            (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ)) *
            realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d (m + 1) N)) =
        (sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) -
          sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2)) +
        (sphericalOmegaCoeff d (2 * (m + 1)) * y ^ (4 * (m + 1)) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d (m + 1) N) -
        sphericalOmegaCoeff d (2 * (m + 1) + 1) * y ^ (4 * (m + 1) + 2) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d (m + 1) N)) := by
      calc _
        _ = (sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) -
              sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2)) +
            ((sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
                (((y ^ 2 / 2) ^ 2) /
                  (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ))) *
              realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d (m + 1) N) -
             (sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
                (((y ^ 2 / 2) ^ 2) /
                  (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ))) *
              realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d (m + 1) N)) := by ring
        _ = _ := by rw [hstepE, hstepO]
    rw [hexp, ih]
    have hrng : 2 * (N + 1) + 2 = 2 + (2 * N + 2) := by omega
    conv_rhs => rw [hrng, Finset.sum_range_add]
    congr 1
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
      have hneg_ev : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
      have hneg_od : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      have hp0 : 2 * (2 * m) = 4 * m := by omega
      have hp1 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
      rw [hneg_ev, hneg_od, hp0, hp1]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : 2 * (m + 1) + j = 2 * m + (2 + j) := by omega
      rw [hidx]

theorem evenOddHorner_eq_sphericalOmegaSeries (d N : Nat) (hd : 1 ≤ d) (y : ℝ) :
    realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 N) -
      ((y ^ 2 / 2) / (d : ℝ)) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 N) =
    sphericalOmegaSeries d (2 * N + 2) y := by
  have h := evenOddHornerFrom_eq_sum d hd y N 0
  simp only [Nat.mul_zero, pow_zero, sphericalOmegaCoeff, one_mul, Nat.zero_add] at h
  unfold sphericalOmegaSeries
  rw [← h]
  push_cast
  ring

theorem sphericalOmegaCoeff_nonneg (d : Nat) : ∀ k : Nat, 0 ≤ sphericalOmegaCoeff d k
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    simp only [sphericalOmegaCoeff]
    exact div_nonneg (sphericalOmegaCoeff_nonneg d k) (by positivity)

theorem sphericalOmegaCoeff_anti {d1 d2 : Nat} (hd1 : 1 ≤ d1) (h12 : d1 ≤ d2) :
    ∀ k : Nat, sphericalOmegaCoeff d2 k ≤ sphericalOmegaCoeff d1 k
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    simp only [sphericalOmegaCoeff]
    have ih := sphericalOmegaCoeff_anti hd1 h12 k
    have hden1 : (0 : ℝ) < ((2 * k + 2 : Nat) : ℝ) * ((2 * k + d1 : Nat) : ℝ) := by
      have : 1 ≤ 2 * k + d1 := by omega
      positivity
    have hden_le :
        ((2 * k + 2 : Nat) : ℝ) * ((2 * k + d1 : Nat) : ℝ) ≤
          ((2 * k + 2 : Nat) : ℝ) * ((2 * k + d2 : Nat) : ℝ) := by
      gcongr
    exact div_le_div₀ (sphericalOmegaCoeff_nonneg d1 k) ih hden1 hden_le

theorem abs_sphericalOmega_sub_horner30_le {d : Nat} (hd : 3 ≤ d) {y : ℝ}
    (hy0 : 0 ≤ y) (hy11 : y ≤ 11) :
    |sphericalOmega d y -
      (realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 14) -
        ((y ^ 2 / 2) / (d : ℝ)) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 14))| ≤
      1 / 2 ^ 60 := by
  rw [evenOddHorner_eq_sphericalOmegaSeries d 14 (by omega) y]
  have hrem := abs_sphericalOmega_sub_series_le (d := d) (by omega) 30 y
  have hcoeff := sphericalOmegaCoeff_anti (d1 := 3) (d2 := d) (by omega) hd 30
  have hpow : y ^ 60 ≤ 11 ^ 60 := pow_le_pow_left₀ hy0 hy11 60
  have hc3 : sphericalOmegaCoeff 3 30 * 11 ^ 60 ≤ 1 / 2 ^ 60 := by
    have h3_eq : sphericalOmegaCoeff 3 30 = 1 / ((61).factorial : ℝ) := by
      norm_num [sphericalOmegaCoeff, Nat.factorial]
    rw [h3_eq]
    norm_num [Nat.factorial]
  calc |sphericalOmega d y - sphericalOmegaSeries d 30 y|
    _ ≤ sphericalOmegaCoeff d 30 * y ^ 60 := hrem
    _ ≤ sphericalOmegaCoeff 3 30 * 11 ^ 60 :=
        mul_le_mul hcoeff hpow (pow_nonneg hy0 60) (sphericalOmegaCoeff_nonneg 3 30)
    _ ≤ 1 / 2 ^ 60 := hc3

end

end TruthMines.UnitDistanceDensity19D

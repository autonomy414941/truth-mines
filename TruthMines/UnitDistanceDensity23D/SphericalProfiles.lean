import TruthMines.Core.SphericalRotationalAverage
import TruthMines.Core.BesselIntervalSoundness

/-!
# Odd-Dimensional Spherical Bessel Profiles `Ω₃, Ω₅, …, Ω₂₃`

Analytic identities and quantitative bounds for the 23D 11-rung spherical Bessel ladder:

1. Exact closed-form `(sin x, cos x)` representations for `sphericalOmega d x` (`x ≠ 0`,
   `d ∈ {3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23}`) derived algebraically from
   `sphericalOmega_three`, `mul_sphericalOmega_add_two`, and `sq_mul_sphericalOmega_add_two`.
2. Near-origin quadratic deviation `|Ω_d(x) - 1| ≤ x² / (2d)` (`d ≥ 2`), monotone polynomial
   tail envelopes `|Ω_d(x)|` (`x > 0`), curvature bounds `|Ω_d''(x)| ≤ |Ω_d(x)| + |Ω_{d+2}(x)|`,
   and large-argument (`x ≥ 32`) homogenized trigonometric sensitivity bounds.
3. Exact 58-term even/odd Horner decomposition
   `sphericalOmegaSeries d 58 y = realPosHorner (z²) (omEvenDensFrom d 0 28) - (z / d) * realPosHorner (z²) (omOddDensFrom d 0 28)`
   (`z = y² / 2`) and truncation remainder `|Ω_d(y) - sphericalOmegaSeries d 58 y| ≤ 2⁻⁴²` on `0 ≤ y ≤ 32`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

noncomputable section

open TruthMines.Core.SphericalRotationalAverage
open TruthMines.Core.BesselIntervalSoundness

/-! ## Section 1: Closed-Form Trigonometric Identities (`d = 3, …, 23`) -/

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

theorem sphericalOmega_21_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 21 x =
      654729075 *
        ((34459425 - 16216200 * x ^ 2 + 945945 * x ^ 4 - 13860 * x ^ 6 + 45 * x ^ 8) * Real.sin x -
          x * (34459425 - 4729725 * x ^ 2 + 135135 * x ^ 4 - 990 * x ^ 6 + x ^ 8) * Real.cos x) /
        x ^ 19 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 19) (by omega) x
  rw [sphericalOmega_19_eq hx, sphericalOmega_17_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

theorem sphericalOmega_23_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 23 x =
      13749310575 *
        ((654729075 - 310134825 * x ^ 2 + 18918900 * x ^ 4 - 315315 * x ^ 6 +
            1485 * x ^ 8 - x ^ 10) * Real.sin x -
          x * (654729075 - 91891800 * x ^ 2 + 2837835 * x ^ 4 - 25740 * x ^ 6 +
            55 * x ^ 8) * Real.cos x) /
        x ^ 21 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 21) (by omega) x
  rw [sphericalOmega_21_eq hx, sphericalOmega_19_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

/-! ## Section 2: Near-Origin, Tail, Curvature, and Large-Argument (`32 * dy ≤ n`) Bounds -/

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

theorem abs_sphericalOmega_25_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 25 x| ≤
      483 * (|sphericalOmega 23 x| + |sphericalOmega 21 x|) / x ^ 2 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 23) (by omega) x
  norm_num at hrec
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have heq : sphericalOmega 25 x =
      483 * (sphericalOmega 23 x - sphericalOmega 21 x) / x ^ 2 := by
    rw [eq_div_iff hx2.ne']
    linarith
  rw [heq, abs_div, abs_of_pos hx2, abs_mul, show |(483 : ℝ)| = 483 by norm_num]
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

private theorem abs_sub_le_add_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ a + b := by
  rw [abs_le]; constructor <;> linarith

private theorem inv_pow_le_of_le {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) (m : Nat) :
    1 / x ^ m ≤ 1 / y ^ m :=
  one_div_le_one_div_of_le (pow_pos hy m) (pow_le_pow_left₀ hy.le hyx m)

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
  have h2 : |3 - x ^ 2| ≤ 3 + x ^ 2 := abs_sub_le_add_of_nonneg (by norm_num) (sq_nonneg x)
  have h3 : |3 * x| = 3 * x := abs_of_pos (by positivity)
  linarith

theorem abs_sphericalOmega_9_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 9 x| ≤ 105 * (x ^ 3 + 6 * x ^ 2 + 15 * x + 15) / x ^ 7 := by
  rw [sphericalOmega_9_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 7), abs_mul,
    show |(105 : ℝ)| = 105 by norm_num]
  gcongr
  have h1 := abs_lin_sin_cos_le (A := 15 - 6 * x ^ 2) (B := x * (15 - x ^ 2)) (x := x)
  have h2 : |15 - 6 * x ^ 2| ≤ 15 + 6 * x ^ 2 :=
    abs_sub_le_add_of_nonneg (by norm_num) (by positivity)
  have h3 : |x * (15 - x ^ 2)| ≤ 15 * x + x ^ 3 := by
    rw [abs_mul, abs_of_pos hx]
    have h4 := abs_sub_le_add_of_nonneg (a := (15 : ℝ)) (b := x ^ 2) (by norm_num) (sq_nonneg x)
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
    have heq : 105 - 45 * x ^ 2 + x ^ 4 = (105 + x ^ 4) - 45 * x ^ 2 := by ring
    rw [heq]
    linarith [abs_sub_le_add_of_nonneg (a := 105 + x ^ 4) (b := 45 * x ^ 2)
      (by positivity) (by positivity)]
  have h3 : |x * (105 - 10 * x ^ 2)| ≤ 105 * x + 10 * x ^ 3 := by
    rw [abs_mul, abs_of_pos hx]
    have h4 := abs_sub_le_add_of_nonneg (a := (105 : ℝ)) (b := 10 * x ^ 2) (by norm_num) (by positivity)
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
    have heq : 945 - 420 * x ^ 2 + 15 * x ^ 4 = (945 + 15 * x ^ 4) - 420 * x ^ 2 := by ring
    rw [heq]
    linarith [abs_sub_le_add_of_nonneg (a := 945 + 15 * x ^ 4) (b := 420 * x ^ 2)
      (by positivity) (by positivity)]
  have h3 : |x * (945 - 105 * x ^ 2 + x ^ 4)| ≤ 945 * x + 105 * x ^ 3 + x ^ 5 := by
    rw [abs_mul, abs_of_pos hx]
    have heq : 945 - 105 * x ^ 2 + x ^ 4 = (945 + x ^ 4) - 105 * x ^ 2 := by ring
    rw [heq]
    have h4 := abs_sub_le_add_of_nonneg (a := 945 + x ^ 4) (b := 105 * x ^ 2)
      (by positivity) (by positivity)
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
  have h2 : |10395 - 4725 * x ^ 2 + 210 * x ^ 4 - x ^ 6| ≤
      10395 + 4725 * x ^ 2 + 210 * x ^ 4 + x ^ 6 := by
    have heq : 10395 - 4725 * x ^ 2 + 210 * x ^ 4 - x ^ 6 =
        (10395 + 210 * x ^ 4) - (4725 * x ^ 2 + x ^ 6) := by ring
    rw [heq]
    linarith [abs_sub_le_add_of_nonneg (a := 10395 + 210 * x ^ 4) (b := 4725 * x ^ 2 + x ^ 6)
      (by positivity) (by positivity)]
  have h3 : |x * (10395 - 1260 * x ^ 2 + 21 * x ^ 4)| ≤
      10395 * x + 1260 * x ^ 3 + 21 * x ^ 5 := by
    rw [abs_mul, abs_of_pos hx]
    have heq : 10395 - 1260 * x ^ 2 + 21 * x ^ 4 = (10395 + 21 * x ^ 4) - 1260 * x ^ 2 := by ring
    rw [heq]
    have h4 := abs_sub_le_add_of_nonneg (a := 10395 + 21 * x ^ 4) (b := 1260 * x ^ 2)
      (by positivity) (by positivity)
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
  have h2 : |135135 - 62370 * x ^ 2 + 3150 * x ^ 4 - 28 * x ^ 6| ≤
      135135 + 62370 * x ^ 2 + 3150 * x ^ 4 + 28 * x ^ 6 := by
    have heq : 135135 - 62370 * x ^ 2 + 3150 * x ^ 4 - 28 * x ^ 6 =
        (135135 + 3150 * x ^ 4) - (62370 * x ^ 2 + 28 * x ^ 6) := by ring
    rw [heq]
    linarith [abs_sub_le_add_of_nonneg (a := 135135 + 3150 * x ^ 4)
      (b := 62370 * x ^ 2 + 28 * x ^ 6) (by positivity) (by positivity)]
  have h3 : |x * (135135 - 17325 * x ^ 2 + 378 * x ^ 4 - x ^ 6)| ≤
      135135 * x + 17325 * x ^ 3 + 378 * x ^ 5 + x ^ 7 := by
    rw [abs_mul, abs_of_pos hx]
    have heq : 135135 - 17325 * x ^ 2 + 378 * x ^ 4 - x ^ 6 =
        (135135 + 378 * x ^ 4) - (17325 * x ^ 2 + x ^ 6) := by ring
    rw [heq]
    have h4 := abs_sub_le_add_of_nonneg (a := 135135 + 378 * x ^ 4)
      (b := 17325 * x ^ 2 + x ^ 6) (by positivity) (by positivity)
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
  have h2 : |2027025 - 945945 * x ^ 2 + 51975 * x ^ 4 - 630 * x ^ 6 + x ^ 8| ≤
      2027025 + 945945 * x ^ 2 + 51975 * x ^ 4 + 630 * x ^ 6 + x ^ 8 := by
    have heq : 2027025 - 945945 * x ^ 2 + 51975 * x ^ 4 - 630 * x ^ 6 + x ^ 8 =
        (2027025 + 51975 * x ^ 4 + x ^ 8) - (945945 * x ^ 2 + 630 * x ^ 6) := by ring
    rw [heq]
    linarith [abs_sub_le_add_of_nonneg (a := 2027025 + 51975 * x ^ 4 + x ^ 8)
      (b := 945945 * x ^ 2 + 630 * x ^ 6) (by positivity) (by positivity)]
  have h3 : |x * (2027025 - 270270 * x ^ 2 + 6930 * x ^ 4 - 36 * x ^ 6)| ≤
      2027025 * x + 270270 * x ^ 3 + 6930 * x ^ 5 + 36 * x ^ 7 := by
    rw [abs_mul, abs_of_pos hx]
    have heq : 2027025 - 270270 * x ^ 2 + 6930 * x ^ 4 - 36 * x ^ 6 =
        (2027025 + 6930 * x ^ 4) - (270270 * x ^ 2 + 36 * x ^ 6) := by ring
    rw [heq]
    have h4 := abs_sub_le_add_of_nonneg (a := 2027025 + 6930 * x ^ 4)
      (b := 270270 * x ^ 2 + 36 * x ^ 6) (by positivity) (by positivity)
    nlinarith
  linarith

theorem abs_sphericalOmega_21_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 21 x| ≤
      654729075 * (x ^ 9 + 45 * x ^ 8 + 990 * x ^ 7 + 13860 * x ^ 6 + 135135 * x ^ 5 +
        945945 * x ^ 4 + 4729725 * x ^ 3 + 16216200 * x ^ 2 + 34459425 * x + 34459425) /
        x ^ 19 := by
  rw [sphericalOmega_21_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 19), abs_mul,
    show |(654729075 : ℝ)| = 654729075 by norm_num]
  gcongr
  have h1 := abs_lin_sin_cos_le
    (A := 34459425 - 16216200 * x ^ 2 + 945945 * x ^ 4 - 13860 * x ^ 6 + 45 * x ^ 8)
    (B := x * (34459425 - 4729725 * x ^ 2 + 135135 * x ^ 4 - 990 * x ^ 6 + x ^ 8)) (x := x)
  have h2 : |34459425 - 16216200 * x ^ 2 + 945945 * x ^ 4 - 13860 * x ^ 6 + 45 * x ^ 8| ≤
      34459425 + 16216200 * x ^ 2 + 945945 * x ^ 4 + 13860 * x ^ 6 + 45 * x ^ 8 := by
    have heq : 34459425 - 16216200 * x ^ 2 + 945945 * x ^ 4 - 13860 * x ^ 6 + 45 * x ^ 8 =
        (34459425 + 945945 * x ^ 4 + 45 * x ^ 8) - (16216200 * x ^ 2 + 13860 * x ^ 6) := by ring
    rw [heq]
    linarith [abs_sub_le_add_of_nonneg (a := 34459425 + 945945 * x ^ 4 + 45 * x ^ 8)
      (b := 16216200 * x ^ 2 + 13860 * x ^ 6) (by positivity) (by positivity)]
  have h3 : |x * (34459425 - 4729725 * x ^ 2 + 135135 * x ^ 4 - 990 * x ^ 6 + x ^ 8)| ≤
      34459425 * x + 4729725 * x ^ 3 + 135135 * x ^ 5 + 990 * x ^ 7 + x ^ 9 := by
    rw [abs_mul, abs_of_pos hx]
    have heq : 34459425 - 4729725 * x ^ 2 + 135135 * x ^ 4 - 990 * x ^ 6 + x ^ 8 =
        (34459425 + 135135 * x ^ 4 + x ^ 8) - (4729725 * x ^ 2 + 990 * x ^ 6) := by ring
    rw [heq]
    have h4 := abs_sub_le_add_of_nonneg (a := 34459425 + 135135 * x ^ 4 + x ^ 8)
      (b := 4729725 * x ^ 2 + 990 * x ^ 6) (by positivity) (by positivity)
    nlinarith
  linarith

theorem abs_sphericalOmega_23_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 23 x| ≤
      13749310575 * (x ^ 10 + 55 * x ^ 9 + 1485 * x ^ 8 + 25740 * x ^ 7 + 315315 * x ^ 6 +
        2837835 * x ^ 5 + 18918900 * x ^ 4 + 91891800 * x ^ 3 + 310134825 * x ^ 2 +
        654729075 * x + 654729075) / x ^ 21 := by
  rw [sphericalOmega_23_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 21), abs_mul,
    show |(13749310575 : ℝ)| = 13749310575 by norm_num]
  gcongr
  have h1 := abs_lin_sin_cos_le
    (A := 654729075 - 310134825 * x ^ 2 + 18918900 * x ^ 4 - 315315 * x ^ 6 + 1485 * x ^ 8 - x ^ 10)
    (B := x * (654729075 - 91891800 * x ^ 2 + 2837835 * x ^ 4 - 25740 * x ^ 6 + 55 * x ^ 8)) (x := x)
  have h2 : |654729075 - 310134825 * x ^ 2 + 18918900 * x ^ 4 - 315315 * x ^ 6 + 1485 * x ^ 8 - x ^ 10| ≤
      654729075 + 310134825 * x ^ 2 + 18918900 * x ^ 4 + 315315 * x ^ 6 + 1485 * x ^ 8 + x ^ 10 := by
    have heq : 654729075 - 310134825 * x ^ 2 + 18918900 * x ^ 4 - 315315 * x ^ 6 + 1485 * x ^ 8 - x ^ 10 =
        (654729075 + 18918900 * x ^ 4 + 1485 * x ^ 8) -
          (310134825 * x ^ 2 + 315315 * x ^ 6 + x ^ 10) := by ring
    rw [heq]
    linarith [abs_sub_le_add_of_nonneg (a := 654729075 + 18918900 * x ^ 4 + 1485 * x ^ 8)
      (b := 310134825 * x ^ 2 + 315315 * x ^ 6 + x ^ 10) (by positivity) (by positivity)]
  have h3 : |x * (654729075 - 91891800 * x ^ 2 + 2837835 * x ^ 4 - 25740 * x ^ 6 + 55 * x ^ 8)| ≤
      654729075 * x + 91891800 * x ^ 3 + 2837835 * x ^ 5 + 25740 * x ^ 7 + 55 * x ^ 9 := by
    rw [abs_mul, abs_of_pos hx]
    have heq : 654729075 - 91891800 * x ^ 2 + 2837835 * x ^ 4 - 25740 * x ^ 6 + 55 * x ^ 8 =
        (654729075 + 2837835 * x ^ 4 + 55 * x ^ 8) - (91891800 * x ^ 2 + 25740 * x ^ 6) := by ring
    rw [heq]
    have h4 := abs_sub_le_add_of_nonneg (a := 654729075 + 2837835 * x ^ 4 + 55 * x ^ 8)
      (b := 91891800 * x ^ 2 + 25740 * x ^ 6) (by positivity) (by positivity)
    nlinarith
  linarith

/-! ### Large-Argument (`32 * dy ≤ n`) Homogenized Sensitivity Envelopes -/

theorem homog_omega_3_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    dy / n ≤ 320 / 10240 := by
  have hn : 0 < n := by linarith
  rw [div_le_div_iff₀ hn (by norm_num)]
  linarith

theorem homog_omega_5_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    3 * dy ^ 2 * (dy + n) / n ^ 3 ≤ 32 / 10240 := by
  have hn : 0 < n := by linarith
  let y : ℝ := n / dy
  have hy : (32 : ℝ) ≤ y := by dsimp [y]; rwa [le_div_iff₀ hdy]
  have h32p : (0 : ℝ) < 32 := by norm_num
  have hid : 3 * dy ^ 2 * (dy + n) / n ^ 3 = 3 * (1 / y ^ 2 + 1 / y ^ 3) := by
    dsimp [y]; field_simp [hn.ne', hdy.ne']; ring
  rw [hid]
  have hle : 3 * (1 / y ^ 2 + 1 / y ^ 3) ≤ 3 * (1 / (32 : ℝ) ^ 2 + 1 / (32 : ℝ) ^ 3) := by
    linarith [inv_pow_le_of_le h32p hy 2, inv_pow_le_of_le h32p hy 3]
  exact hle.trans (by norm_num)

theorem homog_omega_7_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    15 * dy ^ 2 * (dy * |3 * dy ^ 2 - n ^ 2| + 3 * n * dy ^ 2) / n ^ 5 ≤ 6 / 10240 := by
  have hn : 0 < n := by linarith
  let y : ℝ := n / dy
  have hy : (32 : ℝ) ≤ y := by dsimp [y]; rwa [le_div_iff₀ hdy]
  have h32p : (0 : ℝ) < 32 := by norm_num
  have ha : |3 * dy ^ 2 - n ^ 2| ≤ 3 * dy ^ 2 + n ^ 2 :=
    abs_sub_le_add_of_nonneg (by positivity) (by positivity)
  calc 15 * dy ^ 2 * (dy * |3 * dy ^ 2 - n ^ 2| + 3 * n * dy ^ 2) / n ^ 5
    _ ≤ 15 * dy ^ 2 * (dy * (3 * dy ^ 2 + n ^ 2) + 3 * n * dy ^ 2) / n ^ 5 := by gcongr
    _ = 15 * (1 / y ^ 3 + 3 * (1 / y ^ 4) + 3 * (1 / y ^ 5)) := by
        dsimp [y]; field_simp [hn.ne', hdy.ne']; ring
    _ ≤ 15 * (1 / (32 : ℝ) ^ 3 + 3 * (1 / (32 : ℝ) ^ 4) + 3 * (1 / (32 : ℝ) ^ 5)) := by
        linarith [inv_pow_le_of_le h32p hy 3, inv_pow_le_of_le h32p hy 4, inv_pow_le_of_le h32p hy 5]
    _ ≤ 6 / 10240 := by norm_num

theorem homog_omega_9_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    105 * dy ^ 4 * (dy * |15 * dy ^ 2 - 6 * n ^ 2| + n * |15 * dy ^ 2 - n ^ 2|) / n ^ 7 ≤
      2 / 10240 := by
  have hn : 0 < n := by linarith
  let y : ℝ := n / dy
  have hy : (32 : ℝ) ≤ y := by dsimp [y]; rwa [le_div_iff₀ hdy]
  have h32p : (0 : ℝ) < 32 := by norm_num
  have ha : |15 * dy ^ 2 - 6 * n ^ 2| ≤ 15 * dy ^ 2 + 6 * n ^ 2 :=
    abs_sub_le_add_of_nonneg (by positivity) (by positivity)
  have hb : |15 * dy ^ 2 - n ^ 2| ≤ 15 * dy ^ 2 + n ^ 2 :=
    abs_sub_le_add_of_nonneg (by positivity) (by positivity)
  calc 105 * dy ^ 4 * (dy * |15 * dy ^ 2 - 6 * n ^ 2| + n * |15 * dy ^ 2 - n ^ 2|) / n ^ 7
    _ ≤ 105 * dy ^ 4 * (dy * (15 * dy ^ 2 + 6 * n ^ 2) + n * (15 * dy ^ 2 + n ^ 2)) / n ^ 7 := by gcongr
    _ = 105 * (1 / y ^ 4 + 6 * (1 / y ^ 5) + 15 * (1 / y ^ 6) + 15 * (1 / y ^ 7)) := by
        dsimp [y]; field_simp [hn.ne', hdy.ne']; ring
    _ ≤ 105 * (1 / (32 : ℝ) ^ 4 + 6 * (1 / (32 : ℝ) ^ 5) +
          15 * (1 / (32 : ℝ) ^ 6) + 15 * (1 / (32 : ℝ) ^ 7)) := by
        linarith [inv_pow_le_of_le h32p hy 4, inv_pow_le_of_le h32p hy 5,
          inv_pow_le_of_le h32p hy 6, inv_pow_le_of_le h32p hy 7]
    _ ≤ 2 / 10240 := by norm_num

theorem homog_omega_11_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    945 * dy ^ 5 * (|105 * dy ^ 4 + n ^ 4 - 45 * n ^ 2 * dy ^ 2| +
      n * dy * |105 * dy ^ 2 - 10 * n ^ 2|) / n ^ 9 ≤ 2 / 10240 := by
  have hn : 0 < n := by linarith
  let y : ℝ := n / dy
  have hy : (32 : ℝ) ≤ y := by dsimp [y]; rwa [le_div_iff₀ hdy]
  have h32p : (0 : ℝ) < 32 := by norm_num
  have ha : |105 * dy ^ 4 + n ^ 4 - 45 * n ^ 2 * dy ^ 2| ≤
      105 * dy ^ 4 + n ^ 4 + 45 * n ^ 2 * dy ^ 2 :=
    abs_sub_le_add_of_nonneg (by positivity) (by positivity)
  have hb : |105 * dy ^ 2 - 10 * n ^ 2| ≤ 105 * dy ^ 2 + 10 * n ^ 2 :=
    abs_sub_le_add_of_nonneg (by positivity) (by positivity)
  calc 945 * dy ^ 5 * (|105 * dy ^ 4 + n ^ 4 - 45 * n ^ 2 * dy ^ 2| +
          n * dy * |105 * dy ^ 2 - 10 * n ^ 2|) / n ^ 9
    _ ≤ 945 * dy ^ 5 * ((105 * dy ^ 4 + n ^ 4 + 45 * n ^ 2 * dy ^ 2) +
          n * dy * (105 * dy ^ 2 + 10 * n ^ 2)) / n ^ 9 := by gcongr
    _ = 945 * (1 / y ^ 5 + 10 * (1 / y ^ 6) + 45 * (1 / y ^ 7) +
          105 * (1 / y ^ 8) + 105 * (1 / y ^ 9)) := by
        dsimp [y]; field_simp [hn.ne', hdy.ne']; ring
    _ ≤ 945 * (1 / (32 : ℝ) ^ 5 + 10 * (1 / (32 : ℝ) ^ 6) + 45 * (1 / (32 : ℝ) ^ 7) +
          105 * (1 / (32 : ℝ) ^ 8) + 105 * (1 / (32 : ℝ) ^ 9)) := by
        linarith [inv_pow_le_of_le h32p hy 5, inv_pow_le_of_le h32p hy 6,
          inv_pow_le_of_le h32p hy 7, inv_pow_le_of_le h32p hy 8, inv_pow_le_of_le h32p hy 9]
    _ ≤ 2 / 10240 := by norm_num

theorem homog_omega_13_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    10395 * dy ^ 6 * (dy * |945 * dy ^ 4 + 15 * n ^ 4 - 420 * n ^ 2 * dy ^ 2| +
      n * |945 * dy ^ 4 + n ^ 4 - 105 * n ^ 2 * dy ^ 2|) / n ^ 11 ≤ 2 / 10240 := by
  have hn : 0 < n := by linarith
  let y : ℝ := n / dy
  have hy : (32 : ℝ) ≤ y := by dsimp [y]; rwa [le_div_iff₀ hdy]
  have h32p : (0 : ℝ) < 32 := by norm_num
  have ha : |945 * dy ^ 4 + 15 * n ^ 4 - 420 * n ^ 2 * dy ^ 2| ≤
      945 * dy ^ 4 + 15 * n ^ 4 + 420 * n ^ 2 * dy ^ 2 :=
    abs_sub_le_add_of_nonneg (by positivity) (by positivity)
  have hb : |945 * dy ^ 4 + n ^ 4 - 105 * n ^ 2 * dy ^ 2| ≤
      945 * dy ^ 4 + n ^ 4 + 105 * n ^ 2 * dy ^ 2 :=
    abs_sub_le_add_of_nonneg (by positivity) (by positivity)
  calc 10395 * dy ^ 6 * (dy * |945 * dy ^ 4 + 15 * n ^ 4 - 420 * n ^ 2 * dy ^ 2| +
          n * |945 * dy ^ 4 + n ^ 4 - 105 * n ^ 2 * dy ^ 2|) / n ^ 11
    _ ≤ 10395 * dy ^ 6 * (dy * (945 * dy ^ 4 + 15 * n ^ 4 + 420 * n ^ 2 * dy ^ 2) +
          n * (945 * dy ^ 4 + n ^ 4 + 105 * n ^ 2 * dy ^ 2)) / n ^ 11 := by gcongr
    _ = 10395 * (1 / y ^ 6 + 15 * (1 / y ^ 7) + 105 * (1 / y ^ 8) +
          420 * (1 / y ^ 9) + 945 * (1 / y ^ 10) + 945 * (1 / y ^ 11)) := by
        dsimp [y]; field_simp [hn.ne', hdy.ne']; ring
    _ ≤ 10395 * (1 / (32 : ℝ) ^ 6 + 15 * (1 / (32 : ℝ) ^ 7) + 105 * (1 / (32 : ℝ) ^ 8) +
          420 * (1 / (32 : ℝ) ^ 9) + 945 * (1 / (32 : ℝ) ^ 10) + 945 * (1 / (32 : ℝ) ^ 11)) := by
        linarith [inv_pow_le_of_le h32p hy 6, inv_pow_le_of_le h32p hy 7,
          inv_pow_le_of_le h32p hy 8, inv_pow_le_of_le h32p hy 9,
          inv_pow_le_of_le h32p hy 10, inv_pow_le_of_le h32p hy 11]
    _ ≤ 2 / 10240 := by norm_num

theorem homog_omega_15_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    135135 * dy ^ 7 * (|(10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2) -
        (4725 * n ^ 2 * dy ^ 4 + n ^ 6)| +
      n * dy * |(10395 * dy ^ 4 + 21 * n ^ 4) - 1260 * n ^ 2 * dy ^ 2|) / n ^ 13 ≤ 2 / 10240 := by
  have hn : 0 < n := by linarith
  let y : ℝ := n / dy
  have hy : (32 : ℝ) ≤ y := by dsimp [y]; rwa [le_div_iff₀ hdy]
  have h32p : (0 : ℝ) < 32 := by norm_num
  have ha := abs_sub_le_add_of_nonneg
    (a := 10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2) (b := 4725 * n ^ 2 * dy ^ 4 + n ^ 6)
    (by positivity) (by positivity)
  have hb := abs_sub_le_add_of_nonneg
    (a := 10395 * dy ^ 4 + 21 * n ^ 4) (b := 1260 * n ^ 2 * dy ^ 2)
    (by positivity) (by positivity)
  calc 135135 * dy ^ 7 * (|(10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2) -
            (4725 * n ^ 2 * dy ^ 4 + n ^ 6)| +
          n * dy * |(10395 * dy ^ 4 + 21 * n ^ 4) - 1260 * n ^ 2 * dy ^ 2|) / n ^ 13
    _ ≤ 135135 * dy ^ 7 * ((10395 * dy ^ 6 + 210 * n ^ 4 * dy ^ 2 + (4725 * n ^ 2 * dy ^ 4 + n ^ 6)) +
          n * dy * (10395 * dy ^ 4 + 21 * n ^ 4 + 1260 * n ^ 2 * dy ^ 2)) / n ^ 13 := by gcongr
    _ = 135135 * (1 / y ^ 7 + 21 * (1 / y ^ 8) + 210 * (1 / y ^ 9) +
          1260 * (1 / y ^ 10) + 4725 * (1 / y ^ 11) +
          10395 * (1 / y ^ 12) + 10395 * (1 / y ^ 13)) := by
        dsimp [y]; field_simp [hn.ne', hdy.ne']; ring
    _ ≤ 135135 * (1 / (32 : ℝ) ^ 7 + 21 * (1 / (32 : ℝ) ^ 8) + 210 * (1 / (32 : ℝ) ^ 9) +
          1260 * (1 / (32 : ℝ) ^ 10) + 4725 * (1 / (32 : ℝ) ^ 11) +
          10395 * (1 / (32 : ℝ) ^ 12) + 10395 * (1 / (32 : ℝ) ^ 13)) := by
        linarith [inv_pow_le_of_le h32p hy 7, inv_pow_le_of_le h32p hy 8,
          inv_pow_le_of_le h32p hy 9, inv_pow_le_of_le h32p hy 10,
          inv_pow_le_of_le h32p hy 11, inv_pow_le_of_le h32p hy 12, inv_pow_le_of_le h32p hy 13]
    _ ≤ 2 / 10240 := by norm_num

theorem homog_omega_17_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    2027025 * dy ^ 8 * (dy * |(135135 * dy ^ 6 + 3150 * n ^ 4 * dy ^ 2) -
        (62370 * n ^ 2 * dy ^ 4 + 28 * n ^ 6)| +
      n * |(135135 * dy ^ 6 + 378 * n ^ 4 * dy ^ 2) -
        (17325 * n ^ 2 * dy ^ 4 + n ^ 6)|) / n ^ 15 ≤ 2 / 10240 := by
  have hn : 0 < n := by linarith
  let y : ℝ := n / dy
  have hy : (32 : ℝ) ≤ y := by dsimp [y]; rwa [le_div_iff₀ hdy]
  have h32p : (0 : ℝ) < 32 := by norm_num
  have ha := abs_sub_le_add_of_nonneg
    (a := 135135 * dy ^ 6 + 3150 * n ^ 4 * dy ^ 2) (b := 62370 * n ^ 2 * dy ^ 4 + 28 * n ^ 6)
    (by positivity) (by positivity)
  have hb := abs_sub_le_add_of_nonneg
    (a := 135135 * dy ^ 6 + 378 * n ^ 4 * dy ^ 2) (b := 17325 * n ^ 2 * dy ^ 4 + n ^ 6)
    (by positivity) (by positivity)
  calc 2027025 * dy ^ 8 * (dy * |(135135 * dy ^ 6 + 3150 * n ^ 4 * dy ^ 2) -
            (62370 * n ^ 2 * dy ^ 4 + 28 * n ^ 6)| +
          n * |(135135 * dy ^ 6 + 378 * n ^ 4 * dy ^ 2) -
            (17325 * n ^ 2 * dy ^ 4 + n ^ 6)|) / n ^ 15
    _ ≤ 2027025 * dy ^ 8 * (dy * (135135 * dy ^ 6 + 3150 * n ^ 4 * dy ^ 2 +
            (62370 * n ^ 2 * dy ^ 4 + 28 * n ^ 6)) +
          n * (135135 * dy ^ 6 + 378 * n ^ 4 * dy ^ 2 +
            (17325 * n ^ 2 * dy ^ 4 + n ^ 6))) / n ^ 15 := by gcongr
    _ = 2027025 * (1 / y ^ 8 + 28 * (1 / y ^ 9) + 378 * (1 / y ^ 10) +
          3150 * (1 / y ^ 11) + 17325 * (1 / y ^ 12) + 62370 * (1 / y ^ 13) +
          135135 * (1 / y ^ 14) + 135135 * (1 / y ^ 15)) := by
        dsimp [y]; field_simp [hn.ne', hdy.ne']; ring
    _ ≤ 2027025 * (1 / (32 : ℝ) ^ 8 + 28 * (1 / (32 : ℝ) ^ 9) + 378 * (1 / (32 : ℝ) ^ 10) +
          3150 * (1 / (32 : ℝ) ^ 11) + 17325 * (1 / (32 : ℝ) ^ 12) +
          62370 * (1 / (32 : ℝ) ^ 13) + 135135 * (1 / (32 : ℝ) ^ 14) +
          135135 * (1 / (32 : ℝ) ^ 15)) := by
        linarith [inv_pow_le_of_le h32p hy 8, inv_pow_le_of_le h32p hy 9,
          inv_pow_le_of_le h32p hy 10, inv_pow_le_of_le h32p hy 11,
          inv_pow_le_of_le h32p hy 12, inv_pow_le_of_le h32p hy 13,
          inv_pow_le_of_le h32p hy 14, inv_pow_le_of_le h32p hy 15]
    _ ≤ 2 / 10240 := by norm_num

theorem homog_omega_19_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    34459425 * dy ^ 9 * (|(2027025 * dy ^ 8 + 51975 * n ^ 4 * dy ^ 4 + n ^ 8) -
        (945945 * n ^ 2 * dy ^ 6 + 630 * n ^ 6 * dy ^ 2)| +
      n * dy * |(2027025 * dy ^ 6 + 6930 * n ^ 4 * dy ^ 2) -
        (270270 * n ^ 2 * dy ^ 4 + 36 * n ^ 6)|) / n ^ 17 ≤ 2 / 10240 := by
  have hn : 0 < n := by linarith
  let y : ℝ := n / dy
  have hy : (32 : ℝ) ≤ y := by dsimp [y]; rwa [le_div_iff₀ hdy]
  have h32p : (0 : ℝ) < 32 := by norm_num
  have ha := abs_sub_le_add_of_nonneg
    (a := 2027025 * dy ^ 8 + 51975 * n ^ 4 * dy ^ 4 + n ^ 8)
    (b := 945945 * n ^ 2 * dy ^ 6 + 630 * n ^ 6 * dy ^ 2)
    (by positivity) (by positivity)
  have hb := abs_sub_le_add_of_nonneg
    (a := 2027025 * dy ^ 6 + 6930 * n ^ 4 * dy ^ 2)
    (b := 270270 * n ^ 2 * dy ^ 4 + 36 * n ^ 6)
    (by positivity) (by positivity)
  calc 34459425 * dy ^ 9 * (|(2027025 * dy ^ 8 + 51975 * n ^ 4 * dy ^ 4 + n ^ 8) -
            (945945 * n ^ 2 * dy ^ 6 + 630 * n ^ 6 * dy ^ 2)| +
          n * dy * |(2027025 * dy ^ 6 + 6930 * n ^ 4 * dy ^ 2) -
            (270270 * n ^ 2 * dy ^ 4 + 36 * n ^ 6)|) / n ^ 17
    _ ≤ 34459425 * dy ^ 9 * ((2027025 * dy ^ 8 + 51975 * n ^ 4 * dy ^ 4 + n ^ 8 +
            (945945 * n ^ 2 * dy ^ 6 + 630 * n ^ 6 * dy ^ 2)) +
          n * dy * (2027025 * dy ^ 6 + 6930 * n ^ 4 * dy ^ 2 +
            (270270 * n ^ 2 * dy ^ 4 + 36 * n ^ 6))) / n ^ 17 := by gcongr
    _ = 34459425 * (1 / y ^ 9 + 36 * (1 / y ^ 10) + 630 * (1 / y ^ 11) +
          6930 * (1 / y ^ 12) + 51975 * (1 / y ^ 13) + 270270 * (1 / y ^ 14) +
          945945 * (1 / y ^ 15) + 2027025 * (1 / y ^ 16) + 2027025 * (1 / y ^ 17)) := by
        dsimp [y]; field_simp [hn.ne', hdy.ne']; ring
    _ ≤ 34459425 * (1 / (32 : ℝ) ^ 9 + 36 * (1 / (32 : ℝ) ^ 10) + 630 * (1 / (32 : ℝ) ^ 11) +
          6930 * (1 / (32 : ℝ) ^ 12) + 51975 * (1 / (32 : ℝ) ^ 13) +
          270270 * (1 / (32 : ℝ) ^ 14) + 945945 * (1 / (32 : ℝ) ^ 15) +
          2027025 * (1 / (32 : ℝ) ^ 16) + 2027025 * (1 / (32 : ℝ) ^ 17)) := by
        linarith [inv_pow_le_of_le h32p hy 9, inv_pow_le_of_le h32p hy 10,
          inv_pow_le_of_le h32p hy 11, inv_pow_le_of_le h32p hy 12,
          inv_pow_le_of_le h32p hy 13, inv_pow_le_of_le h32p hy 14,
          inv_pow_le_of_le h32p hy 15, inv_pow_le_of_le h32p hy 16, inv_pow_le_of_le h32p hy 17]
    _ ≤ 2 / 10240 := by norm_num

theorem homog_omega_21_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    654729075 * dy ^ 10 *
      (dy * |(34459425 * dy ^ 8 + 945945 * n ^ 4 * dy ^ 4 + 45 * n ^ 8) -
          (16216200 * n ^ 2 * dy ^ 6 + 13860 * n ^ 6 * dy ^ 2)| +
        n * |(34459425 * dy ^ 8 + 135135 * n ^ 4 * dy ^ 4 + n ^ 8) -
          (4729725 * n ^ 2 * dy ^ 6 + 990 * n ^ 6 * dy ^ 2)|) / n ^ 19 ≤ 2 / 10240 := by
  have hn : 0 < n := by linarith
  let y : ℝ := n / dy
  have hy : (32 : ℝ) ≤ y := by dsimp [y]; rwa [le_div_iff₀ hdy]
  have h32p : (0 : ℝ) < 32 := by norm_num
  have ha := abs_sub_le_add_of_nonneg
    (a := 34459425 * dy ^ 8 + 945945 * n ^ 4 * dy ^ 4 + 45 * n ^ 8)
    (b := 16216200 * n ^ 2 * dy ^ 6 + 13860 * n ^ 6 * dy ^ 2)
    (by positivity) (by positivity)
  have hb := abs_sub_le_add_of_nonneg
    (a := 34459425 * dy ^ 8 + 135135 * n ^ 4 * dy ^ 4 + n ^ 8)
    (b := 4729725 * n ^ 2 * dy ^ 6 + 990 * n ^ 6 * dy ^ 2)
    (by positivity) (by positivity)
  calc 654729075 * dy ^ 10 *
        (dy * |(34459425 * dy ^ 8 + 945945 * n ^ 4 * dy ^ 4 + 45 * n ^ 8) -
            (16216200 * n ^ 2 * dy ^ 6 + 13860 * n ^ 6 * dy ^ 2)| +
          n * |(34459425 * dy ^ 8 + 135135 * n ^ 4 * dy ^ 4 + n ^ 8) -
            (4729725 * n ^ 2 * dy ^ 6 + 990 * n ^ 6 * dy ^ 2)|) / n ^ 19
    _ ≤ 654729075 * dy ^ 10 *
          (dy * (34459425 * dy ^ 8 + 945945 * n ^ 4 * dy ^ 4 + 45 * n ^ 8 +
              (16216200 * n ^ 2 * dy ^ 6 + 13860 * n ^ 6 * dy ^ 2)) +
            n * (34459425 * dy ^ 8 + 135135 * n ^ 4 * dy ^ 4 + n ^ 8 +
              (4729725 * n ^ 2 * dy ^ 6 + 990 * n ^ 6 * dy ^ 2))) / n ^ 19 := by gcongr
    _ = 654729075 * (1 / y ^ 10 + 45 * (1 / y ^ 11) + 990 * (1 / y ^ 12) +
          13860 * (1 / y ^ 13) + 135135 * (1 / y ^ 14) + 945945 * (1 / y ^ 15) +
          4729725 * (1 / y ^ 16) + 16216200 * (1 / y ^ 17) +
          34459425 * (1 / y ^ 18) + 34459425 * (1 / y ^ 19)) := by
        dsimp [y]; field_simp [hn.ne', hdy.ne']; ring
    _ ≤ 654729075 * (1 / (32 : ℝ) ^ 10 + 45 * (1 / (32 : ℝ) ^ 11) + 990 * (1 / (32 : ℝ) ^ 12) +
          13860 * (1 / (32 : ℝ) ^ 13) + 135135 * (1 / (32 : ℝ) ^ 14) +
          945945 * (1 / (32 : ℝ) ^ 15) + 4729725 * (1 / (32 : ℝ) ^ 16) +
          16216200 * (1 / (32 : ℝ) ^ 17) + 34459425 * (1 / (32 : ℝ) ^ 18) +
          34459425 * (1 / (32 : ℝ) ^ 19)) := by
        linarith [inv_pow_le_of_le h32p hy 10, inv_pow_le_of_le h32p hy 11,
          inv_pow_le_of_le h32p hy 12, inv_pow_le_of_le h32p hy 13,
          inv_pow_le_of_le h32p hy 14, inv_pow_le_of_le h32p hy 15,
          inv_pow_le_of_le h32p hy 16, inv_pow_le_of_le h32p hy 17,
          inv_pow_le_of_le h32p hy 18, inv_pow_le_of_le h32p hy 19]
    _ ≤ 2 / 10240 := by norm_num

theorem homog_omega_23_sens_le {n dy : ℝ} (hdy : 0 < dy) (h32 : 32 * dy ≤ n) :
    13749310575 * dy ^ 11 *
      (|(654729075 * dy ^ 10 + 18918900 * n ^ 4 * dy ^ 6 + 1485 * n ^ 8 * dy ^ 2) -
          (310134825 * n ^ 2 * dy ^ 8 + 315315 * n ^ 6 * dy ^ 4 + n ^ 10)| +
        n * dy * |(654729075 * dy ^ 8 + 2837835 * n ^ 4 * dy ^ 4 + 55 * n ^ 8) -
          (91891800 * n ^ 2 * dy ^ 6 + 25740 * n ^ 6 * dy ^ 2)|) / n ^ 21 ≤ 2 / 10240 := by
  have hn : 0 < n := by linarith
  let y : ℝ := n / dy
  have hy : (32 : ℝ) ≤ y := by dsimp [y]; rwa [le_div_iff₀ hdy]
  have h32p : (0 : ℝ) < 32 := by norm_num
  have ha := abs_sub_le_add_of_nonneg
    (a := 654729075 * dy ^ 10 + 18918900 * n ^ 4 * dy ^ 6 + 1485 * n ^ 8 * dy ^ 2)
    (b := 310134825 * n ^ 2 * dy ^ 8 + 315315 * n ^ 6 * dy ^ 4 + n ^ 10)
    (by positivity) (by positivity)
  have hb := abs_sub_le_add_of_nonneg
    (a := 654729075 * dy ^ 8 + 2837835 * n ^ 4 * dy ^ 4 + 55 * n ^ 8)
    (b := 91891800 * n ^ 2 * dy ^ 6 + 25740 * n ^ 6 * dy ^ 2)
    (by positivity) (by positivity)
  calc 13749310575 * dy ^ 11 *
        (|(654729075 * dy ^ 10 + 18918900 * n ^ 4 * dy ^ 6 + 1485 * n ^ 8 * dy ^ 2) -
            (310134825 * n ^ 2 * dy ^ 8 + 315315 * n ^ 6 * dy ^ 4 + n ^ 10)| +
          n * dy * |(654729075 * dy ^ 8 + 2837835 * n ^ 4 * dy ^ 4 + 55 * n ^ 8) -
            (91891800 * n ^ 2 * dy ^ 6 + 25740 * n ^ 6 * dy ^ 2)|) / n ^ 21
    _ ≤ 13749310575 * dy ^ 11 *
          ((654729075 * dy ^ 10 + 18918900 * n ^ 4 * dy ^ 6 + 1485 * n ^ 8 * dy ^ 2 +
              (310134825 * n ^ 2 * dy ^ 8 + 315315 * n ^ 6 * dy ^ 4 + n ^ 10)) +
            n * dy * (654729075 * dy ^ 8 + 2837835 * n ^ 4 * dy ^ 4 + 55 * n ^ 8 +
              (91891800 * n ^ 2 * dy ^ 6 + 25740 * n ^ 6 * dy ^ 2))) / n ^ 21 := by gcongr
    _ = 13749310575 * (1 / y ^ 11 + 55 * (1 / y ^ 12) + 1485 * (1 / y ^ 13) +
          25740 * (1 / y ^ 14) + 315315 * (1 / y ^ 15) + 2837835 * (1 / y ^ 16) +
          18918900 * (1 / y ^ 17) + 91891800 * (1 / y ^ 18) + 310134825 * (1 / y ^ 19) +
          654729075 * (1 / y ^ 20) + 654729075 * (1 / y ^ 21)) := by
        dsimp [y]; field_simp [hn.ne', hdy.ne']; ring
    _ ≤ 13749310575 * (1 / (32 : ℝ) ^ 11 + 55 * (1 / (32 : ℝ) ^ 12) + 1485 * (1 / (32 : ℝ) ^ 13) +
          25740 * (1 / (32 : ℝ) ^ 14) + 315315 * (1 / (32 : ℝ) ^ 15) +
          2837835 * (1 / (32 : ℝ) ^ 16) + 18918900 * (1 / (32 : ℝ) ^ 17) +
          91891800 * (1 / (32 : ℝ) ^ 18) + 310134825 * (1 / (32 : ℝ) ^ 19) +
          654729075 * (1 / (32 : ℝ) ^ 20) + 654729075 * (1 / (32 : ℝ) ^ 21)) := by
        linarith [inv_pow_le_of_le h32p hy 11, inv_pow_le_of_le h32p hy 12,
          inv_pow_le_of_le h32p hy 13, inv_pow_le_of_le h32p hy 14,
          inv_pow_le_of_le h32p hy 15, inv_pow_le_of_le h32p hy 16,
          inv_pow_le_of_le h32p hy 17, inv_pow_le_of_le h32p hy 18,
          inv_pow_le_of_le h32p hy 19, inv_pow_le_of_le h32p hy 20, inv_pow_le_of_le h32p hy 21]
    _ ≤ 2 / 10240 := by norm_num

/-! ## Section 3: 58-Term Even/Odd Horner Decomposition and Series Truncation (`0 ≤ y ≤ 32`) -/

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

private theorem sphericalOmegaCoeff_3_eq :
    ∀ k : Nat, sphericalOmegaCoeff 3 k = 1 / (((2 * k + 1).factorial : Nat) : ℝ)
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    simp only [sphericalOmegaCoeff, sphericalOmegaCoeff_3_eq k]
    have hfac : (2 * (k + 1) + 1).factorial =
        (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
    rw [hfac]
    have hf : (((2 * k + 1).factorial : Nat) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have h1 : ((2 * k + 2 : Nat) : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * k + 3 : Nat) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hf, h1, h2]

theorem abs_sphericalOmega_sub_horner58_le {d : Nat} (hd : 3 ≤ d) {y : ℝ}
    (hy0 : 0 ≤ y) (hy32 : y ≤ 32) :
    |sphericalOmega d y -
      (realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 28) -
        ((y ^ 2 / 2) / (d : ℝ)) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 28))| ≤
      1 / 2 ^ 42 := by
  rw [evenOddHorner_eq_sphericalOmegaSeries d 28 (by omega) y]
  have hrem := abs_sphericalOmega_sub_series_le (d := d) (by omega) 58 y
  have hcoeff := sphericalOmegaCoeff_anti (d1 := 3) (d2 := d) (by omega) hd 58
  have hpow : y ^ 116 ≤ 32 ^ 116 := pow_le_pow_left₀ hy0 hy32 116
  have hc3 : sphericalOmegaCoeff 3 58 * 32 ^ 116 ≤ 1 / 2 ^ 42 := by
    rw [sphericalOmegaCoeff_3_eq 58]
    have hnat : Nat.ble (32 ^ 116 * 2 ^ 42) ((117).factorial) = true := by decide
    have hle_nat := Nat.ble_eq.mp hnat
    have hle_real : ((32 : ℝ) ^ 116) * ((2 : ℝ) ^ 42) ≤ (((117).factorial : Nat) : ℝ) := by
      exact_mod_cast hle_nat
    have hf_pos : (0 : ℝ) < (((117).factorial : Nat) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos 117)
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ 42 := by positivity
    rw [show 2 * 58 + 1 = 117 by omega, one_div_mul_eq_div, div_le_div_iff₀ hf_pos h2_pos, one_mul]
    exact hle_real
  calc |sphericalOmega d y - sphericalOmegaSeries d 58 y|
    _ ≤ sphericalOmegaCoeff d 58 * y ^ 116 := hrem
    _ ≤ sphericalOmegaCoeff 3 58 * 32 ^ 116 :=
        mul_le_mul hcoeff hpow (pow_nonneg hy0 116) (sphericalOmegaCoeff_nonneg 3 58)
    _ ≤ 1 / 2 ^ 42 := hc3

end

end TruthMines.UnitDistanceDensity23D

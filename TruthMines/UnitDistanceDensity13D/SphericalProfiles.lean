import TruthMines.Core.Geometry.SphericalBesselProfiles

/-!
# Odd-Dimensional Ultraspherical Fourier Profiles `Ω₅` through `Ω₁₅`

Specializes `TruthMines.Core.Geometry.SphericalBesselProfiles` to `Ω₅` through `Ω₁₅` in `ℝ¹³`,
providing their ultraspherical integral representations, uniform bounds, continuity, three-term
spherical Bessel recurrences, pointwise derivatives, and six-rung radial scale-derivative ladder.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity13D

noncomputable section

open MeasureTheory Set
open TruthMines.Core.SphericalRotationalAverage
  (sphericalOmega sphericalOmega_zero sphericalOmega_neg abs_sphericalOmega_le_one
    continuous_sphericalOmega hasDerivAt_sphericalOmega_scale sq_mul_sphericalOmega_add_two
    wallisIntegral wallisIntegral_one wallisIntegral_succ_succ)
open TruthMines.Core.SphericalBesselProfiles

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

theorem omega5_eq_sphericalOmega (x : ℝ) : omega5 x = sphericalOmega 5 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega5_zero, sphericalOmega_zero]
  · rw [omega5_of_ne_zero hx, sphericalOmega_5_eq hx]; ring

theorem omega7_eq_sphericalOmega (x : ℝ) : omega7 x = sphericalOmega 7 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega7_zero, sphericalOmega_zero]
  · rw [omega7_of_ne_zero hx, sphericalOmega_7_eq hx]; ring

theorem omega9_eq_sphericalOmega (x : ℝ) : omega9 x = sphericalOmega 9 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega9_zero, sphericalOmega_zero]
  · rw [omega9_of_ne_zero hx, sphericalOmega_9_eq hx]; ring

theorem omega11_eq_sphericalOmega (x : ℝ) : omega11 x = sphericalOmega 11 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega11_zero, sphericalOmega_zero]
  · rw [omega11_of_ne_zero hx, sphericalOmega_11_eq hx]; ring

theorem omega13_eq_sphericalOmega (x : ℝ) : omega13 x = sphericalOmega 13 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega13_zero, sphericalOmega_zero]
  · have hrec := sq_mul_sphericalOmega_add_two (d := 11) (by omega) x
    rw [← omega11_eq_sphericalOmega, ← omega9_eq_sphericalOmega,
      omega11_of_ne_zero hx, omega9_of_ne_zero hx] at hrec
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [omega13_of_ne_zero hx, hrec]
    norm_num
    field_simp [hx]
    ring

theorem omega15_eq_sphericalOmega (x : ℝ) : omega15 x = sphericalOmega 15 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega15_zero, sphericalOmega_zero]
  · have hrec := sq_mul_sphericalOmega_add_two (d := 13) (by omega) x
    rw [← omega13_eq_sphericalOmega, ← omega11_eq_sphericalOmega,
      omega13_of_ne_zero hx, omega11_of_ne_zero hx] at hrec
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [omega15_of_ne_zero hx, hrec]
    norm_num
    field_simp [hx]
    ring

private theorem omega5_fun_eq : omega5 = sphericalOmega 5 := funext omega5_eq_sphericalOmega
private theorem omega7_fun_eq : omega7 = sphericalOmega 7 := funext omega7_eq_sphericalOmega
private theorem omega9_fun_eq : omega9 = sphericalOmega 9 := funext omega9_eq_sphericalOmega
private theorem omega11_fun_eq : omega11 = sphericalOmega 11 := funext omega11_eq_sphericalOmega
private theorem omega13_fun_eq : omega13 = sphericalOmega 13 := funext omega13_eq_sphericalOmega

theorem omega13_neg (x : ℝ) : omega13 (-x) = omega13 x := by
  rw [omega13_eq_sphericalOmega, omega13_eq_sphericalOmega, sphericalOmega_neg]

/-! ## Universal `cos` Quadratic-Quartic Envelopes -/

theorem one_sub_sq_div_two_le_cos (z : ℝ) : 1 - z ^ 2 / 2 ≤ Real.cos z :=
  TruthMines.Core.SphericalBesselProfiles.one_sub_sq_div_two_le_cos z

theorem cos_le_one_sub_sq_add_pow_four (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 :=
  TruthMines.Core.SphericalBesselProfiles.cos_le_one_sub_sq_add_pow_four z

/-! ## Integral Representations, Uniform Bounds, and Continuity -/

theorem omega13_eq_integral (x : ℝ) :
    omega13 x = (693 / 512 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 5 * Real.cos (x * u) := by
  rw [omega13_eq_sphericalOmega, sphericalOmega_eq_ultraspherical_integral 5 x]
  have hW : wallisIntegral 11 = 512 / 693 := by
    simp only [wallisIntegral_succ_succ, wallisIntegral_one]; norm_num
  rw [hW]; norm_num

theorem omega15_eq_integral (x : ℝ) :
    omega15 x = (3003 / 2048 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 6 * Real.cos (x * u) := by
  rw [omega15_eq_sphericalOmega, sphericalOmega_eq_ultraspherical_integral 6 x]
  have hW : wallisIntegral 13 = 2048 / 3003 := by
    simp only [wallisIntegral_succ_succ, wallisIntegral_one]; norm_num
  rw [hW]; norm_num

theorem abs_omega5_le_one (x : ℝ) : |omega5 x| ≤ 1 := by
  rw [omega5_eq_sphericalOmega]; exact abs_sphericalOmega_le_one 5 x

theorem abs_omega7_le_one (x : ℝ) : |omega7 x| ≤ 1 := by
  rw [omega7_eq_sphericalOmega]; exact abs_sphericalOmega_le_one 7 x

theorem abs_omega9_le_one (x : ℝ) : |omega9 x| ≤ 1 := by
  rw [omega9_eq_sphericalOmega]; exact abs_sphericalOmega_le_one 9 x

theorem abs_omega11_le_one (x : ℝ) : |omega11 x| ≤ 1 := by
  rw [omega11_eq_sphericalOmega]; exact abs_sphericalOmega_le_one 11 x

theorem abs_omega13_le_one (x : ℝ) : |omega13 x| ≤ 1 := by
  rw [omega13_eq_sphericalOmega]; exact abs_sphericalOmega_le_one 13 x

theorem continuous_omega5 : Continuous omega5 := by
  rw [omega5_fun_eq]; exact continuous_sphericalOmega 5

theorem continuous_omega7 : Continuous omega7 := by
  rw [omega7_fun_eq]; exact continuous_sphericalOmega 7

theorem continuous_omega9 : Continuous omega9 := by
  rw [omega9_fun_eq]; exact continuous_sphericalOmega 9

theorem continuous_omega11 : Continuous omega11 := by
  rw [omega11_fun_eq]; exact continuous_sphericalOmega 11

theorem continuous_omega13 : Continuous omega13 := by
  rw [omega13_fun_eq]; exact continuous_sphericalOmega 13

/-! ## Three-Term Recurrences, Pointwise Derivatives, and Radial Scale-Derivative Ladder -/

theorem cos_sub_sinc_eq_omega5 (x : ℝ) :
    Real.cos x - Real.sinc x = -(x ^ 2 / 3) * omega5 x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx, omega5_of_ne_zero hx]
    field_simp [hx]; ring

theorem sinc_sub_omega5_eq_omega7 (x : ℝ) :
    Real.sinc x - omega5 x = -(x ^ 2 / 15) * omega7 x := by
  rw [← sphericalOmega_3_eq_sinc, omega5_eq_sphericalOmega, omega7_eq_sphericalOmega]
  have h := sphericalOmega_sub_eq (d := 5) (by omega) x
  norm_num at h
  linarith

theorem omega5_sub_omega7_eq_omega9 (x : ℝ) :
    omega5 x - omega7 x = -(x ^ 2 / 35) * omega9 x := by
  rw [omega5_eq_sphericalOmega, omega7_eq_sphericalOmega, omega9_eq_sphericalOmega]
  have h := sphericalOmega_sub_eq (d := 7) (by omega) x
  norm_num at h
  linarith

theorem omega7_sub_omega9_eq_omega11 (x : ℝ) :
    omega7 x - omega9 x = -(x ^ 2 / 63) * omega11 x := by
  rw [omega7_eq_sphericalOmega, omega9_eq_sphericalOmega, omega11_eq_sphericalOmega]
  have h := sphericalOmega_sub_eq (d := 9) (by omega) x
  norm_num at h
  linarith

theorem omega9_sub_omega11_eq_omega13 (x : ℝ) :
    omega9 x - omega11 x = -(x ^ 2 / 99) * omega13 x := by
  rw [omega9_eq_sphericalOmega, omega11_eq_sphericalOmega, omega13_eq_sphericalOmega]
  have h := sphericalOmega_sub_eq (d := 11) (by omega) x
  norm_num at h
  linarith

theorem omega11_sub_omega13_eq_omega15 (x : ℝ) :
    omega11 x - omega13 x = -(x ^ 2 / 143) * omega15 x := by
  rw [omega11_eq_sphericalOmega, omega13_eq_sphericalOmega, omega15_eq_sphericalOmega]
  have h := sphericalOmega_sub_eq (d := 13) (by omega) x
  norm_num at h
  linarith

theorem hasDerivAt_sinc_all (x : ℝ) :
    HasDerivAt Real.sinc (-(x / 3) * omega5 x) x := by
  have hfun : Real.sinc = sphericalOmega 3 := funext fun u => (sphericalOmega_3_eq_sinc u).symm
  rw [hfun, omega5_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_step (d := 3) (by omega) x

theorem hasDerivAt_omega5_all (x : ℝ) :
    HasDerivAt omega5 (-(x / 5) * omega7 x) x := by
  rw [omega5_fun_eq, omega7_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_step (d := 5) (by omega) x

theorem hasDerivAt_omega7_all (x : ℝ) :
    HasDerivAt omega7 (-(x / 7) * omega9 x) x := by
  rw [omega7_fun_eq, omega9_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_step (d := 7) (by omega) x

theorem hasDerivAt_omega9_all (x : ℝ) :
    HasDerivAt omega9 (-(x / 9) * omega11 x) x := by
  rw [omega9_fun_eq, omega11_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_step (d := 9) (by omega) x

theorem hasDerivAt_omega11_all (x : ℝ) :
    HasDerivAt omega11 (-(x / 11) * omega13 x) x := by
  rw [omega11_fun_eq, omega13_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_step (d := 11) (by omega) x

theorem hasDerivAt_omega13_all (x : ℝ) :
    HasDerivAt omega13 (-(x / 13) * omega15 x) x := by
  rw [omega13_fun_eq, omega15_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_step (d := 13) (by omega) x

theorem hasDerivAt_sinc_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => Real.sinc (r * t))
      ((1 : ℝ) * (Real.cos (ρ * t) - Real.sinc (ρ * t)) / ρ) ρ := by
  simpa using TruthMines.Core.SphericalBesselProfiles.hasDerivAt_sinc_scale t hρ

theorem hasDerivAt_omega5_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => omega5 (r * t))
      ((3 : ℝ) * (Real.sinc (ρ * t) - omega5 (ρ * t)) / ρ) ρ := by
  have hfun : (fun r : ℝ => omega5 (r * t)) = fun r : ℝ => sphericalOmega 5 (r * t) := by
    funext r; exact omega5_eq_sphericalOmega (r * t)
  rw [hfun, omega5_eq_sphericalOmega, ← sphericalOmega_3_eq_sinc]
  simpa using hasDerivAt_sphericalOmega_scale (d := 5) (by omega) t hρ

theorem hasDerivAt_omega7_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => omega7 (r * t))
      ((5 : ℝ) * (omega5 (ρ * t) - omega7 (ρ * t)) / ρ) ρ := by
  have hfun : (fun r : ℝ => omega7 (r * t)) = fun r : ℝ => sphericalOmega 7 (r * t) := by
    funext r; exact omega7_eq_sphericalOmega (r * t)
  rw [hfun, omega7_eq_sphericalOmega, omega5_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (d := 7) (by omega) t hρ

theorem hasDerivAt_omega9_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => omega9 (r * t))
      ((7 : ℝ) * (omega7 (ρ * t) - omega9 (ρ * t)) / ρ) ρ := by
  have hfun : (fun r : ℝ => omega9 (r * t)) = fun r : ℝ => sphericalOmega 9 (r * t) := by
    funext r; exact omega9_eq_sphericalOmega (r * t)
  rw [hfun, omega9_eq_sphericalOmega, omega7_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (d := 9) (by omega) t hρ

theorem hasDerivAt_omega11_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => omega11 (r * t))
      ((9 : ℝ) * (omega9 (ρ * t) - omega11 (ρ * t)) / ρ) ρ := by
  have hfun : (fun r : ℝ => omega11 (r * t)) = fun r : ℝ => sphericalOmega 11 (r * t) := by
    funext r; exact omega11_eq_sphericalOmega (r * t)
  rw [hfun, omega11_eq_sphericalOmega, omega9_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (d := 11) (by omega) t hρ

theorem hasDerivAt_omega13_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ => omega13 (r * t))
      ((11 : ℝ) * (omega11 (ρ * t) - omega13 (ρ * t)) / ρ) ρ := by
  have hfun : (fun r : ℝ => omega13 (r * t)) = fun r : ℝ => sphericalOmega 13 (r * t) := by
    funext r; exact omega13_eq_sphericalOmega (r * t)
  rw [hfun, omega13_eq_sphericalOmega, omega11_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (d := 13) (by omega) t hρ

end

end TruthMines.UnitDistanceDensity13D

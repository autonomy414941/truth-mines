import TruthMines.Core.Geometry.SphericalBesselProfiles

/-!
# Nine-Dimensional Spherical Fourier Profiles `Ω₅..Ω₁₁`, Recurrences, and Alternating Envelopes

Specializes `TruthMines.Core.Geometry.SphericalBesselProfiles` to `Ω₅`, `Ω₇`, `Ω₉`, and `Ω₁₁` in
`ℝ⁹`, together with degrees 13–16 alternating Taylor polynomial enclosures for `sin` and `cos`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity9D

noncomputable section

open MeasureTheory Set
open TruthMines.Core.SphericalRotationalAverage
  (sphericalOmega sphericalOmega_zero sphericalOmega_neg abs_sphericalOmega_le_one
    continuous_sphericalOmega hasDerivAt_sphericalOmega_scale
    wallisIntegral wallisIntegral_one wallisIntegral_succ_succ)
open TruthMines.Core.SphericalBesselProfiles

/-- Five-dimensional spherical Fourier profile `Ω₅(x) = 3 (sin x - x cos x) / x³` (`Ω₅(0) = 1`). -/
def omega5 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 3 * (Real.sin x - x * Real.cos x) / x ^ 3

/-- Seven-dimensional spherical Fourier profile
`Ω₇(x) = 15 ((3 - x²) sin x - 3 x cos x) / x⁵` (`Ω₇(0) = 1`). -/
def omega7 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 5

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

@[simp] theorem omega5_zero : omega5 0 = 1 := by simp [omega5]
@[simp] theorem omega7_zero : omega7 0 = 1 := by simp [omega7]
@[simp] theorem omega9_zero : omega9 0 = 1 := by simp [omega9]
@[simp] theorem omega11_zero : omega11 0 = 1 := by simp [omega11]

theorem omega5_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega5 x = 3 * (Real.sin x - x * Real.cos x) / x ^ 3 := by simp [omega5, hx]

theorem omega7_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega7 x = 15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 5 := by simp [omega7, hx]

theorem omega9_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega9 x = 105 * ((15 - 6 * x ^ 2) * Real.sin x - (15 * x - x ^ 3) * Real.cos x) / x ^ 7 := by
  simp [omega9, hx]

theorem omega11_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    omega11 x =
      945 * ((105 - 45 * x ^ 2 + x ^ 4) * Real.sin x - (105 * x - 10 * x ^ 3) * Real.cos x) / x ^ 9 := by
  simp [omega11, hx]

theorem omega5_eq_sphericalOmega (x : ℝ) : omega5 x = sphericalOmega 5 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega5_zero, sphericalOmega_zero]
  · rw [omega5_of_ne_zero hx, sphericalOmega_5_eq hx]

theorem omega7_eq_sphericalOmega (x : ℝ) : omega7 x = sphericalOmega 7 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega7_zero, sphericalOmega_zero]
  · rw [omega7_of_ne_zero hx, sphericalOmega_7_eq hx]

theorem omega9_eq_sphericalOmega (x : ℝ) : omega9 x = sphericalOmega 9 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega9_zero, sphericalOmega_zero]
  · rw [omega9_of_ne_zero hx, sphericalOmega_9_eq hx]; ring

theorem omega11_eq_sphericalOmega (x : ℝ) : omega11 x = sphericalOmega 11 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega11_zero, sphericalOmega_zero]
  · rw [omega11_of_ne_zero hx, sphericalOmega_11_eq hx]; ring

private theorem omega5_fun_eq : omega5 = sphericalOmega 5 := funext omega5_eq_sphericalOmega
private theorem omega7_fun_eq : omega7 = sphericalOmega 7 := funext omega7_eq_sphericalOmega
private theorem omega9_fun_eq : omega9 = sphericalOmega 9 := funext omega9_eq_sphericalOmega
private theorem omega11_fun_eq : omega11 = sphericalOmega 11 := funext omega11_eq_sphericalOmega

theorem omega5_neg (x : ℝ) : omega5 (-x) = omega5 x := by
  rw [omega5_eq_sphericalOmega, omega5_eq_sphericalOmega, sphericalOmega_neg]

theorem omega5_eq_integral (x : ℝ) :
    omega5 x = (3 / 4 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * Real.cos (x * u) := by
  rw [omega5_eq_sphericalOmega, sphericalOmega_eq_ultraspherical_integral 1 x]
  have hW : wallisIntegral 3 = 4 / 3 := by
    simp only [wallisIntegral_succ_succ, wallisIntegral_one]; norm_num
  simp only [pow_one, hW]; norm_num

theorem omega7_eq_integral (x : ℝ) :
    omega7 x = (15 / 16 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * Real.cos (x * u) := by
  rw [omega7_eq_sphericalOmega, sphericalOmega_eq_ultraspherical_integral 2 x]
  have hW : wallisIntegral 5 = 16 / 15 := by
    simp only [wallisIntegral_succ_succ, wallisIntegral_one]; norm_num
  rw [hW]; norm_num

theorem omega9_eq_integral (x : ℝ) :
    omega9 x = (35 / 32 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * Real.cos (x * u) := by
  rw [omega9_eq_sphericalOmega, sphericalOmega_eq_ultraspherical_integral 3 x]
  have hW : wallisIntegral 7 = 32 / 35 := by
    simp only [wallisIntegral_succ_succ, wallisIntegral_one]; norm_num
  rw [hW]; norm_num

theorem omega11_eq_integral (x : ℝ) :
    omega11 x = (315 / 256 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * Real.cos (x * u) := by
  rw [omega11_eq_sphericalOmega, sphericalOmega_eq_ultraspherical_integral 4 x]
  have hW : wallisIntegral 9 = 256 / 315 := by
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

theorem abs_omega5_le_tail {x : ℝ} (hx : 0 < x) :
    |omega5 x| ≤ 3 * (x + 1) / x ^ 3 := by
  rw [omega5_eq_sphericalOmega]; exact abs_sphericalOmega_5_le_tail hx

theorem abs_omega9_le_tail {x : ℝ} (hx : 0 < x) :
    |omega9 x| ≤ 105 * (x ^ 3 + 6 * x ^ 2 + 15 * x + 15) / x ^ 7 := by
  rw [omega9_eq_sphericalOmega]; exact abs_sphericalOmega_9_le_tail hx

theorem abs_omega11_le_tail {x : ℝ} (hx : 0 < x) :
    |omega11 x| ≤ 945 * (x ^ 4 + 10 * x ^ 3 + 45 * x ^ 2 + 105 * x + 105) / x ^ 9 := by
  rw [omega11_eq_sphericalOmega]; exact abs_sphericalOmega_11_le_tail hx

/-! ## Derivatives, Scale-Derivative Ladder, and Three-Term Recurrences -/

theorem hasDerivAt_sinc_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.sinc ((Real.cos x - Real.sinc x) / x) x :=
  TruthMines.Core.SphericalBesselProfiles.hasDerivAt_sinc_ne_zero hx

theorem hasDerivAt_sinc_omega5 {x : ℝ} (_hx : x ≠ 0) :
    HasDerivAt Real.sinc (-(x / 3) * omega5 x) x := by
  have hfun : Real.sinc = sphericalOmega 3 := funext fun u => (sphericalOmega_3_eq_sinc u).symm
  rw [hfun, omega5_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_step (d := 3) (by omega) x

theorem hasDerivAt_omega5_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega5 (3 * (Real.sinc x - omega5 x) / x) x := by
  rw [omega5_fun_eq, ← sphericalOmega_3_eq_sinc]
  simpa using hasDerivAt_sphericalOmega_ne_zero (d := 5) (by omega) hx

theorem hasDerivAt_omega5_omega7 {x : ℝ} (_hx : x ≠ 0) :
    HasDerivAt omega5 (-(x / 5) * omega7 x) x := by
  rw [omega5_fun_eq, omega7_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_step (d := 5) (by omega) x

theorem hasDerivAt_omega7_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega7 (5 * (omega5 x - omega7 x) / x) x := by
  rw [omega7_fun_eq, omega5_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_ne_zero (d := 7) (by omega) hx

theorem hasDerivAt_omega9_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega9 (7 * (omega7 x - omega9 x) / x) x := by
  rw [omega9_fun_eq, omega7_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_ne_zero (d := 9) (by omega) hx

theorem hasDerivAt_omega11_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega11 (9 * (omega9 x - omega11 x) / x) x := by
  rw [omega11_fun_eq, omega9_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_ne_zero (d := 11) (by omega) hx

theorem hasDerivAt_sinc_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.sinc (s * t))
      ((Real.cos (ρ * t) - Real.sinc (ρ * t)) / ρ) ρ :=
  TruthMines.Core.SphericalBesselProfiles.hasDerivAt_sinc_scale t hρ

theorem hasDerivAt_omega5_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega5 (s * t))
      (3 * (Real.sinc (ρ * t) - omega5 (ρ * t)) / ρ) ρ := by
  have hfun : (fun s : ℝ => omega5 (s * t)) = fun s : ℝ => sphericalOmega 5 (s * t) := by
    funext s; exact omega5_eq_sphericalOmega (s * t)
  rw [hfun, omega5_eq_sphericalOmega, ← sphericalOmega_3_eq_sinc]
  simpa using hasDerivAt_sphericalOmega_scale (d := 5) (by omega) t hρ

theorem hasDerivAt_omega7_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega7 (s * t))
      (5 * (omega5 (ρ * t) - omega7 (ρ * t)) / ρ) ρ := by
  have hfun : (fun s : ℝ => omega7 (s * t)) = fun s : ℝ => sphericalOmega 7 (s * t) := by
    funext s; exact omega7_eq_sphericalOmega (s * t)
  rw [hfun, omega7_eq_sphericalOmega, omega5_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (d := 7) (by omega) t hρ

theorem hasDerivAt_omega9_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega9 (s * t))
      (7 * (omega7 (ρ * t) - omega9 (ρ * t)) / ρ) ρ := by
  have hfun : (fun s : ℝ => omega9 (s * t)) = fun s : ℝ => sphericalOmega 9 (s * t) := by
    funext s; exact omega9_eq_sphericalOmega (s * t)
  rw [hfun, omega9_eq_sphericalOmega, omega7_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (d := 9) (by omega) t hρ

theorem hasDerivAt_omega11_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega11 (s * t))
      (9 * (omega9 (ρ * t) - omega11 (ρ * t)) / ρ) ρ := by
  have hfun : (fun s : ℝ => omega11 (s * t)) = fun s : ℝ => sphericalOmega 11 (s * t) := by
    funext s; exact omega11_eq_sphericalOmega (s * t)
  rw [hfun, omega11_eq_sphericalOmega, omega9_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (d := 11) (by omega) t hρ

theorem hasDerivAt_omega7_eq_omega9 {x : ℝ} (_hx : x ≠ 0) :
    HasDerivAt omega7 (-(x / 7) * omega9 x) x := by
  rw [omega7_fun_eq, omega9_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_step (d := 7) (by omega) x

theorem hasDerivAt_omega9_eq_omega11 {x : ℝ} (_hx : x ≠ 0) :
    HasDerivAt omega9 (-(x / 9) * omega11 x) x := by
  rw [omega9_fun_eq, omega11_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_step (d := 9) (by omega) x

theorem sinc_eq_omega5_sub_omega7 (x : ℝ) :
    Real.sinc x = omega5 x - x ^ 2 / 15 * omega7 x := by
  rw [← sphericalOmega_3_eq_sinc, omega5_eq_sphericalOmega, omega7_eq_sphericalOmega]
  have h := sphericalOmega_sub_eq (d := 5) (by omega) x
  norm_num at h
  linarith

theorem omega5_eq_omega7_sub_omega9 (x : ℝ) :
    omega5 x = omega7 x - x ^ 2 / 35 * omega9 x := by
  rw [omega5_eq_sphericalOmega, omega7_eq_sphericalOmega, omega9_eq_sphericalOmega]
  have h := sphericalOmega_sub_eq (d := 7) (by omega) x
  norm_num at h
  linarith

theorem omega7_eq_omega9_sub_omega11 (x : ℝ) :
    omega7 x = omega9 x - x ^ 2 / 63 * omega11 x := by
  rw [omega7_eq_sphericalOmega, omega9_eq_sphericalOmega, omega11_eq_sphericalOmega]
  have h := sphericalOmega_sub_eq (d := 9) (by omega) x
  norm_num at h
  linarith

/-! ## Alternating Trigonometric Taylor Envelopes (Degrees 2 to 16) -/

theorem one_sub_sq_div_two_le_cos (z : ℝ) : 1 - z ^ 2 / 2 ≤ Real.cos z :=
  TruthMines.Core.SphericalBesselProfiles.one_sub_sq_div_two_le_cos z

theorem sin_ge_deg3 {z : ℝ} (hz : 0 ≤ z) : z - z ^ 3 / 6 ≤ Real.sin z :=
  TruthMines.Core.SphericalBesselProfiles.sin_ge_deg3 hz

theorem cos_le_one_sub_sq_add_pow_four (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 :=
  TruthMines.Core.SphericalBesselProfiles.cos_le_one_sub_sq_add_pow_four z

theorem sin_le_deg5 {z : ℝ} (hz : 0 ≤ z) : Real.sin z ≤ z - z ^ 3 / 6 + z ^ 5 / 120 :=
  TruthMines.Core.SphericalBesselProfiles.sin_le_deg5 hz

theorem cos_ge_deg6 (z : ℝ) :
    1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 ≤ Real.cos z :=
  TruthMines.Core.SphericalBesselProfiles.cos_ge_deg6 z

theorem sin_ge_deg7 {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 ≤ Real.sin z :=
  TruthMines.Core.SphericalBesselProfiles.sin_ge_deg7 hz

theorem cos_le_deg8 (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 :=
  TruthMines.Core.SphericalBesselProfiles.cos_le_deg8 z

theorem sin_le_deg9 {z : ℝ} (hz : 0 ≤ z) :
    Real.sin z ≤ z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 :=
  TruthMines.Core.SphericalBesselProfiles.sin_le_deg9 hz

theorem cos_ge_deg10 (z : ℝ) :
    1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800 ≤
      Real.cos z :=
  TruthMines.Core.SphericalBesselProfiles.cos_ge_deg10 z

theorem sin_ge_deg11 {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 - z ^ 11 / 39916800 ≤
      Real.sin z :=
  TruthMines.Core.SphericalBesselProfiles.sin_ge_deg11 hz

theorem cos_le_deg12 (z : ℝ) :
    Real.cos z ≤
      1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800 +
        z ^ 12 / 479001600 :=
  TruthMines.Core.SphericalBesselProfiles.cos_le_deg12 z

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

/-! ## Quadratic-Quartic Envelopes and Continuity -/

theorem omega5_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 10 ≤ omega5 x ∧ omega5 x ≤ 1 - x ^ 2 / 10 + x ^ 4 / 280 := by
  rw [omega5_eq_sphericalOmega]
  have h := sphericalOmega_quadratic_quartic_bounds (d := 5) (by omega) x
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem omega7_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 14 ≤ omega7 x ∧ omega7 x ≤ 1 - x ^ 2 / 14 + x ^ 4 / 504 := by
  rw [omega7_eq_sphericalOmega]
  have h := sphericalOmega_quadratic_quartic_bounds (d := 7) (by omega) x
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem omega9_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 18 ≤ omega9 x ∧ omega9 x ≤ 1 - x ^ 2 / 18 + x ^ 4 / 792 := by
  rw [omega9_eq_sphericalOmega]
  have h := sphericalOmega_quadratic_quartic_bounds (d := 9) (by omega) x
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem omega11_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 22 ≤ omega11 x ∧ omega11 x ≤ 1 - x ^ 2 / 22 + x ^ 4 / 1144 := by
  rw [omega11_eq_sphericalOmega]
  have h := sphericalOmega_quadratic_quartic_bounds (d := 11) (by omega) x
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem continuous_omega5 : Continuous omega5 := by
  rw [omega5_fun_eq]; exact continuous_sphericalOmega 5

theorem continuous_omega7 : Continuous omega7 := by
  rw [omega7_fun_eq]; exact continuous_sphericalOmega 7

theorem continuous_omega9 : Continuous omega9 := by
  rw [omega9_fun_eq]; exact continuous_sphericalOmega 9

theorem continuous_omega11 : Continuous omega11 := by
  rw [omega11_fun_eq]; exact continuous_sphericalOmega 11

end

end TruthMines.UnitDistanceDensity9D

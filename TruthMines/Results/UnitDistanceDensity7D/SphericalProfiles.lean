module

public import TruthMines.Core.Geometry.SphericalBesselProfiles

/-!
# Seven-Dimensional Spherical Fourier Profiles `Ω₅`, `Ω₇`, Derivative Ladder, and Taylor Bounds

Specializes `TruthMines.Core.Geometry.SphericalBesselProfiles` to `Ω₅` and `Ω₇` in `ℝ⁷`:

* `omega5 x = 3 * (sin x - x * cos x) / x³` (`omega5 0 = 1`),
* `omega7 x = 15 * ((3 - x²) * sin x - 3 * x * cos x) / x⁵` (`omega7 0 = 1`),

providing the ultraspherical integral representations, uniform and asymptotic bounds, scale
derivatives, global second-order Taylor remainder bounds, and quadratic-quartic envelopes.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity7D

noncomputable section

open MeasureTheory Set
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (sphericalOmega sphericalOmega_zero abs_sphericalOmega_le_one hasDerivAt_sphericalOmega_scale
    wallisIntegral wallisIntegral_one wallisIntegral_succ_succ)
open TruthMines.Core.Geometry.SphericalBesselProfiles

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

theorem omega5_eq_sphericalOmega (x : ℝ) : omega5 x = sphericalOmega 5 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega5_zero, sphericalOmega_zero]
  · rw [omega5_of_ne_zero hx, sphericalOmega_5_eq hx]

theorem omega7_eq_sphericalOmega (x : ℝ) : omega7 x = sphericalOmega 7 x := by
  by_cases hx : x = 0
  · subst hx; rw [omega7_zero, sphericalOmega_zero]
  · rw [omega7_of_ne_zero hx, sphericalOmega_7_eq hx]

private theorem omega5_fun_eq : omega5 = sphericalOmega 5 := funext omega5_eq_sphericalOmega
private theorem omega7_fun_eq : omega7 = sphericalOmega 7 := funext omega7_eq_sphericalOmega

theorem sinc_eq_integral (x : ℝ) :
    Real.sinc x = (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Real.cos (x * u) := by
  rw [← sphericalOmega_3_eq_sinc, sphericalOmega_eq_ultraspherical_integral 0 x]
  simp [wallisIntegral_one]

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

theorem abs_omega5_le_one (x : ℝ) : |omega5 x| ≤ 1 := by
  rw [omega5_eq_sphericalOmega]; exact abs_sphericalOmega_le_one 5 x

theorem abs_omega7_le_one (x : ℝ) : |omega7 x| ≤ 1 := by
  rw [omega7_eq_sphericalOmega]; exact abs_sphericalOmega_le_one 7 x

theorem abs_sinc_le_inv {x : ℝ} (hx : 0 < x) : |Real.sinc x| ≤ 1 / x :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.abs_sinc_le_inv hx

theorem abs_omega5_le_tail {x : ℝ} (hx : 0 < x) :
    |omega5 x| ≤ 3 * (x + 1) / x ^ 3 := by
  rw [omega5_eq_sphericalOmega]; exact abs_sphericalOmega_5_le_tail hx

theorem abs_omega7_le_tail {x : ℝ} (hx : 0 < x) :
    |omega7 x| ≤ 15 * (x ^ 2 + 3 * x + 3) / x ^ 5 := by
  rw [omega7_eq_sphericalOmega]; exact abs_sphericalOmega_7_le_tail hx

/-! ## Derivatives and Radial Scale-Derivative Ladder -/

theorem hasDerivAt_sinc_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.sinc ((Real.cos x - Real.sinc x) / x) x :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.hasDerivAt_sinc_ne_zero hx

theorem hasDerivAt_omega5_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega5 (3 * (Real.sinc x - omega5 x) / x) x := by
  rw [omega5_fun_eq, ← sphericalOmega_3_eq_sinc]
  simpa using hasDerivAt_sphericalOmega_ne_zero (d := 5) (by omega) hx

theorem hasDerivAt_omega7_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt omega7 (5 * (omega5 x - omega7 x) / x) x := by
  rw [omega7_fun_eq, omega5_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_ne_zero (d := 7) (by omega) hx

theorem hasDerivAt_sinc_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.sinc (s * t))
      ((Real.cos (ρ * t) - Real.sinc (ρ * t)) / ρ) ρ :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.hasDerivAt_sinc_scale t hρ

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

/-! ## Global Second-Order Taylor Remainder and Quadratic-Quartic Envelopes -/

theorem abs_sinc_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |Real.sinc y - Real.sinc y₀ - ((Real.cos y₀ - Real.sinc y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 6 :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.abs_sinc_taylor1_sub_le hy₀ y

theorem abs_omega5_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |omega5 y - omega5 y₀ - (3 * (Real.sinc y₀ - omega5 y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 10 := by
  rw [omega5_eq_sphericalOmega, omega5_eq_sphericalOmega, ← sphericalOmega_3_eq_sinc]
  have h := abs_sphericalOmega_taylor1_sub_le_of_ne_zero (d := 5) (by omega) hy₀ y
  norm_num at h
  exact h

theorem abs_omega7_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |omega7 y - omega7 y₀ - (5 * (omega5 y₀ - omega7 y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 14 := by
  rw [omega7_eq_sphericalOmega, omega7_eq_sphericalOmega, omega5_eq_sphericalOmega]
  have h := abs_sphericalOmega_taylor1_sub_le_of_ne_zero (d := 7) (by omega) hy₀ y
  norm_num at h
  exact h

theorem sinc_quadratic_quartic_bounds (x : ℝ) :
    1 - x ^ 2 / 6 ≤ Real.sinc x ∧ Real.sinc x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
  rw [← sphericalOmega_3_eq_sinc]
  have h := sphericalOmega_quadratic_quartic_bounds (d := 3) (by omega) x
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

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

end

end TruthMines.Results.UnitDistanceDensity7D

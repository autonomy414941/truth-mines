module

public import TruthMines.Core.Geometry.SphericalBesselProfiles

/-!
# Eleven-Dimensional Spherical Fourier Profiles `Ω₅..Ω₁₁`, Taylor Bounds, and Decay Envelopes

Specializes `TruthMines.Core.Geometry.SphericalBesselProfiles` to `Ω₅`, `Ω₇`, `Ω₉`, and `Ω₁₁` in
`ℝ¹¹`, together with the `1 / y_lo²` second-order Taylor remainder decay bounds used by
`IntervalSoundness`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity11D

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

theorem abs_sinc_le_inv {x : ℝ} (hx : 0 < x) : |Real.sinc x| ≤ 1 / x :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.abs_sinc_le_inv hx

theorem abs_omega5_le_tail {x : ℝ} (hx : 0 < x) :
    |omega5 x| ≤ 3 * (x + 1) / x ^ 3 := by
  rw [omega5_eq_sphericalOmega]; exact abs_sphericalOmega_5_le_tail hx

theorem abs_omega7_le_tail {x : ℝ} (hx : 0 < x) :
    |omega7 x| ≤ 15 * (x ^ 2 + 3 * x + 3) / x ^ 5 := by
  rw [omega7_eq_sphericalOmega]; exact abs_sphericalOmega_7_le_tail hx

theorem abs_omega9_le_tail {x : ℝ} (hx : 0 < x) :
    |omega9 x| ≤ 105 * (x ^ 3 + 6 * x ^ 2 + 15 * x + 15) / x ^ 7 := by
  rw [omega9_eq_sphericalOmega]; exact abs_sphericalOmega_9_le_tail hx

theorem abs_omega11_le_tail {x : ℝ} (hx : 0 < x) :
    |omega11 x| ≤ 945 * (x ^ 4 + 10 * x ^ 3 + 45 * x ^ 2 + 105 * x + 105) / x ^ 9 := by
  rw [omega11_eq_sphericalOmega]; exact abs_sphericalOmega_11_le_tail hx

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

theorem abs_omega9_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |omega9 y - omega9 y₀ - (7 * (omega7 y₀ - omega9 y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 18 := by
  rw [omega9_eq_sphericalOmega, omega9_eq_sphericalOmega, omega7_eq_sphericalOmega]
  have h := abs_sphericalOmega_taylor1_sub_le_of_ne_zero (d := 9) (by omega) hy₀ y
  norm_num at h
  exact h

theorem abs_omega11_taylor1_sub_le {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (y : ℝ) :
    |omega11 y - omega11 y₀ - (9 * (omega9 y₀ - omega11 y₀) / y₀) * (y - y₀)| ≤
      (y - y₀) ^ 2 / 22 := by
  rw [omega11_eq_sphericalOmega, omega11_eq_sphericalOmega, omega9_eq_sphericalOmega]
  have h := abs_sphericalOmega_taylor1_sub_le_of_ne_zero (d := 11) (by omega) hy₀ y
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

/-! ## Decaying Second-Order Taylor Remainder Bounds for Large `y_lo` -/

theorem abs_taylor1_of_deriv2_le {f f' f'' : ℝ → ℝ} {y_lo y₀ y M : ℝ}
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y)
    (hdf : ∀ z : ℝ, y_lo ≤ z → HasDerivAt f (f' z) z)
    (hdf' : ∀ z : ℝ, y_lo ≤ z → HasDerivAt f' (f'' z) z)
    (hbnd : ∀ z : ℝ, y_lo ≤ z → |f'' z| ≤ M) :
    |f y - f y₀ - f' y₀ * (y - y₀)| ≤ (M / 2) * (y - y₀) ^ 2 :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.abs_taylor1_of_deriv2_le hy₀ hy hdf hdf' hbnd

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

end TruthMines.Results.UnitDistanceDensity11D

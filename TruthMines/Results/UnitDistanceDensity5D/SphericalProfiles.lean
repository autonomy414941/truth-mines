module

public import TruthMines.Core.Geometry.SphericalBesselProfiles
public import TruthMines.Results.UnitDistanceDensity5D.Statement

/-!
# Five-Dimensional Spherical Fourier Profile `Ω₅`, Derivative Ladder, and Alternating Envelopes

Develops the analytic properties of `omega5` (defined in `Statement.lean`) and `omega7`
(`omega7 x = 15 * ((3 - x²) * sin x - 3 * x * cos x) / x⁵`, `omega7 0 = 1`) via
`TruthMines.Core.Geometry.SphericalBesselProfiles` in `ℝ⁵`,

together with the 5D-specific unboundedness of the third radial scale derivative `-x * sin x`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity5D

noncomputable section

open MeasureTheory Set
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (sphericalOmega sphericalOmega_zero sphericalOmega_neg abs_sphericalOmega_le_one
    continuous_sphericalOmega hasDerivAt_sphericalOmega_scale
    wallisIntegral wallisIntegral_one wallisIntegral_succ_succ)
open TruthMines.Core.Geometry.SphericalBesselProfiles

/-- Seven-dimensional spherical Fourier profile
`Ω₇(x) = 15 ((3 - x²) sin x - 3 x cos x) / x⁵` (`Ω₇(0) = 1`), governing `Ω₅'(x) = -(x / 5) Ω₇(x)`. -/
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

theorem abs_omega5_le_one (x : ℝ) : |omega5 x| ≤ 1 := by
  rw [omega5_eq_sphericalOmega]; exact abs_sphericalOmega_le_one 5 x

theorem abs_omega7_le_one (x : ℝ) : |omega7 x| ≤ 1 := by
  rw [omega7_eq_sphericalOmega]; exact abs_sphericalOmega_le_one 7 x

theorem abs_omega5_le_tail {x : ℝ} (hx : 0 < x) :
    |omega5 x| ≤ 3 * (x + 1) / x ^ 3 := by
  rw [omega5_eq_sphericalOmega]; exact abs_sphericalOmega_5_le_tail hx

/-! ## Derivatives, Scale-Derivative Ladder, and Third-Derivative Unboundedness -/

theorem hasDerivAt_sinc_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.sinc ((Real.cos x - Real.sinc x) / x) x :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.hasDerivAt_sinc_ne_zero hx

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

theorem one_sub_sq_div_two_le_cos (z : ℝ) : 1 - z ^ 2 / 2 ≤ Real.cos z :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.one_sub_sq_div_two_le_cos z

theorem sin_ge_deg3 {z : ℝ} (hz : 0 ≤ z) : z - z ^ 3 / 6 ≤ Real.sin z :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.sin_ge_deg3 hz

theorem cos_le_one_sub_sq_add_pow_four (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.cos_le_one_sub_sq_add_pow_four z

theorem sin_le_deg5 {z : ℝ} (hz : 0 ≤ z) : Real.sin z ≤ z - z ^ 3 / 6 + z ^ 5 / 120 :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.sin_le_deg5 hz

theorem cos_ge_deg6 (z : ℝ) :
    1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 ≤ Real.cos z :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.cos_ge_deg6 z

theorem sin_ge_deg7 {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 ≤ Real.sin z :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.sin_ge_deg7 hz

theorem cos_le_deg8 (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.cos_le_deg8 z

theorem sin_le_deg9 {z : ℝ} (hz : 0 ≤ z) :
    Real.sin z ≤ z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.sin_le_deg9 hz

theorem cos_ge_deg10 (z : ℝ) :
    1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800 ≤
      Real.cos z :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.cos_ge_deg10 z

theorem sin_ge_deg11 {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 - z ^ 11 / 39916800 ≤
      Real.sin z :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.sin_ge_deg11 hz

theorem cos_le_deg12 (z : ℝ) :
    Real.cos z ≤
      1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800 +
        z ^ 12 / 479001600 :=
  TruthMines.Core.Geometry.SphericalBesselProfiles.cos_le_deg12 z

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

theorem continuous_omega5 : Continuous omega5 := by
  rw [omega5_fun_eq]; exact continuous_sphericalOmega 5

theorem continuous_omega7 : Continuous omega7 := by
  rw [omega7_fun_eq]; exact continuous_sphericalOmega 7

end

end TruthMines.Results.UnitDistanceDensity5D

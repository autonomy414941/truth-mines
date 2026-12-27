module

public import TruthMines.Results.OptimalMatrixOrbitDimension.DiameterPath
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Quantitative oscillation of the antipodal chord -/

@[expose] public section

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Conditions inherited by the restriction of a normalized orbit embedding
to a rank-one two-plane. The mass parameter is the allowed relative excess
over the optimal distortion. -/
structure PlaneBounds (g : ℝ → H) (e : ℝ) : Prop where
  periodic : Function.Periodic g π
  speed : ∀ t d, 0 ≤ d → ‖g t - g (t+d)‖ ≤ d
  diameter : ∀ t, 1/(1+e) ≤ ‖diameterPath g t‖

theorem PlaneBounds.sine_error {g : ℝ → H} {e : ℝ} (p : PlaneBounds g e) (he : 0 ≤ e)
    (t d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ π/2) :
    |sin (angle (diameterPath g t) (diameterPath g (t+d))/2) - sin d| ≤ 2*e := by
  have h := diameterPath_angle_bound he p.periodic p.speed p.diameter t d hd hd'
  refine (Real.abs_sin_sub_sin_le _ _).trans (abs_le.mpr ⟨?_,?_⟩) <;>
    nlinarith [h.1,h.2,mul_nonneg he (show 0 ≤ 4-π by linarith [Real.pi_lt_four])]

private theorem sine_nonneg_angle_half (x y : H) : 0 ≤ sin (angle x y/2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [angle_nonneg x y])
    (by linarith [angle_le_pi x y,Real.pi_pos])

theorem PlaneBounds.diameter_size {g : ℝ → H} {a : ℝ} (p : PlaneBounds g (a^3))
    (ha : 0 < a) (ha' : a ≤ 1/16) (t : ℝ) :
    ‖diameterPath g t‖ ≤ 1+12*a^2 := by
  let h := diameterPath g
  have hsa := p.sine_error (by positivity) t a ha.le (by linarith [Real.pi_gt_three])
  let x := sin (angle (h t) (h (t+a))/2)
  have hx0 : 0 ≤ x := sine_nonneg_angle_half _ _
  have hx : a*(1-3*a^2) ≤ x := by
    dsimp only [x,h]
    nlinarith [abs_le.mp hsa, (abs_le.mp hsa).1, Real.sin_ge_sub_cube ha.le]
  have hfactor : 0 < 1-3*a^2 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')]
  have hch := diameterPath_step g t a a (fun s => p.speed s a ha.le)
  have hsq : ‖h t-h (t+a)‖^2 ≤ (2*a)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hch
  rw [polar_chord_sq] at hsq
  have hmass : ‖h t‖ * ‖h (t+a)‖ * x^2 ≤ a^2 := by
    dsimp only [x]
    nlinarith [sq_nonneg (‖h t‖-‖h (t+a)‖)]
  have hx2 := (sq_le_sq₀ (mul_nonneg ha.le hfactor.le) hx0).mpr hx
  have hmass' : ‖h t‖ * (1/(1+a^3)) * ((a*(1-3*a^2))^2) ≤ a^2 := by
    refine le_trans ?_ hmass
    exact mul_le_mul (mul_le_mul_of_nonneg_left (p.diameter (t+a)) (norm_nonneg _))
      hx2 (sq_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hn : 0 < 1 + a^3 := by positivity
  have hh : ‖h t‖ * (1-3*a^2)^2 ≤ 1+a^3 := by
    apply (mul_le_mul_iff_right₀ (show 0 < a^2 by positivity)).mp
    field_simp [hn.ne'] at hmass'
    nlinarith only [hmass']
  have hs : 1 + a^3 ≤ (1+12*a^2)*(1-3*a^2)^2 := by
    have ha2 : a^2 ≤ 1/256 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')]
    have hsmall : a^3 ≤ a^2/16 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha')]
    have hquart : a^4 ≤ a^2/256 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha2)]
    nlinarith [sq_nonneg (a^3),sq_nonneg a]
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hfactor)).mp (hh.trans hs)

end TruthMines.Results.OptimalMatrixOrbitDimension

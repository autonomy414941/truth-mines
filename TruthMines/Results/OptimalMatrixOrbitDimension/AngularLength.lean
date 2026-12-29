module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-! # Angular length control from chord and radial bounds -/

@[expose] public section

open Filter Real InnerProductGeometry
open scoped Topology RealInnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem polar_chord_sq (x y : H) :
    ‖x - y‖ ^ 2 = (‖x‖ - ‖y‖) ^ 2 +
      4 * (‖x‖ * ‖y‖) * Real.sin (angle x y / 2) ^ 2 := by
  rw [norm_sub_sq_real, ← cos_angle_mul_norm_mul_norm]
  have hc := Real.cos_two_mul_eq_one_sub (angle x y / 2)
  rw [show 2 * (angle x y / 2) = angle x y by ring] at hc
  rw [hc]
  ring

private theorem arcsin_ratio_limit :
    Tendsto (fun t : ℝ => Real.arcsin t / t) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  simpa [slope_fun_def_field] using hd.tendsto_slope

theorem angle_le_local {R δ : ℝ} (hR : 0 < R) {x y : H} (hx : R ≤ ‖x‖)
    (hy : R ≤ ‖y‖) (_hδ : 0 ≤ δ) (hxy : ‖x - y‖ ≤ 2 * R * δ) :
    angle x y ≤ 2 * Real.arcsin δ := by
  have hsin : 0 ≤ sin (angle x y / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [angle_nonneg x y]) (by linarith [angle_le_pi x y,Real.pi_pos])
  have hp : R * R ≤ ‖x‖ * ‖y‖ := mul_le_mul hx hy hR.le (norm_nonneg x)
  have h1 := mul_le_mul_of_nonneg_right hp (sq_nonneg (sin (angle x y / 2)))
  have h2 : (2 * R * sin (angle x y / 2)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [polar_chord_sq]; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have h3 : 2 * R * sin (angle x y / 2) ≤ ‖x-y‖ := by
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h2
  have h4 : sin (angle x y / 2) ≤ δ := by nlinarith
  have h5 := Real.arcsin_le_arcsin h4
  rw [Real.arcsin_sin (by linarith [angle_nonneg x y,Real.pi_pos])
    (by linarith [angle_le_pi x y])] at h5
  linarith

/-- Subdivision recovers the sharp Euclidean speed in spherical angle;
no differentiability or Fourier expansion of the path is needed. -/
theorem angle_le_of_chords {R : ℝ} (hR : 0 < R) (h : ℝ → H)
    (hn : ∀ t, R ≤ ‖h t‖)
    (hc : ∀ t δ, 0 ≤ δ → ‖h t - h (t+δ)‖ ≤ 2 * R * δ)
    (t d : ℝ) (hd : 0 ≤ d) : angle (h t) (h (t+d)) ≤ 2*d := by
  rcases hd.eq_or_lt with hd | hd
  · subst d
    simp [angle_self (norm_pos_iff.mp (hR.trans_le (hn t)))]
  have step (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
      angle (h t) (h (t + n * δ)) ≤ n * (2 * arcsin δ) := by
    induction n with
    | zero =>
      simp [angle_self (norm_pos_iff.mp (hR.trans_le (hn t)))]
    | succ n ih =>
      have ha := angle_le_local hR (hn (t+n*δ)) (hn ((t+n*δ)+δ)) hδ
        (hc (t+n*δ) δ hδ)
      have tr := angle_le_angle_add_angle (h t) (h (t+n*δ)) (h ((t+n*δ)+δ))
      simp only [Nat.cast_succ, add_mul, one_mul, ← add_assoc]; linarith
  have small : Tendsto (fun n : ℕ => d / (n : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat d, by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
      exact div_ne_zero hd.ne' (by exact_mod_cast hn'.ne')⟩
  have lim := (arcsin_ratio_limit.comp small).const_mul (2*d)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds) (by simpa using lim)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hdn : 0 ≤ d / (n : ℝ) := by positivity
  have hh := step (d/n) hdn n
  rw [show (n : ℝ)*(d/n) = d by field_simp] at hh
  convert hh using 1; field_simp [hn0, hd.ne']

end TruthMines.Results.OptimalMatrixOrbitDimension

module

public import TruthMines.Results.OptimalMatrixOrbitDimension.ShellStepBounds

/-! # Quadratic oscillation on short arcs and near-constant shell midpoints -/

@[expose] public section

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def midpointSum (g : ℝ → H) (t : ℝ) : H := g t + g (t+π/2)

theorem PlaneBounds.midpoint_step {g : ℝ → H} {a : ℝ} (p : PlaneBounds g (a^3))
    (ha : 0 < a) (ha' : a ≤ 1/16) (t d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ a) :
    ‖midpointSum g t - midpointSum g (t+d)‖ ≤ 6*a^2 := by
  let h := diameterPath g
  let q : ℝ := 1/(1+a^3)
  let u := sin (angle (h t) (h (t+d))/2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hu : 0 ≤ u := sin_nonneg_of_nonneg_of_le_pi (by linarith [angle_nonneg (h t) (h (t+d))])
    (by linarith [angle_le_pi (h t) (h (t+d)),Real.pi_pos])
  have hse := p.sine_error (by positivity) t d hd (by linarith [pi_gt_three])
  have hpow := pow_le_pow_left₀ hd hd' 3
  have hu' : d-3*a^3 ≤ u := by
    dsimp only [u,h]
    nlinarith [(abs_le.mp hse).1, sin_ge_sub_cube hd, pow_nonneg ha.le 3]
  have hqu : d-4*a^3 ≤ q*u := by
    dsimp [q]; rw [one_div,← div_eq_inv_mul]
    apply (le_div_iff₀ (show 0 < 1+a^3 by positivity)).mpr
    nlinarith [mul_nonneg (pow_nonneg ha.le 3) (show 0 ≤ 1-d by linarith), sq_nonneg (a^3)]
  have hnorm : 2*q*u ≤ ‖h t - h (t+d)‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [polar_chord_sq]
    have hm : q*q ≤ ‖h t‖*‖h (t+d)‖ :=
      mul_le_mul (p.diameter t) (p.diameter (t+d)) hq.le (norm_nonneg _)
    have hm' := mul_le_mul_of_nonneg_right hm (sq_nonneg u)
    change (2*q*u)^2 ≤ (‖h t‖-‖h (t+d)‖)^2+4*(‖h t‖*‖h (t+d)‖)*u^2
    nlinarith [sq_nonneg (‖h t‖-‖h (t+d)‖)]
  have hup := diameterPath_step g t d d (fun s => p.speed s d hd)
  change ‖h t-h (t+d)‖ ≤ 2*d at hup
  set L := ‖h t-h (t+d)‖/2
  have hL : 0 ≤ L := by positivity
  have hLd : L ≤ d := by dsimp [L]; linarith
  have hLo : d-L ≤ 4*a^3 := by dsimp [L]; linarith
  have hD : d^2-L^2 ≤ 8*a^4 := by
    have hh := mul_le_mul hLo (show d+L ≤ 2*a by linarith) (by linarith : 0 ≤ d+L)
      (by positivity : 0 ≤ 4*a^3)
    nlinarith only [hh]
  let x := g t - g (t+d)
  let y := g (t+π/2) - g (t+d+π/2)
  have hx : ‖x‖ ≤ d := p.speed t d hd
  have hy : ‖y‖ ≤ d := by
    dsimp [y]; rw [show t+d+π/2=t+π/2+d by ring]; exact p.speed _ d hd
  have hxy : midpointSum g t - midpointSum g (t+d) = x+y := by dsimp [midpointSum,x,y]; abel
  have hyx : h t - h (t+d) = y-x := by dsimp [h,diameterPath,x,y]; abel
  have hL' : ‖x-y‖ = 2*L := by dsimp [L]; rw [hyx,norm_sub_rev]; ring
  rw [hxy]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hh := parallelogram_law_with_norm ℝ x y
  rw [hL'] at hh
  nlinarith [(sq_le_sq₀ (norm_nonneg _) hd).mpr hx,
    (sq_le_sq₀ (norm_nonneg _) hd).mpr hy,sq_nonneg (a^2)]

end TruthMines.Results.OptimalMatrixOrbitDimension

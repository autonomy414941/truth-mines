module

public import TruthMines.Results.NeumannCount.Moments
public import TruthMines.Results.NeumannCount.Radius

/-!
# The cost of a chord

Keep the displacement fixed before integrating the square of the energy factor.
For half-displacement `w`, the allowed midpoints `x` satisfy `‖x‖² + ‖w‖² < R²`
by the parallelogram law. The exact radial moment on the enlarged set and the
dimension-uniform estimate in `Radius` then give the desired bound.
-/

open MeasureTheory Metric Set
@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

variable {d : ℕ} [NeZero d] {R : ℝ}

private lemma centered_bound (hR : 0 < R) (w : Space d) (hw : ‖w‖^2 < R^2) :
    (∫ x in ball (0 : Space d) (Real.sqrt (R^2 - ‖w‖^2)), (R^2+‖w‖^2-‖x‖^2)^2) ≤
      ballMass d R * (4 * meanGap d R ^ 2) := by
  let r := Real.sqrt (R^2 - ‖w‖^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hw)
  have hr2 : r^2 = R^2 - ‖w‖^2 := Real.sq_sqrt (sub_pos.mpr hw).le
  let t := r/R
  have ht : 0 < t := div_pos hr hR
  have htR : t * R = r := div_mul_cancel₀ _ hR.ne'
  have ht1 : t ≤ 1 := (div_le_one hR).mpr (by nlinarith [sq_nonneg ‖w‖])
  have hw2 : ‖w‖^2 = (1-t^2)*R^2 := by rw [sub_mul, one_mul, ← mul_pow, htR]; linarith
  have hv : ballMass d r = ballMass d R * t^d := by
    rw [mass_formula d hr.le, mass_formula d hR.le, ← htR, mul_pow]
    ring
  rw [second_moment d hr.le, hv, hw2, ← htR]
  have h := mul_le_mul_of_nonneg_left (radius_price (NeZero.pos d) ht ht1)
    (show 0 ≤ ballMass d R * R^4 from mul_nonneg (mass_pos d hR).le (by positivity))
  unfold meanGap
  convert h using 1
  · field_simp
    ring
  · ring

omit [NeZero d] in
private lemma center_mem {x w : Space d}
    (h : (x-w, x+w) ∈ ball 0 R ×ˢ ball 0 R) : ‖x‖^2 + ‖w‖^2 < R^2 := by
  rw [mem_prod, mem_ball, mem_ball, dist_zero_right, dist_zero_right] at h
  have h₁ := pow_lt_pow_left₀ h.1 (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  have h₂ := pow_lt_pow_left₀ h.2 (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  linarith [parallelogram_law_with_norm ℝ x w]

omit [NeZero d] in
private lemma cost_eq (x w : Space d) :
    R^2 - inner ℝ (x-w) (x+w) = R^2 + ‖w‖^2 - ‖x‖^2 := by
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm x w]
  ring

theorem lens_price (hR : 0 < R) (z : Space d) :
    (∫ p, (ball (0 : Space d) R ×ˢ ball (0 : Space d) R).indicator
      (fun a => (R^2 - inner ℝ a.1 a.2)^2) (p,z+p)) ≤
      ballMass d R * (4 * meanGap d R ^ 2) := by
  let w := (2:ℝ)⁻¹ • z
  let B := ball (0 : Space d) R
  let f (x : Space d) := (R^2 + ‖w‖^2 - ‖x‖^2)^2
  let S := (fun x => (x-w,x+w)) ⁻¹' (B ×ˢ B)
  have hs : MeasurableSet S :=
    (measurableSet_ball.prod measurableSet_ball).preimage (by fun_prop)
  have he : (∫ p, (B ×ˢ B).indicator (fun a => (R^2 - inner ℝ a.1 a.2)^2) (p,z+p)) =
      ∫ x in S, f x := by
    rw [← integral_sub_right_eq_self (fun p =>
      (B ×ˢ B).indicator (fun a => (R^2 - inner ℝ a.1 a.2)^2) (p,z+p)) w,
      ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    have hz : z+(x-w) = x+w := by unfold w; module
    rw [hz]
    by_cases h : (x-w,x+w) ∈ B ×ˢ B
    · rw [indicator_of_mem h, indicator_of_mem (show x ∈ S from h)]
      simp only [cost_eq, f]
    · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ S from h)]
  rw [he]
  by_cases hw : ‖w‖^2 < R^2
  · refine le_trans ?_ (centered_bound hR w hw)
    apply setIntegral_mono_set (ball_int (by fun_prop) _) (Filter.Eventually.of_forall
      (fun x => sq_nonneg _))
    apply Filter.Eventually.of_forall
    intro x hx
    rw [mem_ball, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [center_mem (show (x-w,x+w) ∈ B ×ˢ B from hx)])
  · have hS : S = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact hw (by linarith [sq_nonneg ‖x‖, center_mem (show (x-w,x+w) ∈ B ×ˢ B from hx)])
    rw [hS, setIntegral_empty]
    exact mul_nonneg (mass_pos d hR).le (by positivity)

end TruthMines.Results.NeumannCount

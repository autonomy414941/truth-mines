module

public import TruthMines.Results.VacuumCurvatureContinuation.ScaleTriangle
public import TruthMines.Results.VacuumCurvatureContinuation.MixedBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localizing a homothety to its image -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Average

variable {f g : Space → ℝ} {s : ℝ} {x z : Space}

theorem two_congr (h : ∀ x ∈ ball, f x = g x) : two f = two g := by
  unfold two CompactIntegral.ltwo
  rw [ball_total,ball_total]
  exact congrArg Real.sqrt (setIntegral_congr_fun ball_compact.measurableSet
    fun x hx => congrArg (fun y => y^2) (h x hx))

theorem shrink_into (hx : x ∈ ball) (hs : s ∈ Icc (0:ℝ) 1) : s • x ∈ ball := by
  rw [in_ball,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_right hs.1 (in_ball.mp hx)).trans hs.2

theorem local_sample (hg : ContinuousOn g ball) (hx : x ∈ ball) (hs : s ∈ Icc (0:ℝ) 1)
    (hp : 0 < s) {r : ℝ} (hr : 0 < r) (he : ∀ u ∈ ball, ‖mix s x u - z‖ ≤ r) :
    s^3 * two (fun u => g (mix s x u)) ^ 2 ≤ two (masked r z g)^2 := by
  have hh : two (fun u => g (mix s x u)) = two (fun u => masked r z g (mix s x u)) := by
    refine two_congr fun u hu => ?_
    rw [masked,cutoff_one hr (he u hu),one_mul]
  rw [hh]
  exact sample_two (masked_cont hg _ _) hx hs hp

theorem sample_rms (hg : ContinuousOn g ball) (hx : x ∈ ball) (hs : s ∈ Icc (0:ℝ) 1)
    (hp : 0 < s) : sample s g x ≤ cBall * peakRms g s := by
  let z := (1-s) • x
  have hz : z ∈ ball := shrink_into hx ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have he (u : Space) (hu : u ∈ ball) : ‖mix s x u - z‖ ≤ s := by
    rw [mix,show z = (1-s) • x from rfl,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (in_ball.mp hu)
  refine (mass_two (mix_cont hg hs hx)).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (rms_le hg s hz)) cBall_pos.le)
  rw [rms_eq,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (two_nn _)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  exact local_sample hg hx hs hp hp he

theorem line_scales (hg : ContinuousOn g ball) (hx : x ∈ ball) :
    (∫ s in (0:ℝ)..1, sample s g x) ≤ cBall * scales g := by
  have hc : ContinuousOn (fun s => sample s g x) (Icc (0:ℝ) 1) :=
    (moving_cont hg).comp (f := fun s => (x,s)) (by fun_prop) fun _ h => ⟨hx,h⟩
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    ((peak_integrable hg le_rfl zero_le_one).const_mul cBall)
    (fun _ hs => sample_rms hg hx (Ioo_subset_Icc_self hs) hs.1)
  rw [intervalIntegral.integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (part_scales hg le_rfl zero_le_one
    (by norm_num)) cBall_pos.le)

end Average

end TruthMines.Results.VacuumCurvatureContinuation

module

public import TruthMines.Results.VacuumPastContinuation.TravelInequality
public import TruthMines.Results.VacuumShrinkingEndContinuation.SeeleyExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smoothing the optical arrival time in space -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Travel

variable {O : Optics} (S : Stage O) {x y v : Space} {s t h r c : ℝ}

abbrev Stage.M := mollGraph S.f

theorem Stage.m_smooth (hr : 0 < r) (x : Space) :
    ContDiffAt ℝ ∞ S.M (r,x) := by
  have hk := S.kpos
  have h := (mollGraph_smooth_and_bounds S.pos.le (by positivity : 0 < 2*S.K)
    (fun y => by rw [abs_of_nonneg (S.f_nonneg y)]; exact S.f_upper y) S.f_abs).1
  exact h.contDiffAt (isOpen_posDistHalfSpace.mem_nhds hr)

theorem Stage.m_approx (hr : 0 < r) (x : Space) : |S.M (r,x) - S.f x| ≤ 2*S.K*r := by
  have hk := S.kpos
  exact (mollGraph_smooth_and_bounds S.pos.le (by positivity : 0 < 2*S.K)
    (fun y => by rw [abs_of_nonneg (S.f_nonneg y)]; exact S.f_upper y) S.f_abs).2.1 (r,x) hr

theorem Stage.m_eq (hr : 0 < r) (x : Space) :
    S.M (r,x) = ∫ z : Space, S.f (x-r • z)*mollPhi z := by
  have hz := mollKernelOp_eq_z_integral 0 mollPhi S.f (p := (r,x)) hr
  change mollKernelOp (3+0) mollPhi S.f (r,x) = _
  rw [hz, pow_zero, one_mul]

theorem Stage.m_int (r : ℝ) (x : Space) :
    Integrable (fun z : Space => S.f (x-r • z)*mollPhi z) volume := by
  obtain ⟨hk,_,_⟩ := isMollTestKernel_mollPhi
  have hc : Continuous (fun z : Space => S.f (x-r • z)*mollPhi z) :=
    (S.f_cts.comp (continuous_const.sub (continuous_id.const_smul r))).mul hk.1.continuous
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0 : Space) 1) fun z hz => ?_)
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hz
  simp only [hk.2 z (by linarith),mul_zero]

theorem Stage.m_compare {d : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ z : Space, ‖z‖ ≤ 1 → S.f (y-s • z) - S.f (x-r • z) ≤ d) :
    S.M (s,y) - S.M (r,x) ≤ d := by
  obtain ⟨hk,hn,hi⟩ := isMollTestKernel_mollPhi
  obtain ⟨_,hint,_⟩ := isMollTestKernel_hasCompactSupport_and_bounds hk
  rw [S.m_eq hs,S.m_eq hr,← integral_sub (S.m_int s y) (S.m_int r x)]
  calc
    _ ≤ ∫ z : Space, d*mollPhi z := by
      refine integral_mono ((S.m_int s y).sub (S.m_int r x)) (hint.const_mul d) ?_
      intro z
      simp only [← sub_mul]
      by_cases hz : ‖z‖ ≤ 1
      · exact mul_le_mul_of_nonneg_right (h z hz) (hn z)
      rw [hk.2 z (by linarith),mul_zero,mul_zero]
    _ = _ := by rw [integral_const_mul,hi,mul_one]

end Travel

end TruthMines.Results.VacuumPastContinuation

module

public import TruthMines.Results.VacuumCurvatureContinuation.Coordinates
public import TruthMines.Results.VacuumCurvatureContinuation.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Shrinking balls sampled along Euclidean segments -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

namespace Average

abbrev ball := Metric.closedBall (0 : Space) 1
def vol := volume.real ball

theorem ball_compact : IsCompact ball := isCompact_closedBall _ _

theorem vol_pos : 0 < vol := by
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : Space) zero_lt_one).ne'
    ball_compact.measure_lt_top.ne

theorem in_ball {x : Space} : x ∈ ball ↔ ‖x‖ ≤ 1 := by
  simp only [ball,Metric.mem_closedBall,dist_zero_right]

def mix (s : ℝ) (x b : Space) := (1-s) • x + s • b

theorem mix_ball {x b : Space} (hx : x ∈ ball) (hb : b ∈ ball)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : mix s x b ∈ ball :=
  (convex_closedBall (0 : Space) 1) hx hb (sub_nonneg.mpr hs.2)
    hs.1 (sub_add_cancel _ _)

def base (b : Space) : V →L[ℝ] V :=
  (EuclideanSpace.proj (0 : Idx)).smulRight (event 1 (-b))

theorem base_at (b : Space) (p : V) : base b p = location (p 0) b :=
  (location_factor _ _).symm

theorem base_norm {b : Space} (hb : b ∈ ball) (v : V) : ‖base b v‖ ≤ 2*‖v‖ := by
  rw [base_at,location_factor,norm_smul,Real.norm_eq_abs,mul_comm]
  have h : ‖event 1 (-b)‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 2)
    rw [norm_event,norm_neg]
    nlinarith [in_ball.mp hb,norm_nonneg b]
  exact mul_le_mul h (time_le v) (abs_nonneg _) (by norm_num)

theorem path_at (s t : ℝ) (x b : Space) :
    path (base b) s (location t x) = location t (mix s x b) := by
  rw [path_apply,base_at,location_time]
  refine vec_ext (by simp) fun i => ?_
  simp only [location,mix,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,event_space,
    smul_eq_mul]
  ring

theorem path_norm {b : Space} (hb : b ∈ ball) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (v : V) : ‖path (base b) s v‖ ≤ 4*‖v‖ := by
  rw [path_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  have h := mul_le_of_le_one_left (norm_nonneg (base b v - v)) hs.2
  linarith [norm_sub_le (base b v) v,base_norm hb v]

theorem distance_bound {x b : Space} (hx : x ∈ ball) (hb : b ∈ ball)
    {t : ℝ} (ht : t < 0) :
    ‖location t x - base b (location t x)‖ ≤ 4*(-t) := by
  rw [base_at,location_time]
  have he (y : Space) (hy : y ∈ ball) : ‖location t y‖ ≤ 2*(-t) := by
    have h : ‖event t 0‖ = -t := by
      apply (sq_eq_sq₀ (norm_nonneg _) (neg_nonneg.mpr ht.le)).mp
      simp [norm_event]
    simpa only [base_at,event_time,h] using base_norm hy (event t 0)
  linarith [norm_sub_le (location t x) (location t b),he x hx,he b hb]
end Average

end TruthMines.Results.VacuumCurvatureContinuation

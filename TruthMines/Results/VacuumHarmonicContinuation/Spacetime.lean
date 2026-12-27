module

public import TruthMines.Results.VacuumHarmonicContinuation.TrialSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integration of the slice inequalities over time -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

namespace Trial

variable (u : Trial) {p : V} {t s : ℝ} {x : Vec3}

variable {F G : V → ℝ}

def total (F : V → ℝ) := ∫ t in (-u.R)..u.stop, cut t F

theorem integrable (hf : ContinuousOn F u.region) :
    IntervalIntegrable (fun t => cut t F) volume (-u.R) u.stop :=
  (strip_cut u.term hf).intervalIntegrable_of_Icc u.term.1

theorem total_add (hf : ContinuousOn F u.region) (hg : ContinuousOn G u.region) :
    u.total (fun p => F p + G p) = u.total F + u.total G := by
  unfold total
  rw [← intervalIntegral.integral_add (u.integrable hf) (u.integrable hg)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le u.term.1]
  exact fun _ ht => cut_add (strip_ball u.term hf ht) (strip_ball u.term hg ht)

theorem total_sub (hf : ContinuousOn F u.region) (hg : ContinuousOn G u.region) :
    u.total (fun p => F p - G p) = u.total F - u.total G := by
  unfold total
  rw [← intervalIntegral.integral_sub (u.integrable hf) (u.integrable hg)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le u.term.1]
  exact fun _ ht => cut_sub (strip_ball u.term hf ht) (strip_ball u.term hg ht)

theorem total_mul (c : ℝ) (F : V → ℝ) :
    u.total (fun p => c*F p) = c*u.total F := by
  simp only [total,cut_mul,intervalIntegral.integral_const_mul]

theorem total_mono (hf : ContinuousOn F u.region) (hg : ContinuousOn G u.region)
    (he : ∀ p ∈ u.region, 0 < depth p → F p ≤ G p) : u.total F ≤ u.total G := by
  refine intervalIntegral.integral_mono_on u.term.1 (u.integrable hf) (u.integrable hg)
    (fun t ht => cut_inside (strip_ball u.term hf ht) (strip_ball u.term hg ht) ?_)
  exact fun _ hx => he _ (u.member ht (Metric.ball_subset_closedBall hx))
    (depth_pos (u.at_time ht).2 hx)

theorem total_nn (he : ∀ p ∈ u.region, 0 ≤ F p) : 0 ≤ u.total F :=
  intervalIntegral.integral_nonneg u.term.1 (fun _ ht => cut_pos fun _ hx => he _ (u.member ht hx))

theorem total_E : u.total u.E ≤ u.R * allowanceK u.R u.C u.Λ u.σ * u.A^7 := by
  have hf := (allowance_cont u.geom u.C u.σ u.A).mono (strip_subset u.R u.stop)
  refine le_trans (intervalIntegral.integral_mono_on u.term.1 (u.integrable hf)
    intervalIntegrable_const (fun _ ht => u.E_slice ht)) ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  have hn := mul_nonneg (allowanceK_nn u.geom.positive u.bounds.pos u.geom.pos u.plan.pos)
    (pow_nonneg u.cap.pos.le 7)
  unfold σ
  linarith only [mul_nonpos_of_nonpos_of_nonneg u.term.2.le hn]

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

module

public import TruthMines.Results.VacuumCurvatureContinuation.Fourth
public import TruthMines.Results.VacuumCurvatureContinuation.Statement.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The concentration of a continuous function on the spatial unit ball -/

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

def masked (s : ℝ) (z : Space) (f : Space → ℝ) := fun x => cutoff s z x * f x

variable {s : ℝ} {x z : Space} {f : Space → ℝ}

theorem cutoff_one (hs : 0 < s) (hx : ‖x-z‖ ≤ s) : cutoff s z x = 1 := by
  have he := (div_le_one hs).mpr hx
  rw [cutoff,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem cutoff_zero (hs : 0 < s) (hx : 2*s ≤ ‖x-z‖) : cutoff s z x = 0 := by
  have he := (le_div_iff₀ hs).mpr hx
  rw [cutoff,max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem cutoff_le (s : ℝ) (z x : Space) : cutoff s z x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem masked_cont (hf : ContinuousOn f ball) (s : ℝ) (z : Space) :
    ContinuousOn (masked s z f) ball := by
  apply ContinuousOn.mul _ hf
  unfold cutoff
  fun_prop

theorem rms_eq (f : Space → ℝ) (s : ℝ) (z : Space) :
    rms f s z = two (masked s z f) / Real.sqrt (s^3) := by
  unfold two CompactIntegral.ltwo
  rw [ball_total]
  rfl

theorem rms_nn (f : Space → ℝ) (s : ℝ) (z : Space) : 0 ≤ rms f s z :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem rms_cont (hf : ContinuousOn f ball) (s : ℝ) :
    ContinuousOn (rms f s) ball := by
  refine (ContinuousOn.sqrt (continuousOn_setIntegral_closedBall ball_compact 0 1
    (F := fun u => (cutoff s u.1 u.2 * f u.2)^2) ?_)).div_const _
  exact ((show ContinuousOn (fun u : Space × Space => cutoff s u.1 u.2) _ from
    by unfold cutoff; fun_prop).mul (hf.comp continuousOn_snd fun _ h => h.2)).pow _

theorem rms_peak (hf : ContinuousOn f ball) (s : ℝ) :
    ∃ z ∈ ball, peakRms f s = rms f s z ∧ ∀ x ∈ ball, rms f s x ≤ rms f s z := by
  obtain ⟨z,hz,hm⟩ := ball_compact.exists_isMaxOn ⟨0,in_ball.mpr (by simp)⟩ (rms_cont hf s)
  refine ⟨z,hz,IsGreatest.csSup_eq ⟨⟨_,hz,rfl⟩,?_⟩,fun x hx => hm hx⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hm hx

theorem rms_le (hf : ContinuousOn f ball) (s : ℝ) (hz : z ∈ ball) :
    rms f s z ≤ peakRms f s := by
  obtain ⟨y,_,he,hh⟩ := rms_peak hf s
  exact (hh _ hz).trans_eq he.symm

theorem peak_nn (hf : ContinuousOn f ball) (s : ℝ) : 0 ≤ peakRms f s :=
  (rms_nn f s 0).trans (rms_le hf s (in_ball.mpr (by simp)))

theorem scales_nn (hf : ContinuousOn f ball) : 0 ≤ scales f :=
  intervalIntegral.integral_nonneg (by norm_num) fun s _ => peak_nn hf s

end Average

end TruthMines.Results.VacuumCurvatureContinuation

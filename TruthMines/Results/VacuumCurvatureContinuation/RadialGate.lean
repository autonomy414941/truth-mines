module

public import TruthMines.Results.VacuumCurvatureContinuation.Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Extending the radial kernel for integration on a time rectangle -/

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

def gate (r : ℝ) := max 0 (min 1 (2-r))

def gated (f : Space → ℝ) (r : ℝ) := gate r * peakRms f r

theorem gate_cont : Continuous gate := by unfold gate; fun_prop

theorem gate_one {r : ℝ} (hr : r ≤ 1) : gate r = 1 := by
  rw [gate,min_eq_left (by linarith),max_eq_right zero_le_one]

variable {f : Space → ℝ} {a b : ℝ}

theorem gated_int (hf : ContinuousOn f ball) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (gated f) volume a b :=
  (gate_cont.continuousOn.mul ((peak_right hf).mono (fun _ h => ha.trans_le h.1))).intervalIntegrable_of_Icc hab

theorem gate_tail (hf : ContinuousOn f ball) (ha : a ∈ Ioc (0:ℝ) 1) (hab : a ≤ b) :
    (∫ r in a..b, gated f r) ≤ scales f := by
  have ha₂ : a ≤ 2 := by linarith [ha.2]
  have h (x : ℝ) (hx : a ≤ x) (hy : x ≤ 2) : (∫ r in a..x, gated f r) ≤ scales f := by
    refine le_trans ?_ (part_scales hf ha.1.le hx hy)
    refine intervalIntegral.integral_mono_on hx (gated_int hf ha.1 hx)
      (peak_integrable hf ha.1.le hx) ?_
    intro r _
    exact mul_le_of_le_one_left (peak_nn hf r) (max_le zero_le_one (min_le_left _ _))
  rcases le_total b 2 with hb|hb
  · exact h b hab hb
  have he : (∫ r in (2:ℝ)..b, gated f r) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
    rw [uIcc_of_le hb]
    intro r hr
    rw [gated,gate,max_eq_left ((min_le_right _ _).trans (by linarith [hr.1])),zero_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (gated_int hf ha.1 ha₂)
    (gated_int hf (by norm_num) hb),he,add_zero]
  exact h 2 ha₂ le_rfl

def crossTime (g : V → ℝ) (t s : ℝ) := gated (profile g s) (ratio t s)

theorem gate_change {g : V → ℝ} {R b s : ℝ} (hg : ContinuousOn g (cone R))
    (hb : b ∈ Time.span R) (hs : s ∈ Icc (-R) b) :
    (∫ t in (-R)..b, crossTime g t s) ≤ cost g s := by
  have h := Time.earlier hb hs
  have hp := neg_pos.mpr h.2
  unfold crossTime ratio
  rw [intervalIntegral.integral_comp_neg (fun t => gated (profile g s) (t/(-s))),
    intervalIntegral.integral_comp_div _ hp.ne',smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (gate_tail (profile_cont hg h) (ratio_mem hb.2 hs.2)
    (div_le_div_of_nonneg_right (neg_le_neg hb.1) hp.le)) hp.le

end Average

end TruthMines.Results.VacuumCurvatureContinuation

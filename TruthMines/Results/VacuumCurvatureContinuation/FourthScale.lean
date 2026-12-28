module

public import TruthMines.Results.VacuumCurvatureContinuation.WeightedComparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scale norm is controlled by the fourth moment -/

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

variable {f : Space → ℝ} {s : ℝ}

theorem mask_holder (hf : ContinuousOn f ball) (hs : 0 < s) (z : Space) :
    two (masked s z f)^2 ≤ (coverCost * Real.sqrt (s^3)) * (four f)^2 := by
  let a := masked s z (fun _ => 1)
  have ha : ContinuousOn a ball := masked_cont continuousOn_const s z
  have hb : two a ≤ coverCost * Real.sqrt (s^3) := by
    have hh := rms_sup (f := fun _ => 1) continuousOn_const zero_le_one
      (fun _ _ => by simp) hs z
    rw [rms_eq,mul_one] at hh
    exact (div_le_iff₀ (by positivity)).mp hh
  rw [two_sq,four_sq]
  refine le_trans ?_ ((cs ha (hf.pow 2)).trans (mul_le_mul_of_nonneg_right hb (two_nn _)))
  refine setIntegral_mono_on (((masked_cont hf s z).pow 2).integrableOn_compact ball_compact)
    ((ha.mul (hf.pow 2)).integrableOn_compact ball_compact) ball_compact.measurableSet ?_
  intro x _
  change (cutoff s z x * f x)^2 ≤ cutoff s z x * 1 * (f x)^2
  rw [mul_one,mul_pow,sq (cutoff _ _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (cutoff_le s z x).1 (cutoff_le s z x).2) (sq_nonneg _)

theorem peak_four (hf : ContinuousOn f ball) (hs : 0 < s) :
    peakRms f s ≤ (Real.sqrt coverCost * four f)*s^(-3/4:ℝ) := by
  have hn := four_nn f
  obtain ⟨z,_,he,_⟩ := rms_peak hf s
  rw [he,rms_eq,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  refine (mask_holder hf hs z).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt cover_pos.le,Real.sq_sqrt (by positivity),
    ← Real.rpow_mul_natCast hs.le,show (-3/4:ℝ) * ↑(2:ℕ) = -3/2 by norm_num]
  have heq : s^(-3/2:ℝ)*s^3 = Real.sqrt (s^3) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hs.le,
      ← Real.rpow_add hs]
    norm_num
  rw [mul_assoc _ _ (s^3),heq]
  ring

def fourCost := Real.sqrt coverCost * ((2:ℝ)^(1/4:ℝ) / (1/4))

theorem fourCost_pos : 0 < fourCost := by
  have hp := cover_pos
  unfold fourCost
  positivity

theorem scales_four (hf : ContinuousOn f ball) : scales f ≤ fourCost * four f := by
  have ht : (-1:ℝ) < -3/4 := by norm_num
  have hi : IntervalIntegrable (fun s => s^(-3/4:ℝ)) volume (0:ℝ) 2 :=
    intervalIntegral.intervalIntegrable_rpow' ht
  refine (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 2)
    (peak_integrable hf le_rfl (by norm_num)) (hi.const_mul (Real.sqrt coverCost * four f))
    (fun s hs => peak_four hf hs.1)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl ht),
    show (-3/4:ℝ)+1 = 1/4 by norm_num,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),sub_zero]
  unfold fourCost
  ring

end Average

end TruthMines.Results.VacuumCurvatureContinuation

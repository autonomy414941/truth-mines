module

public import TruthMines.Results.VacuumCurvatureContinuation.Localized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform bound through the zero-radius end of the scale integral -/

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

def coverCost := Real.sqrt (8*vol)

theorem cover_pos : 0 < coverCost := Real.sqrt_pos.mpr (mul_pos (by norm_num) vol_pos)

variable {f : Space → ℝ} {s C : ℝ}

theorem restrict_cut (f : Space → ℝ) (hs : 0 < s) (z : Space) :
    two (masked s z f)^2 =
      ∫ x in ball ∩ Metric.closedBall z (2*s), masked s z f x ^ 2 := by
  rw [two_sq,inter_comm,← Measure.restrict_restrict (μ := volume) (s := Metric.closedBall z (2*s))
    (t := ball) measurableSet_closedBall]
  rw [← integral_indicator (s := Metric.closedBall z (2*s)) measurableSet_closedBall]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Metric.closedBall z (2*s)
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx]
  rw [Metric.mem_closedBall,dist_eq_norm,not_le] at hx
  simp [masked,cutoff_zero hs hx.le]

theorem cover_volume (hs : 0 < s) (z : Space) :
    volume.real (Metric.closedBall z (2*s)) = (2*s)^3 * vol := by
  rw [vol,ball,Measure.addHaar_real_closedBall volume z (by positivity),
    Measure.addHaar_real_closedBall volume 0 (by norm_num)]
  simp [Space]

theorem rms_sup (hf : ContinuousOn f ball) (hC : 0 ≤ C) (h : ∀ x ∈ ball, |f x| ≤ C)
    (hs : 0 < s) (z : Space) : rms f s z ≤ coverCost * C := by
  rw [rms_eq,div_le_iff₀ (by positivity)]
  have hn := cover_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [restrict_cut _ hs]
  let K := ball ∩ Metric.closedBall z (2*s)
  have hk : IsCompact K := ball_compact.inter (isCompact_closedBall _ _)
  have hc := (masked_cont hf s z).mono (show K ⊆ ball from inter_subset_left)
  refine (setIntegral_mono_on (hc.pow 2 |>.integrableOn_compact hk)
    ((continuousOn_const (c := C^2)).integrableOn_compact hk)
    hk.measurableSet ?_).trans ?_
  · intro x hx
    change masked s z f x ^ 2 ≤ C^2
    rw [← sq_abs,masked,abs_mul,abs_of_nonneg (cutoff_le s z x).1]
    exact pow_le_pow_left₀ (mul_nonneg (cutoff_le s z x).1 (abs_nonneg _)) ((mul_le_of_le_one_left (abs_nonneg _)
      (cutoff_le s z x).2).trans (h x hx.1)) _
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (measureReal_mono inter_subset_right measure_closedBall_lt_top.ne) (sq_nonneg _)).trans_eq ?_
  rw [cover_volume hs,mul_pow,mul_pow,mul_pow,coverCost,Real.sq_sqrt
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) vol_pos.le),Real.sq_sqrt (by positivity)]
  ring

theorem peak_sup (hf : ContinuousOn f ball) (hC : 0 ≤ C) (h : ∀ x ∈ ball, |f x| ≤ C)
    (hs : 0 < s) : peakRms f s ≤ coverCost * C := by
  obtain ⟨z,_,he,_⟩ := rms_peak hf s
  exact he.trans_le (rms_sup hf hC h hs z)

end Average

end TruthMines.Results.VacuumCurvatureContinuation

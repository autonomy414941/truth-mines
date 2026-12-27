module

public import TruthMines.Results.VacuumCurvatureContinuation.PeakControl
public import TruthMines.Results.VacuumCurvatureContinuation.PeakContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrating peak square means down to radius zero -/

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

variable {f : Space → ℝ} {a b C : ℝ}

theorem peak_right (hf : ContinuousOn f ball) : ContinuousOn (peakRms f) (Ioi 0) := by
  intro s hs
  have hp : 0 < s := hs
  have h := peak_cont (F := fun _ : ℝ => f) (r := id)
    (isCompact_Icc (a := s/2) (b := s+1))
    (hf.comp continuousOn_snd (fun _ h => h.2)) continuousOn_id
    (fun _ h => lt_of_lt_of_le (by positivity) h.1)
  exact (h.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

theorem peak_integrable (hf : ContinuousOn f ball) (ha : 0 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (peakRms f) volume a b := by
  obtain ⟨C,hC⟩ := ball_compact.exists_bound_of_continuousOn hf
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  have hi : Ioc a b ⊆ Ioi 0 := fun _ h => lt_of_le_of_lt ha h.1
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    (((peak_right hf).mono hi).aestronglyMeasurable measurableSet_Ioc) (coverCost * |C|)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (peak_nn hf s)]
  exact peak_sup hf (abs_nonneg C) (fun x hx => by
    rw [← Real.norm_eq_abs]; exact (hC x hx).trans (le_abs_self _)) (hi hs)

theorem scales_sup (hf : ContinuousOn f ball) (hC : 0 ≤ C) (h : ∀ x ∈ ball, |f x| ≤ C) :
    scales f ≤ 2 * (coverCost * C) := by
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 2)
    (peak_integrable hf le_rfl (by norm_num))
    (intervalIntegrable_const (c := coverCost * C))
    (fun _ hs => peak_sup hf hC h hs.1)
  simpa only [scales,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hi

theorem part_scales (hf : ContinuousOn f ball) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    (∫ s in a..b, peakRms f s) ≤ scales f :=
  intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall (peak_nn hf)) (peak_integrable hf le_rfl (by norm_num))

theorem at_origin (hf : ContinuousOn f ball) (ha : 1 ≤ a) :
    two f ≤ peakRms f a * Real.sqrt (a^3) := by
  have hp : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have he : two (masked a 0 f) = two f := by
    unfold two CompactIntegral.ltwo
    rw [ball_total,ball_total]
    apply congrArg Real.sqrt
    apply setIntegral_congr_fun ball_compact.measurableSet
    intro x hx
    simp [masked,cutoff_one hp (z := 0) (x := x) (by simpa using (in_ball.mp hx).trans ha)]
  have hm := rms_le hf a (z := 0) (in_ball.mpr (by simp))
  rw [rms_eq,he] at hm
  exact (div_le_iff₀ (by positivity)).mp hm

theorem two_scales (hf : ContinuousOn f ball) : two f ≤ 3 * scales f := by
  have hi : (∫ _s in (1:ℝ)..2, two f) ≤ ∫ s in (1:ℝ)..2, 3 * peakRms f s := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((peak_integrable hf zero_le_one (by norm_num)).const_mul _) ?_
    intro s hs
    refine (at_origin hf hs.1).trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (peak_nn hf _)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,
      (pow_le_pow_left₀ (by linarith [hs.1]) hs.2 3).trans (by norm_num)⟩
  rw [intervalIntegral.integral_const,smul_eq_mul,show (2:ℝ)-1 = 1 by norm_num,
    one_mul,intervalIntegral.integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (part_scales hf zero_le_one (by norm_num) le_rfl)
    (by norm_num))

end Average

end TruthMines.Results.VacuumCurvatureContinuation

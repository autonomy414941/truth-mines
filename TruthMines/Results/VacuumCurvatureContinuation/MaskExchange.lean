module

public import TruthMines.Results.VacuumCurvatureContinuation.ScaleSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exchange of the two variables in a localized square integral -/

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

variable {f g : Space → ℝ} {s : ℝ}

theorem masked_square_cont (hf : ContinuousOn f ball) (s : ℝ) :
    ContinuousOn (fun x => two (masked s x f)^2) ball := by
  simp_rw [two_sq]
  apply continuousOn_setIntegral_closedBall ball_compact 0 1
    (F := fun q => (cutoff s q.1 q.2 * f q.2)^2)
  refine ContinuousOn.pow (ContinuousOn.mul ?_
    (hf.comp continuousOn_snd fun _ h => h.2)) _
  unfold cutoff
  fun_prop

theorem mask_exchange (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) (s : ℝ) :
    (∫ x in ball, f x ^ 2 * two (masked s x g) ^ 2) =
    ∫ z in ball, g z ^ 2 * two (masked s z f) ^ 2 := by
  let L := fun x z => f x ^ 2 * (cutoff s x z * g z)^2
  have hl : ContinuousOn (Function.uncurry L) (ball ×ˢ ball) := by
    refine ((hf.comp continuousOn_fst fun _ h => h.1).pow 2).mul ?_
    refine ContinuousOn.pow (ContinuousOn.mul ?_
      (hg.comp continuousOn_snd fun _ h => h.2)) _
    unfold cutoff
    fun_prop
  have he (x z : Space) : L x z = g z ^ 2 * (cutoff s z x * f x)^2 := by
    unfold L cutoff
    rw [norm_sub_rev z x]
    ring
  have hh := swap_balls (a := 1) (b := 1) (F := L) hl
  simp_rw [two_sq,← integral_const_mul]
  refine hh.trans ?_
  apply setIntegral_congr_fun ball_compact.measurableSet
  intro z _
  exact setIntegral_congr_fun ball_compact.measurableSet fun x _ => he x z

theorem masked_rms (hf : ContinuousOn f ball) (hp : 0 < s) {z : Space} (hz : z ∈ ball) :
    two (masked s z f) ≤ peakRms f s * Real.sqrt (s^3) := by
  have h := rms_le hf s hz
  rw [rms_eq] at h
  exact (div_le_iff₀ (by positivity)).mp h

theorem mask_total (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) (hp : 0 < s) :
    (∫ x in ball, f x ^ 2 * two (masked s x g)^2) ≤
      (peakRms f s)^2 * s^3 * two g ^ 2 := by
  rw [mask_exchange hf hg,two_sq g,← integral_const_mul]
  refine setIntegral_mono_on (((hg.pow 2).mul (masked_square_cont hf s)).integrableOn_compact
    ball_compact) (((hg.pow 2).const_mul _).integrableOn_compact ball_compact)
    ball_compact.measurableSet ?_
  intro z hz
  have h := pow_le_pow_left₀ (two_nn _) (masked_rms hf hp hz) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at h
  rw [mul_comm (g z ^ 2)]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

end Average

end TruthMines.Results.VacuumCurvatureContinuation

module

public import TruthMines.Results.VacuumCurvatureContinuation.WeightedSample
public import TruthMines.Results.VacuumCurvatureContinuation.Accumulated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted L² control of the integral of segment averages -/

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

variable {f g h : Space → ℝ} {a : ℝ}

theorem two_test (he : (∫ x in ball, f x * f x) ≤ two f * a)
    (ha : 0 ≤ a) : two f ≤ a := by
  rcases (two_nn f).eq_or_lt with h|h
  · exact h.symm.trans_le ha
  apply le_of_mul_le_mul_left _ h
  rw [← sq,two_sq]
  simpa only [sq] using he

theorem acc_weight_dual (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (hn : ∀ x ∈ ball, 0 ≤ g x) (hh : ContinuousOn h ball) :
    (∫ x in ball, h x * (f x * accumulated g x)) ≤
      two h * (2*cBall * scales f * two g) := by
  let L := fun x s => h x * (f x * sample s g x)
  have hL : ContinuousOn L.uncurry (ball ×ˢ Icc (0:ℝ) 1) :=
    (hh.comp continuousOn_fst (fun _ h => h.1)).mul
      ((hf.comp continuousOn_fst (fun _ h => h.1)).mul (moving_cont hg))
  have hc : ContinuousOn (fun s => ∫ x in ball, L x s) (Icc (0:ℝ) 1) :=
    continuousOn_setIntegral_closedBall isCompact_Icc 0 1
      (F := fun q => L q.2 q.1) (hL.comp continuous_swap.continuousOn fun _ h => ⟨h.2,h.1⟩)
  have hi : IntervalIntegrable (fun s => peakRms f (2*s)) volume 0 1 := by
    have hi := (peak_integrable hf le_rfl (by norm_num : (0:ℝ) ≤ 2)).comp_mul_left
      (c := 2) (by finiteness) (by finiteness)
    norm_num at hi
    exact hi
  have hz := swap_time (F := L) zero_le_one hL
  simp only [L,intervalIntegral.integral_const_mul] at hz
  unfold accumulated
  refine hz.trans_le ?_
  have hb := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (((hi.const_mul (4*cBall)).mul_const (two g)).const_mul (two h)) (fun s hs =>
      (cs hh (hf.mul (fixed_cont hg (Ioo_subset_Icc_self hs)))).trans
        (mul_le_mul_of_nonneg_left (sample_weight hf hg hn (Ioo_subset_Icc_self hs) hs.1) (two_nn h)))
  refine hb.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _
      (by norm_num : (2:ℝ) ≠ 0),mul_zero,mul_one,smul_eq_mul]
  unfold scales
  ring

theorem acc_weight (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (hn : ∀ x ∈ ball, 0 ≤ g x) :
    two (fun x => f x * accumulated g x) ≤ 2*cBall * scales f * two g := by
  have hc := cBall_pos
  have hs := scales_nn hf
  have hm := two_nn g
  exact two_test (acc_weight_dual hf hg hn (hf.mul (acc_cont hg))) (by positivity)

end Average

end TruthMines.Results.VacuumCurvatureContinuation

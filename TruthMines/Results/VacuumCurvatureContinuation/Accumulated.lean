module

public import TruthMines.Results.VacuumCurvatureContinuation.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating the homothetic averages at the singular end -/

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

namespace Average

open TruthMines.VacuumShrinkingEndContinuation

variable {g f : Space → ℝ}

def accumulated (g : Space → ℝ) (x : Space) :=
  ∫ s in (0:ℝ)..1, sample s g x

theorem acc_cont (hg : ContinuousOn g ball) : ContinuousOn (accumulated g) ball :=
  continuousOn_intervalIntegral_compact ball_compact zero_le_one (moving_cont hg)

theorem acc_pos (hn : ∀ x ∈ ball, 0 ≤ g x) (x : Space) (hx : x ∈ ball) :
    0 ≤ accumulated g x :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hs => sample_positive hn hs x hx

theorem acc_dual (hg : ContinuousOn g ball) (hn : ∀ x ∈ ball, 0 ≤ g x)
    (hf : ContinuousOn f ball) :
    (∫ x in ball, f x ^ 3 * accumulated g x) ≤ four f ^ 3 * (12*cBall^2 * two g) := by
  let L := fun x s => f x ^ 3 * sample s g x
  have hpf : ContinuousOn (fun q : Space × ℝ => f q.1 ^ 3) (ball ×ˢ Icc (0:ℝ) 1) :=
    ((hf.pow 3).comp continuousOn_fst (fun _ h => h.1))
  have hL : ContinuousOn L.uncurry (ball ×ˢ Icc (0:ℝ) 1) := hpf.mul (moving_cont hg)
  have hc : ContinuousOn (fun s => ∫ x in ball, L x s) (Icc (0:ℝ) 1) :=
    continuousOn_setIntegral_closedBall isCompact_Icc 0 1
      (F := fun q => L q.2 q.1) (hL.comp continuous_swap.continuousOn fun _ h => ⟨h.2,h.1⟩)
  have he (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      (∫ x in ball, L x s) ≤ (four f ^ 3 * (3*cBall^2 * two g))*s^(-3/4:ℝ) := by
    have hs' := Ioo_subset_Icc_self hs
    rw [mul_assoc (four f ^ 3)]
    exact (dual hf (fixed_cont hg hs')).trans (mul_le_mul_of_nonneg_left
      (sample_l4 hg hn hs' hs.1) (pow_nonneg (four_nn _) 3))
  have hb := kernel_bound zero_lt_one hc (by norm_num : (-1:ℝ) < -3/4) he
  unfold accumulated
  have hz := swap_time (F := L) zero_le_one hL
  simp only [L, intervalIntegral.integral_const_mul] at hz
  refine hz.trans_le (hb.trans_eq ?_)
  rw [Real.one_rpow]
  ring

theorem acc_four (hg : ContinuousOn g ball) (hn : ∀ x ∈ ball, 0 ≤ g x) :
    four (accumulated g) ≤ 12*cBall^2 * two g :=
  four_test (acc_dual hg hn (acc_cont hg))
    (mul_nonneg (by positivity) (two_nn _))

/-- A segment inequality, convenient for regularized lengths of tensors. -/
def comparison (f g : Space → ℝ) :=
  ∀ x ∈ ball, ∀ u ∈ ball, f x ≤ f u + ∫ s in (0:ℝ)..1, g (mix s x u)

theorem along_segments (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (h : comparison f g) (x : Space) (hx : x ∈ ball) :
    vol * f x ≤ (∫ u in ball, f u) + accumulated g x := by
  let L := fun u s => g (mix s x u)
  have hL : ContinuousOn L.uncurry (ball ×ˢ Icc (0:ℝ) 1) :=
    hg.comp (by unfold mix; fun_prop) (fun _ h => mix_ball hx h.1 h.2)
  have he := average_segment (a := 1) (b := 1) (v := f x) (F := L)
    zero_lt_one hf hL (fun u hu => by simpa only [one_mul] using h x hx u hu)
  simp only [one_mul] at he
  exact he

end Average

end TruthMines.Results.VacuumCurvatureContinuation

module

public import TruthMines.Results.VacuumCurvatureContinuation.Rays
public import TruthMines.Results.VacuumCumulativeContinuation.AverageSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fourth powers and the homothety estimate on the unit ball -/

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

def D : CompactIntegral Space := ⟨ball,ball_compact,volume,inferInstance,1,zero_le_one⟩

abbrev two (f : Space → ℝ) := D.ltwo f
def four (f : Space → ℝ) := Real.sqrt (two (fun x => f x ^ 2))
def cBall := 1 + Real.sqrt vol

theorem ball_total (f : Space → ℝ) : D.total f = ∫ x in ball, f x := one_mul _
theorem four_nn (f : Space → ℝ) : 0 ≤ four f := Real.sqrt_nonneg _
theorem two_nn (f : Space → ℝ) : 0 ≤ two f := Real.sqrt_nonneg _

theorem two_sq (f : Space → ℝ) : two f ^ 2 = ∫ x in ball, f x ^ 2 := by
  rw [two,CompactIntegral.ltwo_sq,ball_total]

theorem four_sq (f : Space → ℝ) : four f ^ 2 = two (fun x => f x ^ 2) :=
  Real.sq_sqrt (two_nn _)

theorem four_pow (f : Space → ℝ) : four f ^ 4 = ∫ x in ball, f x ^ 4 := by
  rw [show 4 = 2*2 by rfl,pow_mul,four_sq,two_sq]
  simp only [← pow_mul]

theorem cBall_pos : 0 < cBall := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)

theorem cs {f g : Space → ℝ} (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) :
    (∫ x in ball, f x * g x) ≤ two f * two g := by
  rw [← ball_total]
  exact D.cauchy hf hg

theorem mass_two {f : Space → ℝ} (hf : ContinuousOn f ball) :
    (∫ x in ball, f x) ≤ cBall * two f := by
  have he : two (fun _ => 1) = Real.sqrt vol := by
    unfold two CompactIntegral.ltwo
    rw [ball_total]
    simp [vol]
  have h := cs (f := fun _ => 1) continuousOn_const hf
  simp only [one_mul,he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (two_nn _))

theorem two_four {f : Space → ℝ} (hf : ContinuousOn f ball) :
    two f ≤ cBall * four f := by
  apply le_of_sq_le_sq _ (mul_nonneg cBall_pos.le (four_nn _))
  rw [two_sq,mul_pow]
  refine (mass_two (hf.pow 2)).trans ?_
  rw [four_sq]
  refine mul_le_mul_of_nonneg_right ?_ (two_nn _)
  have h : 1 ≤ cBall := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact le_self_pow₀ h (by decide)

theorem mass_four {f : Space → ℝ} (hf : ContinuousOn f ball) :
    (∫ x in ball, f x) ≤ cBall^2 * four f := by
  rw [sq,mul_assoc]
  exact (mass_two hf).trans (mul_le_mul_of_nonneg_left (two_four hf) cBall_pos.le)

theorem sample_two {f : Space → ℝ} {x : Space} {s : ℝ}
    (hf : ContinuousOn f ball) (hx : x ∈ ball) (hs : s ∈ Icc (0:ℝ) 1) (hp : 0 < s) :
    s^3 * (two (fun b => f (mix s x b)))^2 ≤ two f ^ 2 := by
  rw [two_sq]
  have ht : ballAt (-1) = ball := by simp [ballAt,ball]
  apply affine_square (u := -1) (x := (1-s) • x) hp
  · rwa [ht]
  · rw [CompactIntegral.ltwo,body_eq,ht]
    exact le_of_eq (congrArg Real.sqrt (ball_total _).symm)
  · exact fun _ h => ht.symm ▸ mix_ball hx h hs

theorem sample_bound_four {f : Space → ℝ} {x : Space} {s : ℝ}
    (hf : ContinuousOn f ball) (hx : x ∈ ball) (hs : s ∈ Icc (0:ℝ) 1) (hp : 0 < s) :
    four (fun b => f (mix s x b)) ≤ four f * s ^ (-3/4:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (mul_nonneg (four_nn f) (Real.rpow_nonneg hp.le _))
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  rw [show (-3/4:ℝ) * (4:ℕ) = -(3:ℝ) by norm_num,Real.rpow_neg hp.le]
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]
  rw [show 4 = 2*2 by rfl,pow_mul,pow_mul,four_sq,four_sq]
  exact sample_two (f := fun x => f x ^ 2) (x := x) (s := s) (hf.pow 2) hx hs hp

end Average

end TruthMines.Results.VacuumCurvatureContinuation

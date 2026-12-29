module

public import TruthMines.Results.VacuumCurvatureContinuation.MixedBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second to fourth moment smoothing on the ball -/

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

variable {g : Space → ℝ} {s : ℝ}

theorem sample_positive (hn : ∀ x ∈ ball, 0 ≤ g x) (hs : s ∈ Icc (0:ℝ) 1)
    (x : Space) (hx : x ∈ ball) : 0 ≤ sample s g x :=
  setIntegral_nonneg ball_compact.measurableSet fun _ hu => hn _ (mix_ball hx hu hs)

theorem sample_moment (hg : ContinuousOn g ball) (hn : ∀ x ∈ ball, 0 ≤ g x)
    (hs : s ∈ Icc (0:ℝ) 1) (x : Space) (hx : x ∈ ball) :
    sample s g x ^ 2 ≤ cBall^2 * sample s (fun u => g u ^ 2) x := by
  have hm := pow_le_pow_left₀ (sample_positive hn hs _ hx)
    (mass_two (mix_cont hg hs hx)) 2
  rw [mul_pow,two_sq] at hm
  exact hm

theorem sample_l2 (hg : ContinuousOn g ball) (hn : ∀ x ∈ ball, 0 ≤ g x)
    (hs : s ∈ Icc (0:ℝ) 1) :
    two (sample s g) ≤ 3*cBall^2 * two g := by
  have ht := two_nn g
  apply le_of_sq_le_sq _ (by positivity)
  rw [two_sq]
  have hc := (fixed_cont (g := fun x => g x^2) (hg.pow 2) hs).const_mul (cBall^2)
  refine (setIntegral_mono_on (((fixed_cont hg hs).pow 2).integrableOn_compact ball_compact)
    (hc.integrableOn_compact ball_compact) ball_compact.measurableSet
    (sample_moment hg hn hs)).trans ?_
  rw [integral_const_mul]
  have hv : vol ≤ cBall^2 := by
    unfold cBall
    nlinarith [Real.sq_sqrt vol_pos.le,Real.sqrt_nonneg vol]
  have hp := (mix_square hg hs).trans (mul_le_mul_of_nonneg_right hv
    (by positivity : (0:ℝ) ≤ 8 * two g ^ 2))
  refine (mul_le_mul_of_nonneg_left hp (sq_nonneg cBall)).trans ?_
  linarith only [show (0:ℝ) ≤ cBall ^ 4 * two g ^ 2 by positivity]

theorem sample_max (hg : ContinuousOn g ball)
    (hs : s ∈ Icc (0:ℝ) 1) (hp : 0 < s) (x : Space) (hx : x ∈ ball) :
    sample s g x ≤ 3*cBall^2 * two g * s^(-3/2:ℝ) := by
  have hl : two (fun b => g (mix s x b)) ≤ two g * s ^ (-3/2:ℝ) := by
    apply le_of_sq_le_sq _ (mul_nonneg (two_nn g) (Real.rpow_nonneg hp.le _))
    rw [mul_pow,← Real.rpow_mul_natCast hp.le,
      show (-3/2:ℝ) * (2:ℕ) = -(3:ℝ) by norm_num,Real.rpow_neg hp.le]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,← div_eq_mul_inv,
      le_div_iff₀ (by positivity),mul_comm]
    exact sample_two hg hx hs hp
  have hh : 1 ≤ cBall := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hc : cBall ≤ 3*cBall^2 := by nlinarith
  rw [mul_assoc (3*cBall^2)]
  exact (mass_two (mix_cont hg hs hx)).trans
    (mul_le_mul hc hl (two_nn _) (by positivity))

theorem sample_l4 (hg : ContinuousOn g ball) (hn : ∀ x ∈ ball, 0 ≤ g x)
    (hs : s ∈ Icc (0:ℝ) 1) (hp : 0 < s) :
    four (sample s g) ≤ 3*cBall^2 * two g * s^(-3/4:ℝ) := by
  have ht := two_nn g
  apply le_of_sq_le_sq _ (by positivity)
  have hc := fixed_cont hg hs
  have hl (x : Space) (hx : x ∈ ball) : |sample s g x ^ 2| ≤
      3*cBall^2 * two g * s^(-3/2:ℝ) * |sample s g x| := by
    have h₁ := sample_positive hn hs x hx
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg h₁,sq]
    exact mul_le_mul_of_nonneg_right (sample_max hg hs hp x hx) h₁
  rw [four_sq]
  refine (CompactIntegral.ltwo_control (D := D) (f := fun x => sample s g x ^ 2)
    (hc.pow 2) hc (sample_l2 hg hn hs) (by positivity) hl).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,
    show (-3/4:ℝ)*(↑(2:ℕ)) = -3/2 by norm_num]
  ring

end Average

end TruthMines.Results.VacuumCurvatureContinuation

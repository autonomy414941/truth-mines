module

public import TruthMines.Results.VacuumCurvatureContinuation.MaskExchange
public import TruthMines.Results.VacuumCurvatureContinuation.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighting each homothetic average by a local square mean -/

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

theorem near_sample (hg : ContinuousOn g ball) (hn : ∀ x ∈ ball, 0 ≤ g x)
    (hs : s ∈ Icc (0:ℝ) 1) (hp : 0 < s) {x : Space} (hx : x ∈ ball) :
    s^3 * (sample s g x)^2 ≤ cBall^2 * two (masked (2*s) x g)^2 := by
  have he (u : Space) (hu : u ∈ ball) : ‖mix s x u - x‖ ≤ 2*s := by
    rw [mix,sub_smul,one_smul,show x - s • x + s • u - x = s • (u - x)
      by rw [smul_sub]; abel,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (by linarith [in_ball.mp hu,in_ball.mp hx])) hp.le
  have hl := pow_le_pow_left₀ (sample_positive hn hs _ hx)
    (mass_two (mix_cont hg hs hx)) 2
  rw [mul_pow] at hl
  refine (mul_le_mul_of_nonneg_left hl (pow_nonneg hp.le 3)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (local_sample hg hx hs hp (by positivity) he) (sq_nonneg _)

theorem sample_weight (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (hn : ∀ x ∈ ball, 0 ≤ g x) (hs : s ∈ Icc (0:ℝ) 1) (hp : 0 < s) :
    two (fun x => f x * sample s g x) ≤ 4*cBall * peakRms f (2*s) * two g := by
  have h₁ := cBall_pos
  have h₂ := peak_nn hf (2*s)
  have h₃ := two_nn g
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  rw [two_sq,← integral_const_mul]
  have hi := ((((hf.mul (fixed_cont hg hs)).pow 2).const_mul (s^3)).integrableOn_compact
    (μ := volume) ball_compact)
  have hj := ((((hf.pow 2).mul (masked_square_cont hg (2*s))).const_mul (cBall^2)).integrableOn_compact
    (μ := volume) ball_compact)
  have hh : (∫ x in ball, s^3 * (f x * sample s g x)^2) ≤
      ∫ x in ball, cBall^2 * (f x ^ 2 * two (masked (2*s) x g)^2) := by
    refine setIntegral_mono_on hi hj ball_compact.measurableSet fun x hx => ?_
    rw [mul_pow,mul_left_comm (s^3),mul_left_comm (cBall^2)]
    exact mul_le_mul_of_nonneg_left (near_sample hg hn hs hp hx) (sq_nonneg _)
  rw [integral_const_mul (cBall^2)] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (mask_total hf hg (by positivity : 0 < 2*s))
    (sq_nonneg _)).trans ?_)
  linarith only [show 0 ≤ cBall^2 * (peakRms f (2*s))^2 * s^3 * two g ^ 2 by positivity]

end Average

end TruthMines.Results.VacuumCurvatureContinuation

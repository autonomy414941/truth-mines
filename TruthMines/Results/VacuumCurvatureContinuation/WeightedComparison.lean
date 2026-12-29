module

public import TruthMines.Results.VacuumCurvatureContinuation.WeightedAccumulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A multiplier estimate under comparison along segments -/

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

variable {f g k : Space → ℝ}

theorem two_mono (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (hn : ∀ x ∈ ball, 0 ≤ f x) (he : ∀ x ∈ ball, f x ≤ g x) :
    two f ≤ two g := by
  have hh (x : Space) (hx : x ∈ ball) : |f x| ≤ 1 * |g x| := by
    rw [one_mul,abs_of_nonneg (hn x hx)]
    exact (he x hx).trans (le_abs_self _)
  simpa only [one_mul] using
    CompactIntegral.ltwo_control (D := D) hf hg le_rfl zero_le_one hh

theorem scale_mono (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (hn : ∀ x ∈ ball, 0 ≤ f x) (he : ∀ x ∈ ball, f x ≤ g x) :
    scales f ≤ scales g := by
  have hp : (0:ℝ) ≤ 2 := by norm_num
  refine intervalIntegral.integral_mono_on hp (peak_integrable hf le_rfl hp)
    (peak_integrable hg le_rfl hp) fun s _ => ?_
  obtain ⟨z,hz,hh,_⟩ := rms_peak hf s
  rw [hh]
  refine le_trans ?_ (rms_le hg s hz)
  rw [rms_eq,rms_eq]
  exact div_le_div_of_nonneg_right (two_mono (masked_cont hf s z) (masked_cont hg s z)
    (fun x hx => mul_nonneg (cutoff_le s z x).1 (hn x hx))
    (fun x hx => mul_le_mul_of_nonneg_left (he x hx) (cutoff_le s z x).1)) (Real.sqrt_nonneg _)

theorem weighted (hf : ContinuousOn f ball) (hk : ContinuousOn k ball)
    (hg : ContinuousOn g ball) (hnf : ∀ x ∈ ball, 0 ≤ f x)
    (hnk : ∀ x ∈ ball, 0 ≤ k x) (hng : ∀ x ∈ ball, 0 ≤ g x) (h : comparison k g) :
    two (fun x => f x * k x) ≤ scales f * (vol⁻¹ * (3*cBall) * (two k + two g)) := by
  have ha := cBall_pos
  have hp := vol_pos
  have h₁ := two_nn k
  have h₂ := two_nn g
  have h₃ := scales_nn hf
  have he (x : Space) (hx : x ∈ ball) :
      vol * (f x * k x) ≤ (cBall * two k) * f x + f x * accumulated g x := by
    refine le_trans (le_of_eq (by ring : vol * (f x*k x) = f x * (vol*k x))) ?_
    refine (mul_le_mul_of_nonneg_left ((along_segments hk hg h x hx).trans
      (add_le_add (mass_two hk) le_rfl)) (hnf _ hx)).trans_eq ?_
    ring
  have hl := two_mono ((hf.mul hk).const_mul vol)
    ((hf.const_mul (cBall * two k)).add (hf.mul (acc_cont hg)))
    (fun x hx => mul_nonneg hp.le (mul_nonneg (hnf x hx) (hnk x hx))) he
  have hu := hl.trans (two_add (hf.const_mul _) (hf.mul (acc_cont hg)))
  simp only [Pi.mul_apply,two_scale _ hp.le,two_scale f (mul_nonneg ha.le h₁)] at hu
  apply le_of_mul_le_mul_left _ hp
  refine hu.trans ((add_le_add (mul_le_mul_of_nonneg_left (two_scales hf)
    (mul_nonneg ha.le h₁)) (acc_weight hf hg hng)).trans ?_)
  field_simp
  linarith only [show 0 ≤ scales f * two g by positivity]

end Average

end TruthMines.Results.VacuumCurvatureContinuation

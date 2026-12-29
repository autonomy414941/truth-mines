module

public import TruthMines.Results.VacuumCurvatureContinuation.FourthScale
public import TruthMines.Results.VacuumCurvatureContinuation.LineBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two Sobolev estimates requiring only comparison on segments -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

namespace Average

variable {g f : Space → ℝ}

def sobCost := vol⁻¹ * (cBall * four (fun _ => 1) + 12*cBall^2 + 3*cBall)

theorem sob_pos : 0 < sobCost := by
  have hv := vol_pos
  have hc := cBall_pos
  have hd := four_nn (fun _ => 1)
  unfold sobCost
  positivity

theorem gain_four (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (hn : ∀ x ∈ ball, 0 ≤ f x) (hn' : ∀ x ∈ ball, 0 ≤ g x) (h : comparison f g) :
    four f ≤ sobCost * (two f + two g) := by
  have ha := cBall_pos
  have hp := vol_pos
  have h₁ := two_nn f
  have h₂ := two_nn g
  have h₃ := four_nn (fun _ => 1)
  have he (x : Space) (hx : x ∈ ball) :
      f x ≤ (vol⁻¹ * (cBall * two f))*1 + vol⁻¹ * accumulated g x := by
    rw [mul_one,← mul_add,le_inv_mul_iff₀ hp]
    exact (along_segments hf hg h x hx).trans (add_le_add (mass_two hf) le_rfl)
  refine (four_combine (f := fun _ => 1) continuousOn_const (acc_cont hg) hf hn
    (by positivity : 0 ≤ vol⁻¹ * (cBall * two f)) (inv_pos.mpr hp).le he).trans ?_
  have hi := mul_le_mul_of_nonneg_left (acc_four hg hn') (inv_pos.mpr hp).le
  refine (add_le_add le_rfl hi).trans ?_
  unfold sobCost
  linarith only [mul_nonneg (inv_pos.mpr hp).le
    (show 0 ≤ cBall * four (fun _ => 1) * two g + 12*cBall^2 * two f +
      3*cBall*(two f + two g) by positivity)]

theorem gain_product {k : Space → ℝ}
    (hk : ContinuousOn k ball) (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (hk' : ∀ x ∈ ball, 0 ≤ k x) (hn : ∀ x ∈ ball, 0 ≤ f x)
    (hn' : ∀ x ∈ ball, 0 ≤ g x) (h : comparison f g) :
    two (fun x => k x * f x) ≤ scales k * (sobCost * (two f + two g)) := by
  refine (weighted hk hf hg hk' hn hn' h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (scales_nn hk)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (two_nn _) (two_nn _))
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr vol_pos).le
  have hc := cBall_pos
  have hd := four_nn (fun _ => 1)
  exact le_add_of_nonneg_left (by positivity)

theorem gain_inf (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (h : comparison f g) (x : Space) (hx : x ∈ ball) :
    f x ≤ sobCost * (four f + scales g) := by
  have ha := cBall_pos
  have hp := vol_pos
  have h₁ := four_nn f
  have h₂ := scales_nn hg
  have h₃ := four_nn (fun _ => 1)
  have h₄ := (along_segments hf hg h x hx).trans
    (add_le_add (mass_four hf) (line_scales hg hx))
  rw [sobCost, mul_assoc,le_inv_mul_iff₀ hp]
  linarith only [h₄,show 0 ≤ cBall * four (fun _ => 1) * (four f + scales g) +
    cBall^2 * (11 * four f + 12 * scales g) + cBall*(3*four f + 2*scales g) by positivity]

end Average

end TruthMines.Results.VacuumCurvatureContinuation

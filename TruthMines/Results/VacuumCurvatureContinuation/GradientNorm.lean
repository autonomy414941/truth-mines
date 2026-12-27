module

public import TruthMines.Results.VacuumCurvatureContinuation.Section
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial error estimates at exponents two and four -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

variable {g : Tensor} {E : Tetrad} {R Λ t : ℝ}

def normFour (g : Tensor) (E : Tetrad) (j : ℕ) := moment (amplitude g E j)
def unitTwo (g : Tensor) (E : Tetrad) (j : ℕ) (t : ℝ) := two (profile (amplitude g E j) t)

theorem normFour_nn (g : Tensor) (E : Tetrad) (j : ℕ) (t : ℝ) : 0 ≤ normFour g E j t :=
  four_nn _

theorem unitTwo_nn (g : Tensor) (E : Tetrad) (j : ℕ) (t : ℝ) : 0 ≤ unitTwo g E j t :=
  two_nn _

theorem gradient_two (h : Data g E R Λ) (ht : t ∈ Time.span R) (j : ℕ) :
    two (gradient g E Λ j t) ≤ 4*kato Λ j*(-t) *
      (unitTwo g E (j+1) t + moment (connection g E) t * normFour g E j t) := by
  have hf := profile_cont (h.amp_cont (j+1)) ht
  have hg := profile_cont (connection_cont h) ht
  have hu := profile_cont (h.amp_cont j) ht
  have he := CompactIntegral.ltwo_linear (D := D) hf (hg.mul hu) le_rfl
    (two_product hg hu) (coeff_nn h ht j) zero_le_one
  simp only [one_mul,Pi.mul_apply] at he
  exact he

theorem gradient_four (h : Data g E R Λ) (ht : t ∈ Time.span R) (j : ℕ)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ x ∈ ball, profile (amplitude g E j) t x ≤ M) :
    four (gradient g E Λ j t) ≤ 4*kato Λ j*(-t) *
      (normFour g E (j+1) t + moment (connection g E) t * M) := by
  have hf := profile_cont (h.amp_cont (j+1)) ht
  have hg := profile_cont (connection_cont h) ht
  have hc := coeff_nn h ht j
  refine (four_combine hf hg (gradient_cont h ht j) (fun _ _ => gradient_nn h ht _ _)
    hc (mul_nonneg hc hm) ?_).trans_eq ?_
  · intro x hx
    rw [gradient,mul_add]
    refine add_le_add le_rfl ?_
    have ha : 0 ≤ profile (connection g E) t x := connection_nn _ _ _
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb x hx) ha) hc).trans_eq (by ring)
  unfold normFour moment
  ring

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation

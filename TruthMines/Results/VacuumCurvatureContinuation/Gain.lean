module

public import TruthMines.Results.VacuumCurvatureContinuation.NearEnd
public import TruthMines.Results.VacuumCurvatureContinuation.GradientNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing the nonuniform spatial connection -/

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

def stepCost (Λ : ℝ) (j : ℕ) := 2 * sobCost * (1 + factor Λ j)
def small (g : Tensor) (E : Tetrad) (Λ : ℝ) (j : ℕ) (t : ℝ) :=
  (2 * sobCost * factor Λ j) * (-t) * moment (connection g E) t ≤ 1

variable {g : Tensor} {E : Tetrad} {R Λ t : ℝ}

theorem stepCost_pos (hl : 0 < Λ) (j : ℕ) : 0 < stepCost Λ j := by
  have hk := factor_pos hl j
  have hs := sob_pos
  unfold stepCost
  positivity

theorem small_late (h : Data g E R Λ) (hf : finiteCurvature g E R) (j : ℕ) :
    ∀ᶠ t in Time.edge, small g E Λ j t := by
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) sob_pos) (factor_pos h.positive j)
  obtain ⟨r,hr,_,he⟩ := (h.budget hf).small hp
  exact (Time.on_tail hr).mono (fun _ ht => he _ ht)

theorem absorb (hl : 0 < Λ) {j : ℕ} (ht : t < 0) (hs : small g E Λ j t)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : u ≤ sobCost * (v + factor Λ j*(-t) * (w + moment (connection g E) t * u))) :
    u ≤ stepCost Λ j * (v + (-t)*w) := by
  have hk := factor_pos hl j
  have hp := sob_pos
  have hτ := neg_pos.mpr ht
  unfold small at hs
  unfold stepCost
  linarith only [he,mul_le_mul_of_nonneg_right hs hu,show 0 ≤ sobCost*factor Λ j*v by positivity,
    show 0 ≤ sobCost*(-t)*w by positivity]

theorem input_bound (h : Data g E R Λ) (ht : t ∈ Time.span R) {j : ℕ} (hs : small g E Λ j t) :
    input g E Λ j t ≤ stepCost Λ j * (unitTwo g E j t + (-t)*unitTwo g E (j+1) t) :=
  absorb h.positive ht.2 hs (input_nn _ _ _ _ _) (unitTwo_nn _ _ _ _) (unitTwo_nn _ _ _ _)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (gradient_two h ht j)) sob_pos.le)

theorem gain (h : Data g E R Λ) (ht : t ∈ Time.span R) {j : ℕ} (hs : small g E Λ j t) :
    normFour g E j t ≤ stepCost Λ j * (unitTwo g E j t + (-t)*unitTwo g E (j+1) t) :=
  (gain_four (profile_cont (h.amp_cont j) ht) (gradient_cont h ht j)
    (fun _ _ => amp_nn _ _ _ _) (fun _ _ => gradient_nn h ht _ _) (compared h ht j)).trans
    (input_bound h ht hs)

theorem gain_max (h : Data g E R Λ) (ht : t ∈ Time.span R) {j : ℕ} (hs : small g E Λ j t)
    {x : Space} (hx : x ∈ ball) :
    profile (amplitude g E j) t x ≤
      stepCost Λ j * (normFour g E j t + (-t)*normFour g E (j+1) t) := by
  have hf := profile_cont (h.amp_cont j) ht
  obtain ⟨y,hy,he⟩ := ball_compact.exists_isMaxOn ⟨x,hx⟩ hf
  have hg := gain_inf hf (gradient_cont h ht j) (compared h ht j) y hy
  have hu : 0 ≤ profile (amplitude g E j) t y := amp_nn _ _ _ _
  refine (he hx).trans (absorb h.positive ht.2 hs hu (normFour_nn _ _ _ _) (normFour_nn _ _ _ _) ?_)
  exact hg.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (gradient_scales h ht j hu (fun _ hf => he hf))) sob_pos.le)

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation

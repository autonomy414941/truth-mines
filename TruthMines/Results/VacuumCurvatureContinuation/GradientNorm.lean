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

def normFour (g : Tensor) (E : Tetrad) (j : ℕ) := fun t => four (profile (amplitude g E j) t)
def unitTwo (g : Tensor) (E : Tetrad) (j : ℕ) (t : ℝ) := two (profile (amplitude g E j) t)

theorem normFour_nn (g : Tensor) (E : Tetrad) (j : ℕ) (t : ℝ) : 0 ≤ normFour g E j t :=
  four_nn _

theorem unitTwo_nn (g : Tensor) (E : Tetrad) (j : ℕ) (t : ℝ) : 0 ≤ unitTwo g E j t :=
  two_nn _

def input (g : Tensor) (E : Tetrad) (Λ : ℝ) (j : ℕ) (t : ℝ) :=
  sobCost * (unitTwo g E j t + two (gradient g E Λ j t))

theorem input_nn (g : Tensor) (E : Tetrad) (Λ : ℝ) (j : ℕ) (t : ℝ) :
    0 ≤ input g E Λ j t :=
  mul_nonneg sob_pos.le (add_nonneg (unitTwo_nn _ _ _ _) (two_nn _))

theorem input_product (h : Data g E R Λ) (ht : t ∈ Time.span R) (j : ℕ)
    {f : Space → ℝ} (hf : ContinuousOn f ball) (hn : ∀ x ∈ ball, 0 ≤ f x) :
    two (fun x => f x * profile (amplitude g E j) t x) ≤ scales f * input g E Λ j t :=
  gain_product hf (profile_cont (h.amp_cont j) ht) (gradient_cont h ht j)
    hn (fun _ _ => amp_nn _ _ _ _) (fun _ _ => gradient_nn h ht _ _) (compared h ht j)

def factor (Λ : ℝ) (j : ℕ) := 4*kato Λ j*(1+fourCost)

theorem factor_pos (hl : 0 < Λ) (j : ℕ) : 0 < factor Λ j := by
  have hk := kato_pos hl j
  have hv := fourCost_pos
  unfold factor
  positivity

theorem gradient_two (h : Data g E R Λ) (ht : t ∈ Time.span R) (j : ℕ) :
    two (gradient g E Λ j t) ≤ factor Λ j*(-t) *
      (unitTwo g E (j+1) t + moment (connection g E) t * input g E Λ j t) := by
  have hf := profile_cont (h.amp_cont (j+1)) ht
  have hg := profile_cont (connection_cont h) ht
  have hu := profile_cont (h.amp_cont j) ht
  have he := CompactIntegral.ltwo_linear (D := D) hf (hg.mul hu) le_rfl
    (input_product h ht j hg (fun _ _ => connection_nn _ _ _)) (coeff_nn h ht j) zero_le_one
  simp only [one_mul,Pi.mul_apply] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (unitTwo_nn _ _ _ _)
    (mul_nonneg (scales_nn hg) (input_nn _ _ _ _ _))))
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (mul_pos (by norm_num) (kato_pos h.positive _)).le
    (le_add_of_nonneg_right fourCost_pos.le)) (neg_pos.mpr ht.2).le

theorem gradient_scales (h : Data g E R Λ) (ht : t ∈ Time.span R) (j : ℕ)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ x ∈ ball, profile (amplitude g E j) t x ≤ M) :
    scales (gradient g E Λ j t) ≤ factor Λ j*(-t) *
      (normFour g E (j+1) t + moment (connection g E) t * M) := by
  have hf := profile_cont (h.amp_cont (j+1)) ht
  have hg := profile_cont (connection_cont h) ht
  have hc := coeff_nn h ht j
  let b := 4*kato Λ j*(-t)
  have he := scale_mono (gradient_cont h ht j) ((hf.add (hg.const_mul M)).const_mul b)
    (fun _ _ => gradient_nn h ht _ _) (fun x hx => mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hb x hx)
        (show 0 ≤ profile (connection g E) t x from connection_nn _ _ _)).trans_eq
          (mul_comm _ M))) hc)
  rw [scales_scale (hf.add (hg.const_mul M)) hc] at he
  have hl := scales_add hf (hg.const_mul M)
  rw [scales_scale hg hm] at hl
  refine he.trans ((mul_le_mul_of_nonneg_left (hl.trans (add_le_add
    (scales_four hf) le_rfl)) hc).trans ?_)
  unfold factor normFour moment
  linarith only [mul_nonneg hc (four_nn (profile (amplitude g E (j+1)) t)),
    mul_nonneg hc (mul_nonneg fourCost_pos.le (mul_nonneg hm (scales_nn hg)))]

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation

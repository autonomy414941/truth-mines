module

public import TruthMines.Results.VacuumCurvatureContinuation.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of the covariant derivative after one step -/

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

variable {A : Gauge} {t : ℝ} {a f : Space → ℝ} {x : Space} {m : ℝ}

def work (t : ℝ) (a f : Space → ℝ) :=
  4 * lineCost * four a + 128 * lineCost * (-t) * four f

theorem Control.work_nn (h : Control A t a f) : 0 ≤ work t a f := by
  have ht := neg_pos.mpr h.neg
  have ha := four_nn a
  have hf := four_nn f
  have hk := cost_positive
  unfold work
  positivity

theorem Control.expense (h : Control A t a f) (hm : 0 ≤ m) :
    lineCost * (2 * four (fun y => 2*a y) +
      64 * (-t) * four (fun y => 2*f y + 2*m*a y)) ≤ work t a f + m/4 := by
  have ha := h.cont
  have hf := h.curvature
  have hpos := h.positive
  have his (y : Space) (hy : y ∈ ball) : 0 ≤ 2*f y + 2*m*a y := by
    have hs := h.sign y hy
    have hu := hpos y hy
    positivity
  have ht := neg_pos.mpr h.neg
  have hs := four_combine hf ha ((hf.const_mul 2).add (ha.const_mul (2*m)))
    his (a := 2) (b := 2*m) (by norm_num) (by positivity) (fun _ _ => le_rfl)
  rw [four_scale a (by norm_num : (0:ℝ) ≤ 2)]
  have hk := cost_positive
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 64*(-t)))) hk.le).trans ?_
  unfold work
  linarith only [mul_le_mul_of_nonneg_right h.small hm]

theorem Control.defect (h : Control A t a f) (hx : x ∈ ball) (n : ℕ)
    (hm : 0 ≤ m) (hb : ∀ y ∈ ball, ‖rate A (iter A n) (location t y)‖ ≤ m) :
    ‖fderiv ℝ (correct (action A (iter A n))) (location t x) -
      action A (iter A n) (location t x)‖ ≤ work t a f + m/4 := by
  have hw := iter_reg h.reg n
  refine (defect_le (action_smooth h.reg hw) h.neg hx
    (h.cont.const_mul 2) ((h.curvature.const_mul 2).add (h.cont.const_mul (2*m)))
    ?_ ?_ ?_).trans (h.expense hm)
  · intro y hy
    rw [mul_comm]
    exact (action_norm _ _ _).trans (mul_le_mul (h.maj y hy) (h.bound n y hy)
      (norm_nonneg _) (h.positive y hy))
  · intro y hy v u
    refine (rate_bound h.reg hw _ v u (h.field_le y hy) (h.sign y hy) (hb y hy)
      (h.bound n y hy)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.maj y hy) (by positivity)))
      (norm_nonneg _)) (norm_nonneg _)
  · intro y hy
    have hs := h.sign y hy
    have hu := h.positive y hy
    change 0 ≤ 2*f y + 2*m*a y
    positivity

end Average

end TruthMines.Results.VacuumCurvatureContinuation

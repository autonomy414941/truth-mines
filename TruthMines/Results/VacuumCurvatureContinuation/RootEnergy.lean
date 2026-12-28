module

public import TruthMines.Results.VacuumCurvatureContinuation.Comparable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A nonvanishing energy for the linear estimate -/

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
namespace Energy

def lifted (U : ℝ → ℝ) (t : ℝ) := Real.sqrt (1 + U t)
def constant (c : ℝ) := 1 + Real.sqrt c

variable {U : ℝ → ℝ} {c w K y t d z : ℝ}

theorem constant_ge (c : ℝ) : 1 ≤ constant c := le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem lifted_pos (hU : 0 ≤ U t) : 0 < lifted U t :=
  Real.sqrt_pos.mpr (by linarith)

theorem root_compare (h : Comparable c (U t) (w^2)) (hw : 0 ≤ w) :
    w ≤ constant c * lifted U t ∧ lifted U t ≤ constant c * (1+w) := by
  have hu := h.left
  have hp := (lifted_pos (U := U) (t := t) hu).le
  have hh : lifted U t ^ 2 = 1 + U t := Real.sq_sqrt (by positivity)
  have hc : Real.sqrt c ^ 2 = c := Real.sq_sqrt h.pos.le
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one : Real.sqrt c ≤ constant c) hp)
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hp)
    rw [mul_pow,hc,hh]
    exact h.back.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) h.pos.le)
  · have he : lifted U t ≤ 1 + Real.sqrt c * w := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hh,add_sq,mul_pow,hc]
      linarith [h.forward,mul_nonneg (Real.sqrt_nonneg c) hw]
    exact he.trans (by unfold constant;linarith [Real.sqrt_nonneg c])

theorem lifted_rate (h : Comparable c (U t) (w^2)) (hw : 0 ≤ w) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hk : 0 < K) (hd : HasDerivAt U d t) (he : d ≤ K * (z*w^2 + w*y)) :
    ∃ a, HasDerivAt (lifted U) a t ∧
      a ≤ (K * constant c ^ 2) * (z * lifted U t + y) := by
  have hp := lifted_pos (U := U) (t := t) h.left
  have hc := constant_ge c
  have hc' : 0 < constant c := by linarith
  have hi := (hd.const_add 1).sqrt (show 1 + U t ≠ 0 by linarith [h.left])
  refine ⟨d/(2*lifted U t),hi,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have ha := (root_compare h hw).1
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw ha 2) hz
  have h2 := mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_right
    (show constant c ≤ constant c ^ 2 by nlinarith) hp.le)) hy
  refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk.le).trans ?_)
  linarith only [show 0 ≤ K*constant c^2*z*lifted U t^2 by positivity,
    show 0 ≤ K*constant c^2*lifted U t*y by positivity]

end Energy

end TruthMines.Results.VacuumCurvatureContinuation

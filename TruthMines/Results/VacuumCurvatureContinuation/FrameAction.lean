module

public import TruthMines.Results.VacuumCurvatureContinuation.TidalComponents
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identifying the tidal matrix on arbitrary vectors -/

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
namespace Radial

theorem push_first (A : Gauge) (E : Tetrad) (p y : V) (x : Col) :
    field A p (push E p x) y = ∑ i, x i • field A p (push E p (e i)) y := by
  change (oneSlot A p y) (push E p x) = _
  conv_lhs => rw [← expand x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul]; rfl

theorem push_second (A : Gauge) (E : Tetrad) (p y : V) (x : Col) :
    field A p y (push E p x) = ∑ i, x i • field A p y (push E p (e i)) := by
  rw [swap_field,push_first,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [swap_field A p y,smul_neg]

variable {g : Tensor} {E : Tetrad} {R Λ M : ℝ} {p : V}

theorem tidal_column (h : Data g E R Λ) (hp : p ∈ cone R) (v : Col) (n : Idx) :
    operator (table g E p,v) (e n) =
      field (gauge g E) p (push E p v) (push E p (e n)) v := by
  ext a
  rw [operator,columns_e,push_first]
  simp only [sum_apply,smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => congrArg (v m * ·) ?_
  conv_rhs => rw [← expand v]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,frame_entry h hp]

theorem tidal_action (h : Data g E R Λ) (hp : p ∈ cone R) (v w : Col) :
    operator (table g E p,v) w =
      field (gauge g E) p (push E p v) (push E p w) v := by
  conv_lhs => rw [← expand w,map_sum]
  rw [push_second,sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_apply,tidal_column h hp]

theorem tidal_estimate (c : Control g E R Λ M) (hp : p ∈ cone R) (v : Col) :
    ‖operator (table g E p,v)‖ ≤ M^3*‖v‖^2 := by
  have hm := c.positive
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [tidal_action c.data hp]
  have he := c.force p hp (push E p v) (push E p w)
  exact (op_le (he.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (op_le (c.lift p hp) le_rfl) hm.le) (op_le (c.lift p hp) le_rfl)
    (norm_nonneg _) (by positivity))) (le_refl ‖v‖)).trans_eq (by ring)

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

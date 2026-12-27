module

public import TruthMines.Results.VacuumCurvatureContinuation.Tidal
import Mathlib.Tactic.Abel

/-! # Comparing coordinate and frame curvature components -/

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

theorem expand_first (A : Gauge) (p : V) (x y : V) :
    field A p x y = ∑ i, x i • field A p (d i) y := by
  change oneSlot A p y x = _
  conv_lhs => rw [← decompose x,map_sum]
  exact Finset.sum_congr rfl fun i _ => (oneSlot A p y).map_smul _ _

theorem swap_field (A : Gauge) (p x y : V) :
    field A p x y = -field A p y x := by
  unfold Average.field Average.curl
  abel

theorem expand_second (A : Gauge) (p x y : V) :
    field A p x y = ∑ i, y i • field A p x (d i) := by
  rw [swap_field,expand_first,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [swap_field A p x,smul_neg]

theorem view_take {r : ℕ} (e : Idx → Col) (T : GenTensorVal4 (r+1)) (a : Idx)
    (I : Fin r → Idx) :
    view e T (Fin.cons a I) = view e (Frame.take (e a) T) I := by
  rw [view_cons]
  exact weigh_view e (e a) (row T) I

theorem key_entry (g : Tensor) (E : Tetrad) (p : V) (a b m n : Idx) :
    table g E p (key a b m n) =
      ∑ μ, E p m μ * ∑ ν, E p n ν * entry g E p μ ν a b Fin.elim0 := by
  rw [table,key,view_take,view_take,view_cons]
  refine Finset.sum_congr rfl fun μ _ => congrArg (E p m μ * ·) ?_
  rw [view_cons]
  refine Finset.sum_congr rfl fun ν _ => congrArg (E p n ν * ·) ?_
  rw [entry,take_e,take_e]
  rfl

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem frame_entry (h : Data g E R Λ) (hp : p ∈ cone R) (a b m n : Idx) :
    field (gauge g E) p (push E p (e m)) (push E p (e n)) (e b) a =
      sgn a * table g E p (key a b m n) := by
  rw [expand_first,key_entry,Finset.mul_sum]
  simp only [sum_apply,smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    push,ContinuousLinearMap.comp_apply,legs_e]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [expand_second,mul_left_comm]
  change E p m μ * _ = E p m μ * _
  apply congrArg (E p m μ * ·)
  rw [Finset.mul_sum]
  simp only [sum_apply,smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [h.entry_id hp,mul_left_comm]
  rfl

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

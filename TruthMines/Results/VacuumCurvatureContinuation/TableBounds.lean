module

public import TruthMines.Results.VacuumCurvatureContinuation.Entries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A first derivative bound with no coordinate regularity cost -/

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

variable {g : Tensor} {E : Tetrad} {R Λ M : ℝ} {p : V}

theorem table_le (c : Control g E R Λ M) (hp : p ∈ cone R) (I : Fin 4 → Idx) :
    |table g E p I| ≤ M := by
  refine (view_le c.data hp _ _).trans ?_
  have he := c.curv p hp
  rw [size_eq] at he
  exact he

theorem rotation_le (c : Control g E R Λ M) (hp : p ∈ cone R)
    (μ a b : Idx) : |rotation g E p μ a b| ≤ M :=
  (coordinate_abs _ _).trans
    ((op_le (op_le (c.connection _ hp) (d_len μ).le) (e_len a).le).trans_eq (by ring))

theorem slot_le (c : Control g E R Λ M) (hp : p ∈ cone R) (μ : Idx) (I : Fin 4 → Idx) :
    |slots (rotation g E p μ) (table g E p) I| ≤ 4*(4*(M*M)) :=
  sum_abs4 fun _ => sum_abs4 fun j =>
    bound_mul (rotation_le c hp μ _ j) (table_le c hp _)

theorem row_le (c : Control g E R Λ M) (hp : p ∈ cone R) (μ : Idx) (I : Fin 4 → Idx) :
    |view (E p) (row (covDerivGen4 g (riemannGen4 g) p) μ) I| ≤ scale Λ * M := by
  refine (view_le c.data hp _ _).trans ?_
  have he : row (covDerivGen4 g (riemannGen4 g) p) μ =
      Frame.take (e μ) (covDerivGen4 g (riemannGen4 g) p) := funext fun _ => (take_e _ _ _).symm
  rw [he]
  exact (c.data.take_bound hp (c.data.length_coord hp μ) _).trans
    (mul_le_mul_of_nonneg_left (c.grad p hp) (scale_pos c.data.positive).le)

def tableCost (Λ M : ℝ) := 4*(scale Λ * M + 4*(4*(M*M)))

theorem table_bound (c : Control g E R Λ M) (hp : p ∈ cone R) :
    ‖fderiv ℝ (table g E) p‖ ≤ tableCost Λ M := by
  have hm := c.positive
  have hs := scale_pos c.data.positive
  unfold tableCost
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply direction_le
  intro μ
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro I
  rw [Real.norm_eq_abs,table_rate c.data hp]
  exact (abs_add_le _ _).trans (add_le_add (row_le c hp μ I) (slot_le c hp μ I))

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

module

public import TruthMines.Results.VacuumCurvatureContinuation.RadialSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Error terms relative to the flat Jacobi equations -/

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

namespace Holds

variable {g : Tensor} {E : Tetrad} {R Λ M s : ℝ} {f : Family g E} {u : V}

theorem drift_link (h : Holds f R u) (c : Control g E R Λ M) (hs : s ∈ Icc (0:ℝ) 1)
    {W : Parcel → Col} {N : ℝ} (hw : ‖W (s,u)‖ ≤ N) :
    ‖diff axis W (s,u) - f.cov axis W (s,u)‖ ≤ 2*M^3*‖shot u‖*N := by
  rw [Family.cov,sub_add_cancel_left,norm_neg]
  have hb := h.radial_link c hs
  exact op_le (hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left c.mono (by norm_num)) (norm_nonneg _))) hw

theorem force_le (h : Holds f R u) (c : Control g E R Λ M) (hs : s ∈ Icc (0:ℝ) 1)
    (i : Parcel) {N : ℝ} (hx : ‖f.X i (s,u)‖ ≤ N) :
    ‖field (gauge g E) (f.pos (s,u)) (diff axis f.pos (s,u)) (diff i f.pos (s,u))‖ ≤
      2*M^3*‖shot u‖*N := by
  have hm := c.positive
  refine (c.force _ (h.inCone s hs) _ _).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (h.speed_bound c hs) hm.le)
    ((h.variation c hs i).trans (mul_le_mul_of_nonneg_left hx hm.le))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem jacobi_le (h : Holds f R u) (c : Control g E R Λ M) (hs : s ∈ Icc (0:ℝ) 1)
    (i : Parcel) {N : ℝ} (hx : ‖f.X i (s,u)‖ ≤ N) :
    ‖diff axis (f.X i) (s,u) - f.J i (s,u)‖ ≤ bend M*‖shot u‖*N := by
  rw [← Family.jacobi c.data (h.ok s hs) (h.inCone s hs)]
  have hm := c.positive
  have hn := (norm_nonneg _).trans hx
  refine (h.drift_link c hs hx).trans ?_
  unfold bend
  linarith [show 0 ≤ M^3*‖shot u‖*N by positivity]

theorem accel_le (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (i : Parcel) {N : ℝ} (hx : ‖f.X i (s,u)‖ ≤ N)
    (hj : ‖f.J i (s,u)‖ ≤ N) :
    ‖diff axis (f.J i) (s,u)‖ ≤ bend M*‖shot u‖*N := by
  have hm := c.positive
  have hn := (norm_nonneg _).trans hx
  have he : ‖f.cov axis (f.J i) (s,u)‖ ≤ 2*M^3*‖shot u‖*N*2 := by
    rw [Family.accel (h.ok s hs)]
    exact op_le (h.force_le c hs i hx) ((h.vel hs).trans (by linarith [hu.1]))
  refine (le_trans (sub_le_iff_le_add.mp
    ((norm_sub_norm_le _ _).trans (h.drift_link c hs hj))) ((add_le_add le_rfl he).trans ?_))
  unfold bend
  linarith [show 0 ≤ M^3*‖shot u‖*N by positivity]

end Holds

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

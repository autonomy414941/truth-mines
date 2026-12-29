module

public import TruthMines.Results.VacuumCurvatureContinuation.Forcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The error in the mixed velocity equation -/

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

open Holds

theorem sum_four {x y z w : Col} {X Y Z W : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y)
    (hz : ‖z‖ ≤ Z) (hw : ‖w‖ ≤ W) : ‖x+y+z+w‖ ≤ X+Y+Z+W :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hx hy)) hz)) hw)

namespace Safe

variable {g : Tensor} {E : Tetrad} {R Λ M N s : ℝ} {f : Family g E} {u i k : V}

theorem speed_error (h : Safe f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (hi : ‖i‖ ≤ 1) (hk : ‖k‖ ≤ 1) (hn : rateBound g E R M N)
    {D : ℝ} (huu : ‖f.positionJet (label i) (label k) (s,u)‖ ≤ D)
    (hvv : ‖f.speedJet (label i) (label k) (s,u)‖ ≤ D) :
    ‖diff axis (f.speedJet (label i) (label k)) (s,u)‖ ≤ source M N + bend M * ‖shot u‖ * D := by
  have hm := c.positive
  have hd := (norm_nonneg _).trans huu
  have hb := h.drift_link c hs (W := f.speedJet (label i) (label k)) hvv
  have hx := h.primary c hu hs hi
  have he := sum_four (h.term c hu hs hi hk huu)
    (op_le (hn f u h.toHolds hu s hs k hk) hx.1)
    (op_le (h.link_k c hu hs hk) (op_le (h.potential_le c hu hs) hx.1))
    (op_le (h.curvature_k c hu hs hk) hx.2)
  have hh := sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hb)
  rw [Family.speed_eq c.data (h.ok s hs) (h.interior_pos s hs)] at hh
  refine hh.trans ((add_le_add le_rfl he).trans ?_)
  unfold source bend
  linarith [show 0 ≤ M^3*‖shot u‖*D by positivity]

end Safe

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

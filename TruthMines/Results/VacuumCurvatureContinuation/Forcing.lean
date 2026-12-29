module

public import TruthMines.Results.VacuumCurvatureContinuation.PotentialRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Inhomogeneous terms of the second system -/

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

def source (M N : ℝ) :=
  2*(4*M^3*(4*M^3*(4*M))) + N*(4*M) + 2*M^3*(4*M)*(4*M)

theorem source_nn {M N : ℝ} (hm : 0 < M) (hn : 0 ≤ N) : 0 ≤ source M N := by
  unfold source
  positivity

namespace Safe

variable {g : Tensor} {E : Tetrad} {R Λ M N s : ℝ} {f : Family g E} {u i k : V}

theorem term (h : Safe f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (hi : ‖i‖ ≤ 1) (hk : ‖k‖ ≤ 1) {D : ℝ}
    (huu : ‖f.positionJet (label i) (label k) (s,u)‖ ≤ D) :
    ‖f.potential (s,u) (diff (label k) (f.X (label i)) (s,u))‖ ≤
      4*M^3*‖shot u‖*D + 4*M^3*(4*M^3*(4*M)) := by
  have he := op_le (h.link_k c hu hs hk) (h.primary c hu hs hi).1
  have hh : ‖diff (label k) (f.X (label i)) (s,u)‖ ≤ D + 4*M^3*(4*M) :=
    (norm_from_sum _ _).trans (add_le_add huu he)
  have hm := c.positive
  refine (op_le (h.potential_small c hu hs) hh).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) hu.1) (by positivity))

theorem position_error (h : Safe f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (hi : ‖i‖ ≤ 1) (hk : ‖k‖ ≤ 1) (hn : 0 ≤ N) {D : ℝ}
    (huu : ‖f.positionJet (label i) (label k) (s,u)‖ ≤ D) :
    ‖diff axis (f.positionJet (label i) (label k)) (s,u) -
        f.speedJet (label i) (label k) (s,u)‖ ≤ source M N + bend M * ‖shot u‖ * D := by
  have hm := c.positive
  have hd := (norm_nonneg _).trans huu
  have hb := h.drift_link c hs (W := f.positionJet (label i) (label k)) huu
  have he := op_le (h.curvature_k c hu hs hk) (h.primary c hu hs hi).1
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (f.cov axis (f.positionJet (label i) (label k)) (s,u)) _).trans ?_
  rw [Family.position_eq c.data (h.ok s hs) (h.interior_pos s hs)] at hb ⊢
  rw [add_sub_cancel_left]
  refine (add_le_add hb he).trans ?_
  unfold source bend
  linarith [show 0 ≤ M^3*‖shot u‖*D by positivity,
    show 0 ≤ 4*M^3*(4*M^3*(4*M)) by positivity,show 0 ≤ N*(4*M) by positivity]

end Safe

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

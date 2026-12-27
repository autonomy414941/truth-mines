module

public import TruthMines.Results.VacuumCurvatureContinuation.JacobiError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform Jacobi control for rays remaining in the cone -/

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

theorem first (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (i : V) :
    (‖f.X (label i) (s,u)‖ ≤ 4*M*‖i‖ ∧ ‖f.J (label i) (s,u)‖ ≤ 4*M*‖i‖) ∧
    ‖f.X (label i) (s,u) - s • shot i - co g E (orig u) (orig i)‖ ≤
      costX M*‖shot u‖*‖i‖ := by
  let x := f.X (label i)
  let y := f.J (label i)
  have hx0 : x (0,u) = co g E (orig u) (orig i) := f.initial_X u i
  have hy0 : y (0,u) = shot i := f.initial_J u i c.data h.origin
  have hm := c.positive
  have hi : ‖x (0,u)‖ + ‖y (0,u)‖ ≤ 2*M*‖i‖ := by
    rw [hx0,hy0]
    have he := op_le (c.dual _ h.origin) (orig_le i)
    linarith [shot_le i,le_mul_of_one_le_left (norm_nonneg i) c.one]
  have hh := drift (x := fun t => x (t,u)) (y := fun t => y (t,u))
    (dx := fun t => diff axis x (t,u)) (dy := fun t => diff axis y (t,u))
    (le_refl 0) (mul_nonneg c.bend_pos.le (norm_nonneg _)) hu.2 hi
    (fun t ht => axis_rate ((Family.X_reg c.data (h.inCone t ht) _).differentiableAt (by simp)))
    (fun t ht => axis_rate ((Family.J_reg (h.ok t ht) _).differentiableAt (by simp)))
    (fun t ht => by
      rw [zero_add]
      exact h.jacobi_le c ht _ (le_max_left _ _))
    (fun t ht => by
      rw [zero_add]
      exact h.accel_le c hu ht _ (le_max_left _ _) (le_max_right _ _)) s hs
  have he : 2 * (2*M*‖i‖) + 4*0 = 4*M*‖i‖ := by ring
  rw [he,magnitude,max_le_iff,hx0,hy0] at hh
  exact ⟨hh.1,hh.2.trans_eq (by unfold costX; ring)⟩

theorem basis_drift (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (i : V) :
    ‖co g E (f.pos (s,u)) (fderiv ℝ (fun v => f.pos (s,v)) u i) -
        (co g E (orig u) (orig i) + s • shot i)‖ ≤ costX M*‖shot u‖*‖i‖ := by
  have hd : fderiv ℝ (fun v => f.pos (s,v)) u i = diff (label i) f.pos (s,u) :=
    label_rate (f.pos_diff (s,u)) _
  rw [hd, add_comm, ← sub_sub]
  exact (h.first c hu hs i).2

end Holds

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

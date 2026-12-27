module

public import TruthMines.Results.VacuumCurvatureContinuation.CentralClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reparametrizing the centers of the rays -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

structure Setup (g : Tensor) (E : Tetrad) (R Λ M r : ℝ) where
  size : Small R Λ M r
  ctrl : Control g E R Λ M
  facing : Facing g E R Λ

namespace Setup

variable {g : Tensor} {E : Tetrad} {R Λ M r s : ℝ} (c : Setup g E R Λ M r)

def back : ℝ → ℝ := (clock_change c.ctrl c.facing).homeo.symm

include c in
theorem depth : clock g E (-r) < 0 :=
  clock_negative c.ctrl c.facing ⟨neg_le_neg c.size.lt.le,neg_neg_of_pos c.size.pos⟩

theorem in_range (hs : s ∈ Ioo (clock g E (-r)) 0) :
    s ∈ (clock_change c.ctrl c.facing).homeo.target := by
  obtain ⟨t,ht,he⟩ := clock_range c.size c.ctrl hs
  exact ⟨t,⟨(neg_lt_neg c.size.lt).trans ht.1,ht.2⟩,he⟩

theorem back_local (hs : s ∈ Ioo (clock g E (-r)) 0) :
    c.back s ∈ Ioo (-r) 0 := by
  obtain ⟨t,ht,he⟩ := clock_range c.size c.ctrl hs
  have hh : t ∈ (clock_change c.ctrl c.facing).homeo.source :=
    ⟨(neg_lt_neg c.size.lt).trans ht.1,ht.2⟩
  have hi : c.back (clock g E t) = t := (clock_change c.ctrl c.facing).homeo.left_inv hh
  rw [← he,hi]
  exact ht

theorem back_mem (hs : s ∈ Ioo (clock g E (-r)) 0) :
    c.back s ∈ Ioo (-R) 0 :=
  (clock_change c.ctrl c.facing).homeo.map_target (c.in_range hs)

theorem recover (hs : s ∈ Ioo (clock g E (-r)) 0) :
    remaining g E 0 (c.back s) 0 = -s :=
  neg_eq_iff_eq_neg.mp ((clock_change c.ctrl c.facing).homeo.right_inv (c.in_range hs))

theorem back_smooth (hs : s ∈ Ioo (clock g E (-r)) 0) :
    ContDiffAt ℝ ∞ c.back s := (clock_change c.ctrl c.facing).inv_smooth (c.in_range hs)

theorem back_rate (hs : s ∈ Ioo (clock g E (-r)) 0) :
    HasDerivAt c.back (tangent g E (c.back s) 0)⁻¹ s :=
  (clock_change c.ctrl c.facing).homeo.hasDerivAt_symm (c.in_range hs)
    (clock_deriv_pos c.ctrl c.facing (c.back_mem hs)).ne' (clock_rate c.ctrl (c.back_mem hs))

theorem elapsed (hs : s ∈ Ioo (clock g E (-r)) 0) :
    -(c.back s) ≤ (2*Λ^2)*(-s) := by
  have ht := c.back_mem hs
  have hh := remaining_time c.ctrl c.facing ht.1.le ht.2.le le_rfl
  rwa [zero_sub,c.recover hs,inv_mul_le_iff₀ (clock_positive c.ctrl.data.positive)] at hh

theorem factor (hs : s ∈ Ioo (clock g E (-r)) 0) :
    (tangent g E (c.back s) 0)⁻¹ ∈ Ioc (0:ℝ) (2*Λ^2) := by
  have ht := c.back_mem hs
  have he := tangent_min c.ctrl.data c.facing ⟨ht.1.le,ht.2.le⟩
  exact ⟨inv_pos.mpr (clock_deriv_pos c.ctrl c.facing ht),
    (inv_anti₀ (inv_pos.mpr (clock_positive c.ctrl.data.positive)) he).trans_eq (inv_inv _)⟩

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation

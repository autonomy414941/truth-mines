module

public import TruthMines.Results.VacuumCurvatureContinuation.CausalPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The time leg of the old frame is future for all causal directions -/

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

variable {g : Tensor} {E : Tetrad} {R Λ M : ℝ} {p v : V}

theorem light_norm {x : V} (h : forward x) : ‖x‖ ≤ 2*x 0 := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) h.time)
  rw [norm_eq]
  nlinarith [(pow_le_pow_left₀ (norm_nonneg _) (show ‖space x‖ ≤ x 0 from h) 2)]

theorem to_frame (h : Data g E R Λ) (b : Facing g E R Λ)
    (hp : p ∈ cone R) (hv : causal g p v) :
    0 < localize g E p v 0 ∧ ‖localize g E p v‖ ≤ 2*localize g E p v 0 := by
  have hi : mink (localize g E p v) (localize g E p v) ≤ 0 := by
    rw [local_mink h hp]
    exact hv.2
  have hj : 0 < -mink (localize g E p v) (north g E p) := by
    rw [b.reading _ hp]
    exact mul_pos ((inv_pos.mpr h.positive).trans_le (b.bounds _ hp).1) hv.1
  obtain ⟨ht,hs⟩ := nonzero_forward hi (b.unit _ hp) (b.time _ hp) hj
  exact ⟨ht,light_norm hs⟩

theorem undo (c : Control g E R Λ M) (hp : p ∈ cone R) (v : V) :
    ‖v‖ ≤ M*‖localize g E p v‖ := by
  exact (show ‖v‖ = ‖realize E p (localize g E p v)‖ by rw [realize_local c.data hp]).trans_le
    (op_le (L := push E p) (c.lift _ hp) (flat_le (localize g E p v)))

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation

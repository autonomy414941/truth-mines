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

theorem nonzero_forward {x y : V} (hx : mink x x ≤ 0) (hy : mink y y = -1)
    (ht : y 0 ∈ Icc 1 Λ) (hxy : 0 < -mink x y) :
    0 < x 0 ∧ forward x := by
  rw [mink_sq] at hx
  have hx₀ : 0 < x 0 := by
    by_contra! hn
    have h : forward (-x) := by
      change ‖spatialMap (-x)‖ ≤ _
      rw [map_neg,norm_neg,spatialMap_apply]
      exact le_of_sq_le_sq (by simp; linarith) (by simp; linarith)
    have ha := h.pair hy ht
    rw [mink_inner] at ha hxy
    rw [← spatialMap_apply,map_neg,spatialMap_apply,inner_neg_left] at ha
    have hl := zero_lt_one.trans_le (ht.1.trans ht.2)
    have he := (mul_nonneg (inv_pos.mpr (by positivity : 0 < 2*Λ)).le h.time).trans ha
    rw [show (-x) 0 = -x 0 from rfl] at he
    linarith
  exact ⟨hx₀,le_of_sq_le_sq (by linarith) hx₀.le⟩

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

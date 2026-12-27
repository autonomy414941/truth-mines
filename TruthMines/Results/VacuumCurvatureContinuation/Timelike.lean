module

public import TruthMines.Results.VacuumCurvatureContinuation.Lorentz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Uniform timelikeness before normalization -/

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
namespace Frame

def close (x : Col) := ‖x - pole‖ ≤ 1/16

variable {x : Col}

theorem close.norm (h : close x) : ‖x‖ ≤ 2 := by
  have hl := norm_le_norm_sub_add x pole
  rw [pole_norm] at hl
  unfold close at h
  linarith

theorem close.time (h : close x) : x 0 ∈ Icc (15/16:ℝ) (17/16) := by
  have hl := (coordinate_abs (x - pole) 0).trans h
  simp only [Pi.sub_apply,pole,Pi.single_eq_same,abs_le] at hl
  constructor <;> linarith

theorem close.spatial (h : close x) {i : Idx} (hi : i ≠ 0) : x i ^ 2 ≤ (1/16:ℝ)^2 := by
  have hl := (coordinate_abs (x - pole) i).trans h
  simp [pole,hi] at hl
  exact sq_le_sq.mpr (by simpa using hl)

theorem eta_formula (x y : Col) :
    eta x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  norm_num [eta,sgn,Fin.sum_univ_four]

theorem close.safe (h : close x) : 1/2 ≤ -eta x x := by
  rw [eta_formula]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/16) h.time.1 2
  linarith [h.spatial (i := 1) (by decide),h.spatial (i := 2) (by decide),
    h.spatial (i := 3) (by decide)]

end Frame

end TruthMines.Results.VacuumCurvatureContinuation

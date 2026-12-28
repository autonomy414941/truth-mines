module

public import TruthMines.Results.VacuumCurvatureContinuation.InducedConnection

/-! # Connection transformation for a free pair of tangent vectors -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
namespace Terminal

def term (g : Tensor) (q v u : V) := vec (symbol g q v (flat u))

variable {g m : Tensor} {F : V → V} {q : V}

def transforms (g m : Tensor) (F : V → V) (q : V) :=
  ∀ a b : Idx, fderiv ℝ F q (coefficients g q a b) = acceleration m F q (d a) (d b)

theorem term_basis (g : Tensor) (q : V) (a b : Idx) :
    term g q (d a) (d b) = coefficients g q a b := by
  rw [term,flat_d,coefficients]
  apply congrArg vec
  funext i
  rw [symbol_coord]
  rfl

theorem natural (hf : ContDiffAt ℝ ∞ F q) (h : transforms g m F q) (v u : V) :
    let L := fderiv ℝ F q
    L (term g q v u) = fderiv ℝ (fderiv ℝ F) q v u + term m (F q) (L v) (L u) := by
  intro L
  have hd := (show ContDiffAt ℝ ∞ (fderiv ℝ F) q from hf.fderiv_right (by simp)).differentiableAt (by simp)
  have hc (a b : Idx) :
      L (term g q (d a) (d b)) = fderiv ℝ (fderiv ℝ F) q (d a) (d b) +
        term m (F q) (L (d a)) (L (d b)) := by
    rw [term_basis]
    refine (h a b).trans ?_
    unfold acceleration Fermi.column
    rw [eval_deriv hd]
    rfl
  have hv (b : Idx) : L (term g q v (d b)) =
      fderiv ℝ (fderiv ℝ F) q v (d b) + term m (F q) (L v) (L (d b)) := by
    rw [← decompose v]
    simp only [term,map_sum,sum_apply,map_smul,smul_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← smul_add]
    exact congrArg (v a • ·) (hc a b)
  rw [← decompose u]
  simp only [term,map_sum,map_smul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← smul_add]
  exact congrArg (u b • ·) (hv b)

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation

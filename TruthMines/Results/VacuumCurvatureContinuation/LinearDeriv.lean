module

public import TruthMines.Results.VacuumCurvatureContinuation.Columns

/-! # Directional differentiation of operator fields -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

open Average
namespace Frame

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : V → Y →L[ℝ] Z} {g : V → X →L[ℝ] Y} {u : V → Y} {p : V}

theorem eval_deriv (h : DifferentiableAt ℝ f p) (y : Y) (v : V) :
    fderiv ℝ (fun q => f q y) p v = fderiv ℝ f p v y :=
  congrArg (fun L => L v) ((ContinuousLinearMap.apply ℝ Z y).hasFDerivAt.comp p
    h.hasFDerivAt).fderiv

theorem apply_deriv (hf : DifferentiableAt ℝ f p) (hu : DifferentiableAt ℝ u p) (v : V) :
    fderiv ℝ (fun q => f q (u q)) p v =
      f p (fderiv ℝ u p v) + fderiv ℝ f p v (u p) :=
  congrArg (fun L => L v) (hf.hasFDerivAt.clm_apply hu.hasFDerivAt).fderiv

theorem compose_deriv (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v : V) :
    fderiv ℝ (fun q => (f q).comp (g q)) p v =
      (f p).comp (fderiv ℝ g p v) + (fderiv ℝ f p v).comp (g p) :=
  congrArg (fun L => L v) (hf.hasFDerivAt.clm_comp hg.hasFDerivAt).fderiv

theorem index_deriv {w : V → Col} (hw : DifferentiableAt ℝ w p) (i : Idx) (v : V) :
    fderiv ℝ (fun q => w q i) p v = fderiv ℝ w p v i :=
  congrArg (fun L => L v) ((read i).hasFDerivAt.comp p hw.hasFDerivAt).fderiv

theorem direction_deriv {f : V → End} (hf : DifferentiableAt ℝ f p)
    (w : Col) (i : Idx) (v : V) :
    fderiv ℝ (fun q => f q w i) p v = fderiv ℝ f p v w i := by
  rw [index_deriv (hf.clm_apply (differentiableAt_const w)),eval_deriv hf]

end Frame

end TruthMines.Results.VacuumCurvatureContinuation

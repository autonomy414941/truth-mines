module

public import TruthMines.Results.VacuumCurvatureContinuation.NewWindow

/-! # Covariant acceleration of a coordinate column in the old frame -/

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

def column (F : V → V) (b : V) (x : V) := fderiv ℝ F x b

def acceleration (g : Tensor) (F : V → V) (q a b : V) :=
  fderiv ℝ (column F b) q a +
    vec (symbol g (F q) (column F a q) (flat (column F b q)))

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {F : V → V} {q : V}

theorem column_smooth (hf : ContDiffAt ℝ ∞ F q) (b : V) :
    ContDiffAt ℝ ∞ (column F b) q :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem acceleration_frame (h : Data g E R Λ) (hf : ContDiffAt ℝ ∞ F q)
    (hp : F q ∈ cone R) (a b : V) :
    co g E (F q) (acceleration g F q a b) =
      flat (fderiv ℝ (fun x => jac g E F x b) q a) +
      gauge g E (F q) (column F a q) (flat (jac g E F q b)) := by
  have hh := (co_smooth h hp).differentiableAt (by simp)
  have hd := hf.differentiableAt (by simp)
  have hr := (column_smooth hf b).differentiableAt (by simp)
  have hs := (hh.comp q hd).clm_apply hr
  have hm : DifferentiableAt ℝ (fun x => jac g E F x b) q :=
    vec.differentiableAt.comp q hs
  let z := fun x => jac g E F x b
  have he : flat ∘ z = (fun x => (co g E ∘ F) x (column F b x)) := rfl
  have hz : flat (z q) = co g E (F q) (column F b q) := rfl
  change _ = flat (fderiv ℝ z q a) + gauge g E (F q) (column F a q) (flat (z q))
  rw [← ContinuousLinearMap.comp_apply,
    ← (flat.hasFDerivAt.comp q hm.hasFDerivAt).fderiv,he,apply_deriv (hh.comp q hd) hr,
    fderiv_comp q hh hd,ContinuousLinearMap.comp_apply,hz,add_assoc,
    show fderiv ℝ F q a = column F a q from rfl,co_rate h hp,acceleration,map_add]
  rfl

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation

module

public import TruthMines.Results.VacuumCurvatureContinuation.MixedControl
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Smooth changes of coordinates on an open set -/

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

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

structure Change (S : Set Y) (f : Y → Y) : Prop where
  opens : IsOpen S
  inj : InjOn f S
  smooth : ∀ x ∈ S, ContDiffAt ℝ ∞ f x
  regular : ∀ x ∈ S, Function.Injective (fderiv ℝ f x)

namespace Change
variable {S : Set Y} {f : Y → Y}

def linear (h : Change S f) {x : Y} (hx : x ∈ S) : Y ≃L[ℝ] Y :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap (h.regular x hx)).toContinuousLinearEquiv

theorem derivative (h : Change S f) {x : Y} (hx : x ∈ S) :
    HasStrictFDerivAt f (h.linear hx).toContinuousLinearMap x :=
  (h.smooth x hx).hasStrictFDerivAt (by simp)

theorem open_map (h : Change S f) : IsOpenMap (S.domRestrict f) := by
  let := FiniteDimensional.complete ℝ Y
  rw [isOpenMap_iff_nhds_le]
  intro x
  change 𝓝 (f x) ≤ map (f ∘ (Subtype.val : S → Y)) (𝓝 x)
  rw [← Filter.map_map, (h.opens.isOpenEmbedding_subtypeVal.map_nhds_eq x)]
  exact (h.derivative x.property).map_nhds_eq_of_equiv.ge

def homeo (h : Change S f) : OpenPartialHomeomorph Y Y :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (h.inj.toPartialEquiv f S)
    (fun x hx => (h.smooth x hx).continuousAt.continuousWithinAt) h.open_map h.opens

@[simp] theorem source_eq (h : Change S f) : h.homeo.source = S := rfl
@[simp] theorem target_eq (h : Change S f) : h.homeo.target = f '' S := rfl
@[simp] theorem apply_eq (h : Change S f) (x : Y) : h.homeo x = f x := rfl

theorem inv_smooth (h : Change S f) {x : Y} (hx : x ∈ h.homeo.target) :
    ContDiffAt ℝ ∞ h.homeo.symm x := by
  let := FiniteDimensional.complete ℝ Y
  have hu : h.homeo.symm x ∈ S := h.homeo.map_target hx
  exact h.homeo.contDiffAt_symm hx (h.derivative hu).hasFDerivAt (h.smooth _ hu)

end Change

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation

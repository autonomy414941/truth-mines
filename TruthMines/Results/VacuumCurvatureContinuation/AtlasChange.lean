module

public import TruthMines.Results.VacuumCurvatureContinuation.InverseSign

/-! # An oriented change of coordinates inside a vacuum chart -/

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

namespace Change

variable {S : Set V} {f : V → V} (h : Change S f)
  {X : Type*} [TopologicalSpace X] {atlas : SmoothOrientedAtlas4 X}
  {e : OpenPartialHomeomorph X V}

def chart (e : OpenPartialHomeomorph X V) := e.trans h.homeo.symm

theorem chart_target (hi : MapsTo f S e.target) : (h.chart e).target = S := by
  ext x
  exact ⟨fun hx => hx.1,fun hx => ⟨hx,hi hx⟩⟩

theorem compatible (he : IsCompatibleOrientedChart4 atlas e)
    (hd : direct S f) : IsCompatibleOrientedChart4 atlas (h.chart e) := by
  have ht (e₀ : OpenPartialHomeomorph X V) :
      IsOpen (e.symm ⁻¹' e₀.source ∩ e.target) := by
    rw [inter_comm]
    exact e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
  have hu (e₀ : OpenPartialHomeomorph X V) :
      IsOpen (e₀.symm ⁻¹' e.source ∩ e₀.target) := by
    rw [inter_comm]
    exact e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target e.open_source
  refine ⟨?_,?_,?_,?_⟩
  · intro e₀ h₀ q hq
    have hx : f q ∈ e.symm ⁻¹' e₀.source ∩ e.target := ⟨hq.1,hq.2.2⟩
    exact (((he.contDiff_to_atlas e₀ h₀).contDiffAt ((ht _).mem_nhds hx)).comp q
      (h.smooth _ hq.2.1)).contDiffWithinAt
  · intro e₀ h₀ q hq
    have hx : f q ∈ e.symm ⁻¹' e₀.source ∩ e.target := ⟨hq.1,hq.2.2⟩
    have ha := ((he.contDiff_to_atlas e₀ h₀).contDiffAt
      ((ht _).mem_nhds hx)).differentiableAt (by simp)
    change 0 < orient ((e₀ ∘ e.symm) ∘ f) q
    rw [orient_comp ha ((h.smooth q hq.2.1).differentiableAt (by simp))]
    exact mul_pos (he.orient_to_atlas e₀ h₀ _ hx) (hd _ hq.2.1)
  · intro e₀ h₀ y hy
    have hx : y ∈ e₀.symm ⁻¹' e.source ∩ e₀.target := ⟨hy.1.1,hy.2⟩
    have hm : (e ∘ e₀.symm) y ∈ h.homeo.target := hy.1.2
    exact ((h.inv_smooth hm).comp y
      ((he.contDiff_from_atlas e₀ h₀).contDiffAt ((hu _).mem_nhds hx))).contDiffWithinAt
  · intro e₀ h₀ y hy
    have hx : y ∈ e₀.symm ⁻¹' e.source ∩ e₀.target := ⟨hy.1.1,hy.2⟩
    have hm : (e ∘ e₀.symm) y ∈ h.homeo.target := hy.1.2
    have hb := ((he.contDiff_from_atlas e₀ h₀).contDiffAt
      ((hu _).mem_nhds hx)).differentiableAt (by simp)
    change 0 < orient (h.homeo.symm ∘ (e ∘ e₀.symm)) y
    rw [orient_comp ((h.inv_smooth hm).differentiableAt (by simp)) hb]
    exact mul_pos (h.inv_direct hd _ hm) (he.orient_from_atlas e₀ h₀ _ hx)

end Change

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation

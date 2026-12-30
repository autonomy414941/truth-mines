/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombSliceProduct
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombCrossingEnergy
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RealLinkReflectionGeometry
import Mathlib.Tactic.Ring

/-!
# Exact Maxwell action on the actual product of Coulomb slices

Only the transverse spatial curvature within a slice, the
difference of consecutive transverse slice fields, and the
transverse gradient of the mean-zero axial field occur. The common
cut scalar does not enter the Maxwell action. In particular,
crossing axial fields can be integrated independently.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def transverseGradient (α : Fin 4) (a : TransverseSite L α → ℝ) (p : TransverseLink L α) : ℝ :=
  a (transverseShift α p.1 p.2) - a p.1

def transverseCurvature (α : Fin 4) (B : SpatialSliceField L α)
    (μ ν : TransverseDirection α) (u : TransverseSite L α) : ℝ :=
  B (transverseShift α u μ,ν) - B (u,ν) -
    (B (transverseShift α u ν,μ) - B (u,μ))

def transverseMagneticEnergy (α : Fin 4) (B : SpatialSliceField L α) : ℝ :=
  (1/4 : ℝ) * ∑ u, ∑ μ : TransverseDirection α, ∑ ν : TransverseDirection α,
    transverseCurvature α B μ ν u ^ 2

def transverseDifferenceEnergy (α : Fin 4) (B C : SpatialSliceField L α) : ℝ :=
  (1/2 : ℝ) * ∑ u, ∑ μ : TransverseDirection α, (C (u,μ) - B (u,μ))^2

def axialGradientEnergy (α : Fin 4) (a : TransverseSite L α → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ u, ∑ μ : TransverseDirection α, transverseGradient α a (u,μ)^2

theorem sliceLinkField_transverse (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α)
    (t : ZMod (L α)) (u : TransverseSite L α) (μ : TransverseDirection α) :
    sliceLinkField α M d ((axisSliceEquiv α).symm (t,u),μ.val) = (d.1 t).val (u,μ) :=
  congrFun (spatialSlice_sliceLinkField α M d t) (u,μ)

theorem fieldStrength_sliceLinkField_transverse (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α)
    (t : ZMod (L α)) (u : TransverseSite L α) (μ ν : TransverseDirection α) :
    fieldStrength (sliceLinkField α M d) μ.val ν.val ((axisSliceEquiv α).symm (t,u)) =
      transverseCurvature α (d.1 t).val μ ν u := by
  unfold fieldStrength fwdDiff
  rw [sliceSite_shift_transverse, sliceSite_shift_transverse]
  simp only [sliceLinkField_transverse, transverseCurvature]

theorem axisDifference_sliceLinkField (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α)
    (t : ZMod (L α)) (u : TransverseSite L α) (μ : TransverseDirection α) :
    axisDifferenceLinks α (sliceLinkField α M d) ((axisSliceEquiv α).symm (t,u),μ.val) =
      (d.1 (t+1)).val (u,μ) - (d.1 t).val (u,μ) := by
  unfold axisDifferenceLinks fwdDiff
  rw [sliceSite_shift_axis]
  simp only [sliceLinkField_transverse]

theorem axialGradient_sliceLinkField (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α)
    (t : ZMod (L α)) (u : TransverseSite L α) (μ : TransverseDirection α) :
    gaugeGradient (directionComponent α (sliceLinkField α M d)) ((axisSliceEquiv α).symm (t,u),μ.val) =
      transverseGradient α (d.2.1 t).val (u,μ) := by
  change sliceLinkField α M d (shiftSite ((axisSliceEquiv α).symm (t,u)) μ.val,α) -
    sliceLinkField α M d ((axisSliceEquiv α).symm (t,u),α) = _
  rw [sliceSite_shift_transverse, sliceLinkField_axial, sliceLinkField_axial]
  have h : twoCutPulse α M ((axisSliceEquiv α).symm (t,transverseShift α u μ)) =
      twoCutPulse α M ((axisSliceEquiv α).symm (t,u)) := by simp [twoCutPulse,axisSliceEquiv_axis]
  rw [h]
  unfold transverseGradient
  ring

/-- Exact single-slice counting restriction. -/
theorem sum_axialSliceWeight (α : Fin 4) (t : ZMod (L α)) (g : Site4D L → ℝ) :
    (∑ x : Site4D L, axialSliceWeight α t x * g x) =
      ∑ u : TransverseSite L α, g ((axisSliceEquiv α).symm (t,u)) := by
  rw [sum_axis_slice α]
  simp only [axialSliceWeight, axisSliceEquiv_axis]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hs; simp [hs]
  · simp

/-- The original one-slice axial curvature energy equals the
squared temporal difference plus the independent axial gradient
energy with no mixed term. -/
theorem sliceLinkField_axialEnergy (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α)
    (t : ZMod (L α)) :
    (1/2 : ℝ) * ∑ u : TransverseSite L α, ∑ μ : TransverseDirection α,
        fieldStrength (sliceLinkField α M d) α μ.val ((axisSliceEquiv α).symm (t,u))^2 =
      transverseDifferenceEnergy α (d.1 t).val (d.1 (t+1)).val +
        axialGradientEnergy α (d.2.1 t).val := by
  have h := axialCurvature_slice_square_split α t (sliceLinkField α M d)
    (sliceLinkField_spatialDivergence α M d)
  simp_rw [sum_axialSliceWeight α t] at h
  simp_rw [Finset.sum_subtype (Finset.univ.erase α) (p := fun μ ↦ μ ≠ α) (by simp)] at h
  simp_rw [axisDifference_sliceLinkField, axialGradient_sliceLinkField] at h
  rw [h]
  unfold transverseDifferenceEnergy axialGradientEnergy
  ring

/-- Split the ordered index sum defining the frozen Maxwell action
at one chosen direction, using the exact antisymmetry. -/
theorem maxwellAction_split_axis (α : Fin 4) (A : NoncompactGaugeConfig L) :
    maxwellAction A =
      (1/4 : ℝ) * ∑ x : Site4D L, ∑ μ ∈ Finset.univ.erase α, ∑ ν ∈ Finset.univ.erase α,
        fieldStrength A μ ν x ^ 2 +
      (1/2 : ℝ) * ∑ x : Site4D L, ∑ ν ∈ Finset.univ.erase α, fieldStrength A α ν x ^ 2 := by
  have hrow (x : Site4D L) (μ : Fin 4) :
      (∑ ν : Fin 4, fieldStrength A μ ν x ^ 2) =
      (∑ ν ∈ Finset.univ.erase α, fieldStrength A μ ν x ^ 2) + fieldStrength A μ α x ^ 2 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ α)).symm
  have htotal (x : Site4D L) : (∑ μ : Fin 4, ∑ ν : Fin 4, fieldStrength A μ ν x ^ 2) =
      (∑ μ ∈ Finset.univ.erase α, ∑ ν ∈ Finset.univ.erase α, fieldStrength A μ ν x ^ 2) +
        2 * ∑ ν ∈ Finset.univ.erase α, fieldStrength A α ν x ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ α)]
    simp_rw [hrow, Finset.sum_add_distrib]
    have hdiag : fieldStrength A α α x ^ 2 = 0 := by simp [fieldStrength]
    have hsym : (∑ μ ∈ Finset.univ.erase α, fieldStrength A μ α x ^ 2) =
      ∑ μ ∈ Finset.univ.erase α, fieldStrength A α μ x ^ 2 := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [fieldStrength_antisymm A μ α x]
      ring
    rw [hdiag, hsym]
    ring
  simp_rw [maxwellAction, htotal, Finset.sum_add_distrib, ←Finset.mul_sum]
  ring

/-- Full exact Maxwell action in independent native Coulomb slices. -/
theorem sliceLinkField_maxwellAction (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α) :
    maxwellAction (sliceLinkField α M d) =
      ∑ t : ZMod (L α), (transverseMagneticEnergy α (d.1 t).val +
        transverseDifferenceEnergy α (d.1 t).val (d.1 (t+1)).val +
        axialGradientEnergy α (d.2.1 t).val) := by
  rw [maxwellAction_split_axis α]
  simp_rw [sum_axis_slice α, Finset.sum_subtype (Finset.univ.erase α)
    (p := fun μ ↦ μ ≠ α) (by simp)]
  simp_rw [fieldStrength_sliceLinkField_transverse, Finset.mul_sum]
  -- Group the normalized axial energy at one time before applying
  -- the orthogonal splitting on that slice.
  unfold transverseMagneticEnergy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hAx (t : ZMod (L α)) := sliceLinkField_axialEnergy α M d t
  simp_rw [Finset.mul_sum] at hAx
  simp_rw [hAx]
  rw [Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening

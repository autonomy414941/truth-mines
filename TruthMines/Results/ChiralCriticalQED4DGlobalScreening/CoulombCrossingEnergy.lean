/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombGaugeEquivalence
import Mathlib.Tactic.Ring

/-!
# Exact diagonalization of the axial curvature on each cut

In the actual spatial Coulomb subspace the temporal difference of
the transverse links is orthogonal to a transverse gradient on
each individual slice. The cross-curvature square therefore splits
without any distributional integration or inter-slice cancellation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The counting-measure indicator of one axial slice. -/
def axialSliceWeight (α : Fin 4) (t : ZMod (L α)) (x : Site4D L) : ℝ :=
  if x α = t then 1 else 0

omit [∀ μ, NeZero (L μ)] in
theorem axialSliceWeight_unshift (α μ : Fin 4) (hμ : μ ≠ α)
    (t : ZMod (L α)) (x : Site4D L) :
    axialSliceWeight α t (unshiftSite x μ) = axialSliceWeight α t x := by
  simp [axialSliceWeight, unshiftSite, Ne.symm hμ]

/-- A link field localized to a whole transverse slice. -/
def axialSliceMask (α : Fin 4) (t : ZMod (L α)) (A : NoncompactGaugeConfig L) :
    NoncompactGaugeConfig L := fun p ↦ axialSliceWeight α t p.1 * A p

omit [∀ μ, NeZero (L μ)] in
theorem spatialDivergence_axialSliceMask (α : Fin 4) (t : ZMod (L α))
    (A : NoncompactGaugeConfig L) (x : Site4D L) :
    spatialDivergence α (axialSliceMask α t A) x =
      axialSliceWeight α t x * spatialDivergence α A x := by
  change (∑ μ ∈ Finset.univ.erase α,
      (axialSliceWeight α t x * A (x,μ) -
       axialSliceWeight α t (unshiftSite x μ) * A (unshiftSite x μ,μ))) =
    axialSliceWeight α t x * ∑ μ ∈ Finset.univ.erase α, (A (x,μ) - A (unshiftSite x μ,μ))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [axialSliceWeight_unshift α μ (Finset.mem_erase.mp hμ).1]
  ring

theorem sum_slice_spatial_gradient_mul (α : Fin 4) (t : ZMod (L α))
    (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ) :
    (∑ x : Site4D L, axialSliceWeight α t x *
      ∑ μ ∈ Finset.univ.erase α, A (x,μ) * gaugeGradient χ (x,μ)) =
      -(∑ x : Site4D L, axialSliceWeight α t x * spatialDivergence α A x * χ x) := by
  have h := sum_spatial_gradient_mul α (axialSliceMask α t A) χ
  simp only [spatialDivergence_axialSliceMask, axialSliceMask, mul_assoc] at h
  simpa only [Finset.mul_sum, mul_assoc] using h

/-- Actual axial forward difference of a link field. -/
def axisDifferenceLinks (α : Fin 4) (A : NoncompactGaugeConfig L) :
    NoncompactGaugeConfig L :=
  fun p ↦ fwdDiff α (fun y ↦ A (y,p.2)) p.1

omit [∀ μ, NeZero (L μ)] in
theorem spatialDivergence_axisDifference (α : Fin 4) (A : NoncompactGaugeConfig L) (x : Site4D L) :
    spatialDivergence α (axisDifferenceLinks α A) x =
      fwdDiff α (spatialDivergence α A) x := by
  change (∑ μ ∈ Finset.univ.erase α,
      bwdDiff μ (fwdDiff α (fun y ↦ A (y,μ))) x) =
    fwdDiff α (fun z ↦ ∑ μ ∈ Finset.univ.erase α, bwdDiff μ (fun y ↦ A (y,μ)) z) x
  simp_rw [bwdDiff_fwdDiff_comm]
  simp only [fwdDiff, Finset.sum_sub_distrib]

/-- The two curvature summands, temporal difference and spatial
gradient of the axial component, are orthogonal on every individual
slice of a spatially divergence-free configuration. -/
theorem axialCurvature_crossTerm_zero (α : Fin 4) (t : ZMod (L α))
    (A : NoncompactGaugeConfig L) (hA : spatialDivergence α A = 0) :
    (∑ x : Site4D L, axialSliceWeight α t x *
      ∑ μ ∈ Finset.univ.erase α, axisDifferenceLinks α A (x,μ) *
        gaugeGradient (directionComponent α A) (x,μ)) = 0 := by
  rw [sum_slice_spatial_gradient_mul]
  simp [spatialDivergence_axisDifference, hA, fwdDiff]

/-- Exact square split on every axial slice, in particular either
crossing cut of the specified two-cut Coulomb representative. -/
theorem axialCurvature_slice_square_split (α : Fin 4) (t : ZMod (L α))
    (A : NoncompactGaugeConfig L) (hA : spatialDivergence α A = 0) :
    (∑ x : Site4D L, axialSliceWeight α t x *
      ∑ μ ∈ Finset.univ.erase α, fieldStrength A α μ x ^ 2) =
      (∑ x : Site4D L, axialSliceWeight α t x *
        ∑ μ ∈ Finset.univ.erase α, axisDifferenceLinks α A (x,μ) ^ 2) +
      (∑ x : Site4D L, axialSliceWeight α t x *
        ∑ μ ∈ Finset.univ.erase α, gaugeGradient (directionComponent α A) (x,μ) ^ 2) := by
  have hh (x : Site4D L) (μ : Fin 4) :
      fieldStrength A α μ x ^ 2 =
        axisDifferenceLinks α A (x,μ) ^ 2 + gaugeGradient (directionComponent α A) (x,μ) ^ 2 -
          2 * (axisDifferenceLinks α A (x,μ) * gaugeGradient (directionComponent α A) (x,μ)) := by
    unfold fieldStrength axisDifferenceLinks gaugeGradient
    rw [show directionComponent α A = (fun y ↦ A (y,α)) from rfl]
    ring
  simp_rw [hh, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hc := axialCurvature_crossTerm_zero α t A hA
  have hzero : (∑ x : Site4D L, axialSliceWeight α t x *
      (2 * ∑ μ ∈ Finset.univ.erase α, axisDifferenceLinks α A (x,μ) *
        gaugeGradient (directionComponent α A) (x,μ))) = 0 := by
    calc
      _ = 2 * (∑ x : Site4D L, axialSliceWeight α t x *
        ∑ μ ∈ Finset.univ.erase α, axisDifferenceLinks α A (x,μ) *
          gaugeGradient (directionComponent α A) (x,μ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = _ := by rw [hc, mul_zero]
  rw [hzero, sub_zero]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening

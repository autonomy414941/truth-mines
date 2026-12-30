/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.AxisSliceCoordinates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Actual transverse slice variables

The three-dimensional slice operators are the restrictions of the
four-dimensional lattice operators to the actual site-product
coordinates. Their mean-zero and spatially divergence-free spaces
are intrinsic finite-dimensional real submodules.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev TransverseDirection (α : Fin 4) := {μ : Fin 4 // μ ≠ α}
abbrev TransverseLink (L : Fin 4 → ℕ) (α : Fin 4) :=
  TransverseSite L α × TransverseDirection α

abbrev SpatialSliceField (L : Fin 4 → ℕ) (α : Fin 4) := TransverseLink L α → ℝ

def transverseShift (α : Fin 4) (z : TransverseSite L α) (μ : TransverseDirection α) :
    TransverseSite L α := Function.update z μ (z μ + 1)

def transverseUnshift (α : Fin 4) (z : TransverseSite L α) (μ : TransverseDirection α) :
    TransverseSite L α := Function.update z μ (z μ - 1)

omit [∀ μ, NeZero (L μ)] in
theorem sliceSite_shift_transverse (α : Fin 4) (t : ZMod (L α))
    (z : TransverseSite L α) (μ : TransverseDirection α) :
    shiftSite ((axisSliceEquiv α).symm (t,z)) μ.val =
      (axisSliceEquiv α).symm (t,transverseShift α z μ) := by
  ext ν
  by_cases hv : ν = α
  · subst ν
    simp [shiftSite, Ne.symm μ.property, axisSliceEquiv_axis]
  · let j : TransverseDirection α := ⟨ν,hv⟩
    change shiftSite ((axisSliceEquiv α).symm (t,z)) μ.val j.val =
      (axisSliceEquiv α).symm (t,transverseShift α z μ) j.val
    rw [axisSliceEquiv_transverse]
    by_cases h : j = μ
    · have h' : ν = μ.val := congrArg Subtype.val h
      subst ν
      change Function.update ((axisSliceEquiv α).symm (t,z)) μ.val
          (((axisSliceEquiv α).symm (t,z)) μ.val+1) μ.val =
        Function.update z μ (z μ+1) μ
      rw [Function.update_self,Function.update_self,axisSliceEquiv_transverse]
    · have h' : j.val ≠ μ.val := fun he ↦ h (Subtype.ext he)
      simp [shiftSite, h', transverseShift, h, axisSliceEquiv_transverse]

omit [∀ μ, NeZero (L μ)] in
theorem sliceSite_unshift_transverse (α : Fin 4) (t : ZMod (L α))
    (z : TransverseSite L α) (μ : TransverseDirection α) :
    unshiftSite ((axisSliceEquiv α).symm (t,z)) μ.val =
      (axisSliceEquiv α).symm (t,transverseUnshift α z μ) := by
  ext ν
  by_cases hv : ν = α
  · subst ν
    simp [unshiftSite, Ne.symm μ.property, axisSliceEquiv_axis]
  · let j : TransverseDirection α := ⟨ν,hv⟩
    change unshiftSite ((axisSliceEquiv α).symm (t,z)) μ.val j.val =
      (axisSliceEquiv α).symm (t,transverseUnshift α z μ) j.val
    rw [axisSliceEquiv_transverse]
    by_cases h : j = μ
    · have h' : ν = μ.val := congrArg Subtype.val h
      subst ν
      change Function.update ((axisSliceEquiv α).symm (t,z)) μ.val
          (((axisSliceEquiv α).symm (t,z)) μ.val-1) μ.val =
        Function.update z μ (z μ-1) μ
      rw [Function.update_self,Function.update_self,axisSliceEquiv_transverse]
    · have h' : j.val ≠ μ.val := fun he ↦ h (Subtype.ext he)
      simp [unshiftSite, h', transverseUnshift, h, axisSliceEquiv_transverse]

omit [∀ μ, NeZero (L μ)] in
theorem sliceSite_shift_axis (α : Fin 4) (t : ZMod (L α)) (z : TransverseSite L α) :
    shiftSite ((axisSliceEquiv α).symm (t,z)) α = (axisSliceEquiv α).symm (t+1,z) := by
  ext ν
  by_cases hv : ν = α
  · subst ν; simp [shiftSite, axisSliceEquiv_axis]
  · let j : TransverseDirection α := ⟨ν,hv⟩
    change shiftSite ((axisSliceEquiv α).symm (t,z)) α j.val =
      (axisSliceEquiv α).symm (t+1,z) j.val
    simp [shiftSite, j.property, axisSliceEquiv_transverse]

omit [∀ μ, NeZero (L μ)] in
private theorem sliceSite_update_axis (α : Fin 4) (s t : ZMod (L α)) (z : TransverseSite L α) :
    Function.update ((axisSliceEquiv α).symm (s,z)) α t = (axisSliceEquiv α).symm (t,z) := by
  ext ν
  by_cases hv : ν = α
  · subst ν; simp [axisSliceEquiv_axis]
  · let j : TransverseDirection α := ⟨ν,hv⟩
    change Function.update ((axisSliceEquiv α).symm (s,z)) α t j.val =
      (axisSliceEquiv α).symm (t,z) j.val
    simp [j.property, axisSliceEquiv_transverse]

/-- Exact finite spatial averaging formula, including its actual
counting normalization. -/
theorem sliceAverage_transverseMean (α : Fin 4) (χ : Site4D L → ℝ)
    (t : ZMod (L α)) (z : TransverseSite L α) :
    sliceAverage α χ ((axisSliceEquiv α).symm (t,z)) =
      (∑ u : TransverseSite L α, χ ((axisSliceEquiv α).symm (t,u))) /
        (Fintype.card (TransverseSite L α) : ℝ) := by
  change (∑ y : Site4D L, χ (Function.update y α (((axisSliceEquiv α).symm (t,z)) α))) /
    (Fintype.card (Site4D L) : ℝ) = _
  rw [axisSliceEquiv_axis, sum_axis_slice α]
  simp_rw [sliceSite_update_axis]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card, siteCard_axis, Nat.cast_mul]
  have hL : (L α : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (L α)
  have hS : (Fintype.card (TransverseSite L α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Sum of all actual transverse sites. -/
def transverseSiteSum (α : Fin 4) : (TransverseSite L α → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ z, f z
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.mul_sum]

abbrev TransverseZeroMean (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α : Fin 4) :=
  (transverseSiteSum (L := L) α).ker

/-- Spatial divergence on a single actual three-dimensional torus. -/
def transverseDivergence (α : Fin 4) : SpatialSliceField L α →ₗ[ℝ] (TransverseSite L α → ℝ) where
  toFun A z := ∑ μ : TransverseDirection α, (A (z,μ) - A (transverseUnshift α z μ,μ))
  map_add' A B := by
    funext z
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' r A := by
    funext z
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

abbrev TransverseCoulomb (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α : Fin 4) :=
  (transverseDivergence (L := L) α).ker

/-- Restriction of an actual four-dimensional link field to the
transverse links of a given time slice. -/
def spatialSlice (α : Fin 4) (t : ZMod (L α)) (A : NoncompactGaugeConfig L) :
    SpatialSliceField L α := fun p ↦ A ((axisSliceEquiv α).symm (t,p.1),p.2.val)

omit [∀ μ, NeZero (L μ)] in
theorem transverseDivergence_spatialSlice (α : Fin 4) (t : ZMod (L α))
    (A : NoncompactGaugeConfig L) (z : TransverseSite L α) :
    transverseDivergence α (spatialSlice α t A) z =
      spatialDivergence α A ((axisSliceEquiv α).symm (t,z)) := by
  change (∑ μ : TransverseDirection α, (A ((axisSliceEquiv α).symm (t,z),μ.val) -
    A ((axisSliceEquiv α).symm (t,transverseUnshift α z μ), μ.val))) =
    ∑ μ ∈ Finset.univ.erase α, bwdDiff μ (fun x ↦ A (x,μ)) ((axisSliceEquiv α).symm (t,z))
  rw [Finset.sum_subtype (Finset.univ.erase α) (p := fun μ ↦ μ ≠ α) (by simp)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← sliceSite_unshift_transverse]
  rfl

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening

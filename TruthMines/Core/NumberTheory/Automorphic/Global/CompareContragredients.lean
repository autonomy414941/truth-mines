/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.HilbertContragredient
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The two natural duals agree on the continuous fixed functionals, but the
algebraic smooth fixed dual also contains unbounded functionals when present. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open Representation
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Invariant bounded functionals correspond to the **continuous** dual
of the Hilbert fixed subspace; restriction defines the map. -/
def hilbertContragredientFixedEquiv (τ : G →* (E →L[ℂ] E))
    (hu : ∀ g, (τ g).adjoint = τ g⁻¹) (H : Subgroup G) :
    hilbertFixed (hilbertContragredient τ) H ≃ₗ[ℂ] StrongDual ℂ (hilbertFixed τ H) :=
  (hilbertFixedRiesz τ hu H).symm.trans (InnerProductSpace.toDual ℂ (hilbertFixed τ H)).toLinearEquiv

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem hilbertContragredientFixedEquiv_apply (τ : G →* (E →L[ℂ] E))
    (hu : ∀ g, (τ g).adjoint = τ g⁻¹) (H : Subgroup G)
    (f : hilbertFixed (hilbertContragredient τ) H) (w : hilbertFixed τ H) :
    hilbertContragredientFixedEquiv τ hu H f w = f.val w.val := by
  obtain ⟨y,rfl⟩ := (hilbertFixedRiesz τ hu H).surjective f
  change InnerProductSpace.toDual ℂ (hilbertFixed τ H) ((hilbertFixedRiesz τ hu H).symm
    (hilbertFixedRiesz τ hu H y)) w = InnerProductSpace.toDual ℂ E y.val w.val
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- Express the full compact-open smooth-dual fixed space on the original
Hilbert fixed subspace, via its genuine smooth module. -/
def smoothFixedOnHilbert (τ : G →* (E →L[ℂ] E)) (H : Subgroup G)
    (ho : IsOpen (H:Set G)) (hc : IsCompact (H:Set G)) :
    invariants ((smoothContragredient (smoothVectorAction (underlyingRepresentation τ))).comp H.subtype)
      ≃ₗ[ℂ] Module.Dual ℂ (hilbertFixed τ H) :=
  (smoothContragredientFixedEquiv _ (isSmooth_smoothVectorAction (underlyingRepresentation τ)) H ho hc).trans
    (smoothVectorFixedEquiv (underlyingRepresentation τ) H ho).dualMap.symm

/-- In the common coordinates furnished by the two fixed-space duality
isomorphisms, the comparison is exactly the forgetful map (forget
continuity). Thus no algebraic functional has silently been assumed bounded. -/
def continuousFixedToAlgebraic (τ : G →* (E →L[ℂ] E))
    (hu : ∀ g, (τ g).adjoint = τ g⁻¹) (H : Subgroup G)
    (ho : IsOpen (H:Set G)) (hc : IsCompact (H:Set G)) :
    hilbertFixed (hilbertContragredient τ) H →ₗ[ℂ]
      invariants ((smoothContragredient (smoothVectorAction (underlyingRepresentation τ))).comp H.subtype) :=
  (smoothFixedOnHilbert τ H ho hc).symm.toLinearMap.comp
    ((ContinuousLinearMap.coeLM ℂ).comp (hilbertContragredientFixedEquiv τ hu H).toLinearMap)

theorem continuousFixedToAlgebraic_injective (τ : G →* (E →L[ℂ] E))
    (hu : ∀ g, (τ g).adjoint = τ g⁻¹) (H : Subgroup G)
    (ho : IsOpen (H:Set G)) (hc : IsCompact (H:Set G)) :
    Function.Injective (continuousFixedToAlgebraic τ hu H ho hc) := by
  intro f g h
  apply (hilbertContragredientFixedEquiv τ hu H).injective
  apply ContinuousLinearMap.ext
  intro w
  have he : (hilbertContragredientFixedEquiv τ hu H f).toLinearMap =
      (hilbertContragredientFixedEquiv τ hu H g).toLinearMap := (smoothFixedOnHilbert τ H ho hc).symm.injective h
  exact LinearMap.congr_fun he w

/-- Exactly the bounded algebraic functionals occur; when the original
fixed space is finite-dimensional, both duals coincide. -/
theorem continuousFixedToAlgebraic_surjective_of_finite (τ : G →* (E →L[ℂ] E))
    (hu : ∀ g, (τ g).adjoint = τ g⁻¹) (H : Subgroup G)
    (ho : IsOpen (H:Set G)) (hc : IsCompact (H:Set G)) [FiniteDimensional ℂ (hilbertFixed τ H)] :
    Function.Surjective (continuousFixedToAlgebraic τ hu H ho hc) := by
  intro y
  let F := smoothFixedOnHilbert τ H ho hc
  let R := hilbertContragredientFixedEquiv τ hu H
  let f : StrongDual ℂ (hilbertFixed τ H) := (F y).toContinuousLinearMap
  refine ⟨R.symm f,?_⟩
  change F.symm ((R (R.symm f)).toLinearMap) = y
  rw [LinearEquiv.apply_symm_apply]
  exact F.symm_apply_apply y

end TruthMines.Core.NumberTheory.Automorphic.Spherical

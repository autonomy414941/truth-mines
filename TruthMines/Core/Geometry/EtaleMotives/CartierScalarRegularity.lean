/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.PointCycleExpansion
public import Mathlib.RingTheory.Flat.Localization

/-! # Regular scalar equations and generic components
A local equation remains regular in the affine localization, and on every
component's Artinian generic stalk it is a unit. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.Geometry.EtaleMotives.SingularTame
universe u
theorem regular_of_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (x : R) (hr : f x ∈ nonZeroDivisors S) : x ∈ nonZeroDivisors R := by
  constructor
  · intro y hy
    apply hf
    rw [map_zero]
    apply hr.1
    rw [←map_mul,hy,map_zero]
  · intro y hy
    apply hf
    rw [map_zero]
    apply hr.2
    rw [←map_mul,hy,map_zero]

theorem affine_germ_regular {Y : Scheme.{u}} [IsAffine Y] (a : Γ(Y,⊤))
    (ha : a ∈ nonZeroDivisors Γ(Y,⊤)) (x : Y) :
    Y.presheaf.germ ⊤ x trivial a ∈ nonZeroDivisors (Y.presheaf.stalk x) := by
  let y : (⊤ : Y.Opens) := ⟨x,trivial⟩
  let U := isAffineOpen_top Y
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf y
  let p := (U.primeIdealOf y).asIdeal.primeCompl
  letI : IsLocalization p (Y.presheaf.stalk x) := U.isLocalization_stalk y
  have h : IsSMulRegular Γ(Y,⊤) a := (isRegular_iff_mem_nonZeroDivisors.mpr ha).left
  have hh := h.of_isLocalization (Y.presheaf.stalk x) p
  apply isRegular_iff_mem_nonZeroDivisors.mp
  exact (Commute.isRegular_iff (Commute.all _)).mpr hh

variable {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
/-- A regular function is invertible at each component-generic point,
including components whose generic local ring is nonreduced. -/
theorem regular_mem_basicOpen_generic (t : Γ(X,⊤)) (η : genericPoints X)
    (hr : X.presheaf.germ ⊤ η.val trivial t ∈ nonZeroDivisors (X.presheaf.stalk η.val)) :
    η.val ∈ X.basicOpen t := by
  have hz := coheight_eq_zero_of_component_generic η.prop
  let : Ring.KrullDimLE 0 (X.presheaf.stalk η.val) :=
    krullDimLE_of_coheight_le (by simpa using hz.le)
  let : IsArtinianRing (X.presheaf.stalk η.val) := isArtinianRing_iff_krullDimLE_zero.mpr ‹_›
  exact (X.mem_basicOpen t η.val trivial).mpr (IsArtinianRing.isUnit_of_mem_nonZeroDivisors hr)

/-- A regular scalar does not vanish identically on any reduced irreducible
component. Only regularity at the generic point in question is used. -/
theorem regular_component_ne (t : Γ(X,⊤)) (η : genericPoints X)
    (hr : X.presheaf.germ ⊤ η.val trivial t ∈ nonZeroDivisors (X.presheaf.stalk η.val)) :
    (pointClosure X η.val).inclusion.appTop t ≠ 0 := by
  let W := pointClosure X η.val
  have h : W.inclusion (genericPoint W.carrier) ∈ X.basicOpen t := by
    rw [pointClosure_generic]; exact regular_mem_basicOpen_generic t η hr
  have hy : genericPoint W.carrier ∈ W.carrier.basicOpen (W.inclusion.appTop t) := by
    rw [←Scheme.preimage_basicOpen_top]; exact h
  intro hz
  rw [hz,Scheme.basicOpen_zero] at hy
  exact hy

end TruthMines.Core.Geometry.EtaleMotives.SingularTame
end

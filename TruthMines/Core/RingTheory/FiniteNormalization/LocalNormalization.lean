/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RingTheory.FiniteNormalization.AffineNormalization
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.EssentialFiniteness

/-! # Finite normalization of local rings essentially of finite type over a field
This includes the nonnormal one- and two-dimensional stalks needed for
length-valued divisor and tame-symbol boundary comparisons. -/
@[expose] public noncomputable section
open Algebra Function Module Submodule
namespace TruthMines.Core.RingTheory.FiniteNormalization

/-- A finite set spanning the integral closure still spans after localization:
a single allowed denominator makes each integral element integral downstairs. -/
theorem finite_integralClosure_localization {R A L : Type*} [CommRing R] [CommRing A] [CommRing L]
    [Algebra R A] [Algebra A L] [Algebra R L] [IsScalarTower R A L]
    (M : Submonoid R) [IsLocalization M A] [Module.Finite R (integralClosure R L)] :
    Module.Finite A (integralClosure A L) := by
  classical
  obtain ⟨T,hT⟩ := (Module.Finite.iff_fg (N := (integralClosure R L).toSubmodule)).mp (inferInstance : Module.Finite R (integralClosure R L))
  apply (Module.Finite.iff_fg (N := (integralClosure A L).toSubmodule)).mpr
  refine ⟨T, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · intro x hx
    apply IsIntegral.tower_top (R := R)
    change x ∈ (integralClosure R L).toSubmodule
    rw [← hT]
    exact Submodule.subset_span hx
  · have hs : (integralClosure R L).toSubmodule ≤ (Submodule.span A (T : Set L)).restrictScalars R := by
      rw [← hT]
      exact Submodule.span_le.mpr (fun _ hx ↦ Submodule.subset_span (R := A) hx)
    intro x hx
    obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hx
    apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units A m)).mp
    have hi := hs hm
    change m • x ∈ Submodule.span A (T : Set L) at hi
    simpa only [Submonoid.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using hi

/-- Localizing a subdomain does not change its fraction field, in the direction
that starts from the fraction field of the localized ring. -/
private theorem fractionRing_before_localizing {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Field K] [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K]
    [FaithfulSMul R K] [IsFractionRing A K] (M : Submonoid R) [IsLocalization M A] :
    IsFractionRing R K := by
  have ha (a : A) : ∃ n d : R, algebraMap A K a = algebraMap R K n / algebraMap R K d := by
    obtain ⟨⟨n,d⟩,h⟩ := IsLocalization.surj M a
    refine ⟨n,d,(eq_div_iff ?_).mpr ?_⟩
    · rw [IsScalarTower.algebraMap_apply R A K]
      exact ((IsLocalization.map_units A d).map (algebraMap A K)).ne_zero
    · simpa [IsScalarTower.algebraMap_apply R A K,← map_mul] using congrArg (algebraMap A K) h
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,_,hx⟩ := IsFractionRing.div_surjective (A := A) x
  obtain ⟨r,s,hr⟩ := ha a
  obtain ⟨t,u,ht⟩ := ha b
  refine ⟨r*u,s*t,?_⟩
  rw [← hx,hr,ht,map_mul,map_mul]
  group

private theorem finite_at_model (k R A K L : Type*) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] [CommRing A] [IsDomain A] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A] (hinj : Injective (algebraMap R A))
    [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] : Module.Finite A (integralClosure A L) := by
  let : Algebra R K := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  let : Algebra R L := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := K) (fun _ ↦ rfl)
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := L) (fun _ ↦ rfl)
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := L) (fun r ↦ by
    change algebraMap A L (algebraMap R A r) = algebraMap K L (algebraMap A K (algebraMap R A r))
    rw [IsScalarTower.algebraMap_apply A K L])
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
    ((IsFractionRing.injective A K).comp hinj)
  have := fractionRing_before_localizing (R := R) (A := A) (K := K) M
  have := finite_normalization_fraction_field k R K L
  exact finite_integralClosure_localization (A := A) M

/-- Any domain essentially of finite type over a field is Japanese, including
the actual local rings at the points of a variety. -/
theorem finite_normalization_essentiallyFiniteType (k A K L : Type*) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.EssFiniteType k A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] : Module.Finite A (integralClosure A L) :=
  finite_at_model k (Algebra.EssFiniteType.subalgebra k A) A K L
    (Algebra.EssFiniteType.submonoid k A) Subtype.val_injective

end TruthMines.Core.RingTheory.FiniteNormalization

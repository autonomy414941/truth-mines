/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NormalInitialNaturality

/-! # The intrinsic normal cone and normal bundle of a regular principal immersion -/

open Polynomial
open scoped Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R : Type u} [CommRing R] (a : R)
local notation "I" => (Ideal.span (singleton a : Set R))
local notation "B" => R ⧸ I
local notation "V" => Ideal.Cotangent I
local notation "A" => SymmetricAlgebra B V

def principalCotangentGenerator : V := (I).toCotangent ⟨a,Ideal.subset_span (Set.mem_singleton a)⟩

theorem principalCotangentGenerator_spans (x : V) :
    ∃ b : B, b • principalCotangentGenerator a = x := by
  obtain ⟨z,rfl⟩ := (I).toCotangent_surjective x
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp z.property
  refine ⟨algebraMap R B r,?_⟩
  rw [IsScalarTower.algebraMap_smul,principalCotangentGenerator,← map_smul]
  apply congrArg (I).toCotangent
  apply Subtype.ext
  exact (mul_comm r a).trans hr.symm

def principalSymmetricPolynomial : B[X] →ₐ[B] A :=
  Polynomial.aeval (SymmetricAlgebra.ι B V (principalCotangentGenerator a))

theorem principalSymmetricPolynomial_surjective : Function.Surjective (principalSymmetricPolynomial a) := by
  intro z
  induction z using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨Polynomial.C r, AlgHom.commutes (principalSymmetricPolynomial a) r⟩
  | ι x =>
    obtain ⟨r,hr⟩ := principalCotangentGenerator_spans a x
    refine ⟨Polynomial.C r * Polynomial.X,?_⟩
    rw [← hr,map_smul,principalSymmetricPolynomial,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,Algebra.smul_def]
  | mul _ _ ha hb => obtain ⟨p,rfl⟩ := ha; obtain ⟨q,rfl⟩ := hb; exact ⟨p*q,map_mul _ _ _⟩
  | add _ _ ha hb => obtain ⟨p,rfl⟩ := ha; obtain ⟨q,rfl⟩ := hb; exact ⟨p+q,map_add _ _ _⟩

theorem principalSymmetricPolynomial_normal (ha : IsRegular a) :
    (normalSymmetricPresentation I).toRingHom.comp (principalSymmetricPolynomial a).toRingHom =
      (regularPrincipalConeEquiv a ha).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro r
    change normalSymmetricPresentation I (principalSymmetricPolynomial a (Polynomial.C r)) =
      regularPrincipalConeEquiv a ha (Polynomial.C r)
    rw [regularPrincipalConeEquiv_C,principalSymmetricPolynomial,Polynomial.aeval_C,AlgHom.commutes]
    rfl
  · change normalSymmetricPresentation I (principalSymmetricPolynomial a Polynomial.X) =
      regularPrincipalConeEquiv a ha Polynomial.X
    rw [principalSymmetricPolynomial,Polynomial.aeval_X,regularPrincipalConeEquiv_X]
    exact normalSymmetricPresentation_generator I _

/-- For a Cartier equation the canonical map itself, not an arbitrary abstract comparison,
is an isomorphism between the full symmetric algebra and the actual normal-cone ring. -/
def regularPrincipalNormalBundleEquiv (ha : IsRegular a) :
    SymmetricAlgebra B V ≃ₐ[B] normalRing I :=
  AlgEquiv.ofBijective (normalSymmetricPresentation I) ⟨by
    intro x y h
    obtain ⟨p,rfl⟩ := principalSymmetricPolynomial_surjective a x
    obtain ⟨q,rfl⟩ := principalSymmetricPolynomial_surjective a y
    have h' : (regularPrincipalConeEquiv a ha).toRingHom p = (regularPrincipalConeEquiv a ha).toRingHom q := by
      rw [← principalSymmetricPolynomial_normal a ha]
      exact h
    exact congrArg (principalSymmetricPolynomial a) ((regularPrincipalConeEquiv a ha).injective h'),
    normalSymmetricPresentation_surjective I⟩

/-- After restricting a nonempty Cartier divisor to itself, its initial normal direction dies.
The resulting cone is not the old normal bundle pulled back along an identity of centres. -/
theorem selfRestriction_not_injective (ha : IsRegular a) [Nontrivial B] :
    ¬Function.Injective (normalMap (Ideal.Quotient.mk I) I ⊥ (Ideal.map_quotient_self I).le) := by
  intro hinj
  have z : normalMap (Ideal.Quotient.mk I) I ⊥ (Ideal.map_quotient_self I).le
      (regularPrincipalConeEquiv a ha Polynomial.X) = 0 := by
    rw [regularPrincipalConeEquiv_X,normalMap_monomial]
    rw [← (conormalGrading (⊥ : Ideal B)).map_eq_zero_iff,conormalGrading_monomial,DFinsupp.single_eq_zero,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change Ideal.Quotient.mk I a ∈ (⊥ : Ideal B)^2
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))]
    exact Ideal.zero_mem _
  exact Polynomial.X_ne_zero (R := B) ((regularPrincipalConeEquiv a ha).injective
    ((hinj (z.trans (map_zero _).symm)).trans (map_zero _).symm))

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

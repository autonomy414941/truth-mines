/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalInitialNaturality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularPrincipalNormal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ClosedConeBaseChange

/-! # The intrinsic normal cone and normal bundle of a regular principal immersion -/

open Polynomial _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R : Type u} [CommRing R] (a : R)
local notation "I" => (Ideal.span (singleton a : Set R))
local notation "B" => R ⧸ I

/-- For a nonempty Cartier divisor, restricting the ambient to the divisor kills the
actual normal coordinate. This statement concerns the functorial map, not an abstract isomorphism. -/
theorem selfRestriction_not_injective (ha : IsRegular a) [Nontrivial B] :
    ¬Function.Injective (normalMap (Ideal.Quotient.mk I) I ((I).map (Ideal.Quotient.mk I)) le_rfl) := by
  let J := (I).map (Ideal.Quotient.mk I)
  let f := normalMap (Ideal.Quotient.mk I) I J le_rfl
  intro hinj
  have z : f (regularPrincipalConeEquiv a ha Polynomial.X) = 0 := by
    dsimp only [f]
    rw [regularPrincipalConeEquiv_X,normalMap_monomial]
    rw [← (conormalGrading J).map_eq_zero_iff,conormalGrading_monomial,DFinsupp.single_eq_zero,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change Ideal.Quotient.mk I a ∈ J^2
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))]
    exact Ideal.zero_mem _
  exact Polynomial.X_ne_zero (R := B) ((regularPrincipalConeEquiv a ha).injective
    ((hinj (z.trans (map_zero f).symm)).trans (map_zero _).symm))

/-- The *canonical closed immersion into the categorical pullback* really can be strict:
take the inverse image of a nonempty Cartier divisor along its own inclusion. -/
theorem selfRestriction_coneComparison_not_isIso (ha : IsRegular a) [Nontrivial B] :
    ¬IsIso (affineConeComparison (S := B) I) := by
  intro hi
  let q : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let h : coneChart I ⟶ Spec (CommRingCat.of B) := Spec.map (CommRingCat.ofHom (normalOverCenter I))
  let g := coneInclusion I ≫ toOriginal I
  have fac : h ≫ q = g := by
    dsimp only [h,q,g,coneInclusion,toOriginal]
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦ (specialize_constant I r).symm)
  have hq : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ (fun z ↦ Ideal.Quotient.mk_surjective z)
  have : IsSplitEpi (pullback.snd q g) :=
    ⟨⟨⟨pullback.lift h (𝟙 _) (by simpa using fac),pullback.lift_snd _ _ _⟩⟩⟩
  have : IsIso (pullback.snd q g) := isIso_of_mono_of_isSplitEpi _
  let f : CommRingCat.of (normalRing I) ⟶ CommRingCat.of (normalRing ((I).map (Ideal.Quotient.mk I))) := CommRingCat.ofHom (normalMap (Ideal.Quotient.mk I) I ((I).map (Ideal.Quotient.mk I)) le_rfl)
  have hSpec : IsIso (Scheme.Spec.map f.op) := by
    change IsIso (coneTransition (algebraMap R B) I ((I).map (algebraMap R B)) le_rfl)
    rw [← affineConeComparison_right]
    change IsIso (affineConeComparison (S := B) I ≫ pullback.snd q g)
    infer_instance
  have : IsIso f.op := isIso_of_reflects_iso _ Scheme.Spec
  have : IsIso f := isIso_of_op f
  exact selfRestriction_not_injective a ha (ConcreteCategory.bijective_of_isIso f).injective

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

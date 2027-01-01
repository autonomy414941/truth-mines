/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionCoefficientMap
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.ProjectiveConeBoundary

/-! # The actual chart transition of the exceptional projective completion

Every affine inclusion acts by coefficient restriction on the graded
conormal algebra and leaves the compactifying variable fixed. -/
open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction specMap_affineRestriction)
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation ChowPush.ProjectiveLine
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
attribute [local instance] completionRing
universe u
variable {R A : Type u} [CommRing R] [CommRing A]
variable (f : R →+* A) (I : Ideal R) (K : Ideal A) (e : I.map f = K)

/-- Coefficientwise restriction on the actual polynomial algebra, with
the original grading and the new variable in degree one. -/
def completionCoeffGraded : completionComponent I →+*ᵍ completionComponent K where
  __ := mapRingHom (normalMap f I K e.le)
  map_mem := by
    intro n p hp
    apply (completionComponent_iff K n _).mpr
    change conormalCompletionEquiv K (p.map (normalMap f I K e.le)) ∈ _
    rw [←completion_coefficient_map f I K e]
    exact (mapNormalPieces (mapRingHom f) (center I) (center K) (polynomialCenter_map f I K e).le).map_mem
      ((completionComponent_iff I n p).mp hp)

private theorem graded_conjugacy :
    (completionToNormal K).comp (completionCoeffGraded f I K e) =
      (mapNormalPieces (mapRingHom f) (center I) (center K) (polynomialCenter_map f I K e).le).comp
        (completionToNormal I) := by
  apply DFunLike.ext
  intro p
  exact (completion_coefficient_map f I K e p).symm

private theorem coeff_conjugate :
    completionCoeffGraded f I K e =
      (normalToCompletion K).comp ((mapNormalPieces (mapRingHom f) (center I) (center K)
        (polynomialCenter_map f I K e).le).comp (completionToNormal I)) := by
  apply DFunLike.ext
  intro p
  exact ((conormalCompletionEquiv K).eq_symm_apply).mpr
    ((completion_coefficient_map f I K e p).symm)

open HomogeneousIdeal in
theorem completionCoeff_irrelevant :
    irrelevant (completionComponent K) ≤ (irrelevant (completionComponent I)).map
      (completionCoeffGraded f I K e) := by
  rw [coeff_conjugate]
  let m := mapNormalPieces (mapRingHom f) (center I) (center K) (polynomialCenter_map f I K e).le
  have h₁ : irrelevant (normalHomogeneous (center I)) ≤
      (irrelevant (completionComponent I)).map (completionToNormal I) :=
    @ProjectiveSpace.quotient_irrelevant (Polynomial (normalRing I)) (normalRing (center I)) _ _
      (completionRing I) (Ideal.Quotient.commRing _) _ _ _ _ (completionComponent I)
      (normalHomogeneous (center I)) _ _ (completionToNormal I) (conormalCompletionEquiv I).surjective
  have h₂ : irrelevant (normalHomogeneous (center K)) ≤
      (irrelevant (normalHomogeneous (center I))).map m :=
    mapNormalPieces_irrelevant (mapRingHom f) (center I) (center K) (polynomialCenter_map f I K e)
  have h₃ : irrelevant (completionComponent K) ≤
      (irrelevant (normalHomogeneous (center K))).map (normalToCompletion K) :=
    @ProjectiveSpace.quotient_irrelevant (normalRing (center K)) (Polynomial (normalRing K)) _ _
      (Ideal.Quotient.commRing _) (completionRing K) _ _ _ _ (normalHomogeneous (center K))
      (completionComponent K) _ _ (normalToCompletion K) (conormalCompletionEquiv K).symm.surjective
  exact irrelevant_le_map_comp (f := m.comp (completionToNormal I)) (g := normalToCompletion K)
    (irrelevant_le_map_comp (f := completionToNormal I) (g := m) h₁ h₂) h₃

def completedConeMap : completedConeProj K ⟶ completedConeProj I :=
  Proj.map (completionCoeffGraded f I K e) (completionCoeff_irrelevant f I K e)

private theorem completedConeMap_to_exceptional :
    completedConeMap f I K e ≫ (projectiveCompletionIso I).inv =
      (projectiveCompletionIso K).inv ≫ projectivizedNormalMap (mapRingHom f) (center I) (center K)
        (polynomialCenter_map f I K e) := by
  apply (cancel_epi (projectiveCompletionIso K).hom).mp
  apply (cancel_mono (projectiveCompletionIso I).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.hom_inv_id_assoc]
  change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _ ≫ Proj.map _ _
  simp only [←Proj.map_comp,graded_conjugacy]

variable {X : Scheme.{u}} (𝓘 : X.IdealSheafData)

private theorem nativeAffineIso_natural (f : R →+* A) :
    Spec.map (CommRingCat.ofHom (mapRingHom f)) ≫ (nativeAffineIso R PUnit.{u+1}).inv =
      (nativeAffineIso A PUnit.{u+1}).inv ≫ AffineSpace.map _ (Spec.map (CommRingCat.ofHom f)) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc,nativeAffineIso_inv_over,Category.assoc,AffineSpace.map_over,
      ←Category.assoc,nativeAffineIso_inv_over,←Spec.map_comp,←Spec.map_comp,
      ←CommRingCat.ofHom_comp,←CommRingCat.ofHom_comp,Polynomial.mapRingHom_comp_C]
  · rintro ⟨⟩
    simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,AffineSpace.map_appTop_coord,
      nativeAffineIso_inv_coord]
    exact (congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (mapRingHom f))).hom
      (Polynomial.X : R[X]))).symm.trans (congrArg (Scheme.ΓSpecIso (.of A[X])).inv (Polynomial.map_X f))

private theorem infinityBaseChart_restrict {U V : X.affineOpens} (a : U ≤ V) :
    Spec.map (CommRingCat.ofHom (mapRingHom (affineRestriction a).hom)) ≫ infinityBaseChart V =
      infinityBaseChart U := by
  rw [infinityBaseChart,infinityBaseChart,←Category.assoc]
  apply congrArg (· ≫ infinityChart X)
  rw [ambientTimeChart,ambientTimeChart,←Category.assoc,nativeAffineIso_natural,Category.assoc,
    ←AffineSpace.map_comp]
  apply congrArg (fun h ↦ (nativeAffineIso _ _).inv ≫ AffineSpace.map _ h)
  change Spec.map (affineRestriction a) ≫ V.property.isoSpec.inv ≫ V.val.ι =
    U.property.isoSpec.inv ≫ U.val.ι
  rw [←Category.assoc,specMap_affineRestriction,Category.assoc,Scheme.homOfLE_ι]

private theorem infinityReesChart_restrict {U V : X.affineOpens} (a : U ≤ V) :
    compareTo (center (𝓘.ideal V)) (mapRingHom (affineRestriction a).hom)
        (center (𝓘.ideal U)) (polynomialCenter_map _ _ _ (𝓘.map_ideal a)) ≫ infinityReesChart 𝓘 V =
      infinityReesChart 𝓘 U := by
  let J := 𝓘.map (infinitySection X)
  have h := (cartierTest_coordinate J (infinityBaseChart U) _ (infinityBaseChart_center 𝓘 U) _).mp
    (exceptional_cartier (center (𝓘.ideal U)))
  refine (lift_unique J _ h).unique ?_ (infinityReesChart_over 𝓘 U)
  rw [Category.assoc,infinityReesChart_over,←Category.assoc,compareTo_projection,
    Category.assoc,infinityBaseChart_restrict]

@[reassoc] theorem completedConeChart_restrict {U V : X.affineOpens} (a : U ≤ V) :
    completedConeMap (affineRestriction a).hom (𝓘.ideal V) (𝓘.ideal U) (𝓘.map_ideal a) ≫
      completedConeChart 𝓘 V = completedConeChart 𝓘 U := by
  apply (cancel_mono (divisorInBlowup (𝓘.map (infinitySection X)))).mp
  simp only [completedConeChart,Category.assoc,exceptionalOnInfinityChart_over]
  rw [←Category.assoc,completedConeMap_to_exceptional,Category.assoc,
    projectivizedNormalMap_embedding_assoc,infinityReesChart_restrict]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end

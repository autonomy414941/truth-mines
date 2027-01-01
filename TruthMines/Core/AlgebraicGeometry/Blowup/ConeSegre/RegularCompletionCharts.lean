/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.AugmentedChartRestriction
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularCompletionCover
/-! # The projective completion of a regular normal cone in homogeneous coordinates
Both directions of the scheme comparison are genuine morphisms induced by
graded algebra maps. It is an isomorphism over the original centre with its
scheme structure, including all nilpotents. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open TruthMines.Core.Algebra.SymmetricGrading
open Projectivization Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
  (U : FramedAmbient I c)
local notation "E" => conormalModule I
local notation "A" => VectorTotalSpace.augmented E
local notation "b" => U.property.some
local notation "K" => I.ideal U.val
local notation "V" => VectorTotalSpace.augmentOpen E c (frameU I c U.val b)
local notation "f" => completedRegularGraded I c h U.val b
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] completionRing
abbrev qEquiv := RingEquiv.ofBijective (f).toRingHom (completedRegular_bijective I c h U.val b)
def inverseCompletion : completionComponent K →+*ᵍ
    gradedPiece (sectionRing A (c+1) V) (sectionModule A (c+1) V) where
  __ := (qEquiv I c h U).symm.toRingHom
  map_mem := by
    intro n y hy
    let e := qEquiv I c h U
    exact inverse_preserves_piece (G := completionComponent K) (H := gradedPiece _ _)
      e.symm f (fun _ ↦ rfl) n y hy

def regularCompletionChartIso : completedConeProj K ≅
    affineProjectivization (sectionRing A (c+1) V) (sectionModule A (c+1) V) where
  hom := Proj.map f (ProjectiveSpace.quotient_irrelevant f (completedRegular_bijective I c h U.val b).2)
  inv := Proj.map (inverseCompletion I c h U) (ProjectiveSpace.quotient_irrelevant _
    (qEquiv I c h U).symm.surjective)
  hom_inv_id := by
    rw [←Proj.map_comp]
    have l : (f).comp (inverseCompletion I c h U) = GradedRingHom.id _ := by
      apply DFunLike.ext; intro x; exact (qEquiv I c h U).apply_symm_apply x
    simp only [l,Proj.map_id]
  inv_hom_id := by
    rw [←Proj.map_comp]
    have r : (inverseCompletion I c h U).comp f = GradedRingHom.id _ := by
      apply DFunLike.ext; intro x; exact (qEquiv I c h U).symm_apply_apply x
    simp only [r,Proj.map_id]

/-- On the affine base this is the map of the completed graded algebra,
composed with the inverse image of the ring of actual local sections. -/
theorem regularCompletionChart_overAffine :
    (regularCompletionChartIso I c h U).hom ≫ affineProjection =
      completedProjection K ≫ Spec.map (baseRead I U.val).hom := by
  let a := (Projectivization.scalarZero (R := sectionRing A (c+1) V) (M := sectionModule A (c+1) V))
  let r := (baseRead I U.val).hom.hom
  let w := (completionScalar K).comp r
  have hs (z) : f (a z).val = (w z).val :=
    (completedRegular_scalar I c h U.val b z).trans (congrArg Polynomial.C
      (comparison_commutes_base I c h U.val b z))
  have H := ProjectiveSpace.projMap_over_scalars f (ProjectiveSpace.quotient_irrelevant f
    (completedRegular_bijective I c h U.val b).2) a w hs
  rw [completedProjection_toSpecZero]
  refine H.trans ?_
  unfold independentCompletedProjection
  rw [Category.assoc]
  apply congrArg (Proj.toSpecZero (completionComponent K) ≫ ·)
  exact Spec.map_comp (baseRead I U.val).hom (CommRingCat.ofHom (completionScalar K))

private theorem baseRead_overCenter :
    Spec.map (baseRead I U.val).hom ≫ (centerOpen_affine I U.val).fromSpec = I.subschemeCover.f U.val := by
  let B := centerOpen I U.val
  let i := I.subschemeCover.f U.val
  let j := (centerOpen_affine I U.val).fromSpec
  let : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (I.subschemeCover.f U.val))
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (centerOpen_affine I U.val).fromSpec)
  have m := affineChartRead_map (𝟙 I.subscheme) i j B B
    (I.opensRange_subschemeCover_map _) (centerOpen_affine I U.val).opensRange_fromSpec
    (show B ≤ (𝟙 I.subscheme) ⁻¹ᵁ B from le_refl _)
  have z : (affineChartReadIso j B (centerOpen_affine I U.val).opensRange_fromSpec).hom = 𝟙 _ :=
    affineChartRead_fromSpec _ _
  have zi : (affineChartReadIso j B (centerOpen_affine I U.val).opensRange_fromSpec).inv = 𝟙 _ := by
    let e := affineChartReadIso j B (centerOpen_affine I U.val).opensRange_fromSpec
    exact (Category.comp_id e.inv).symm.trans ((congrArg (e.inv ≫ ·) z.symm).trans e.inv_hom_id)
  have idr : Scheme.Hom.appLE (𝟙 I.subscheme) B B (show B ≤ (𝟙 I.subscheme) ⁻¹ᵁ B from le_rfl) = 𝟙 _ := by
    change 𝟙 _ ≫ I.subscheme.presheaf.map (𝟙 (Opposite.op B)) = 𝟙 _
    simp
  rw [Category.comp_id,zi,idr,Category.id_comp,Category.id_comp] at m
  exact m.symm

abbrev bundle := projectivization A (c+1) (VectorTotalSpace.augmented_hasLocalFrames E c (he I c h))
def regularLocalMap : completedConeProj K ⟶ bundle I c h :=
  (regularCompletionChartIso I c h U).hom ≫
    (Relative.gluing A _ (VectorTotalSpace.augmented_hasLocalFrames E c (he I c h))).cover.f V

@[reassoc] theorem regularLocalMap_over :
    regularLocalMap I c h U ≫ Relative.projection A _ (VectorTotalSpace.augmented_hasLocalFrames E c (he I c h)) =
      completedProjection K ≫ I.subschemeCover.f U.val := by
  let i := (regularCompletionChartIso I c h U).hom
  let a := Relative.affineChart_isPullback A (c+1) (VectorTotalSpace.augmented_hasLocalFrames E c (he I c h)) V
  have eu := a.w.symm
  calc
    _ = i ≫ _ := Category.assoc .. 
    _ = i ≫ (affineProjection ≫ (V).val.property.fromSpec) := by
      exact congrArg (i ≫ ·) (eu.trans (Category.assoc ..))
    _ = (completedProjection K ≫ Spec.map (baseRead I U.val).hom) ≫ (V).val.property.fromSpec := by
      rw [←Category.assoc,show i ≫ affineProjection = _ from regularCompletionChart_overAffine I c h U]
    _ = _ := (Category.assoc ..).trans (congrArg (completedProjection K ≫ ·) (baseRead_overCenter I c U))

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.Blowup.FlatBaseChange
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GlobalFamily

/-! # Blowup of a closed subscheme of an arbitrary scheme

The Rees charts are glued by their actual flat-base-change squares on the
directed system of affine opens. No separatedness of the base scheme or
finiteness of the ideal sheaf is needed. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives.NormalDeformation (affineRestriction chart_base_naturality)
namespace TruthMines.Core.AlgebraicGeometry.Blowup
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Restriction of the actual Rees blowup to a smaller affine open. -/
def restrictMap {U V : X.affineOpens} (a : U ≤ V) :
    overAffine (I.ideal U) ⟶ overAffine (I.ideal V) :=
  compareTo (I.ideal V) (affineRestriction a).hom (I.ideal U) (I.map_ideal a)

@[reassoc]
theorem restrictMap_projection {U V : X.affineOpens} (a : U ≤ V) :
    restrictMap I a ≫ blowupProjection (I.ideal V) =
      blowupProjection (I.ideal U) ≫ Spec.map (affineRestriction a) :=
  compareTo_projection _ _ _ _

private theorem specRestrict_id (U : X.affineOpens) :
    Spec.map (affineRestriction (le_refl U)) = 𝟙 _ := by
  unfold affineRestriction
  rw [show (homOfLE (show U.val ≤ U.val from le_refl _)).op = 𝟙 _ from rfl,X.presheaf.map_id,Spec.map_id]

private theorem specRestrict_comp {U V W : X.affineOpens} (a : U ≤ V) (b : V ≤ W) :
    Spec.map (affineRestriction (a.trans b)) = Spec.map (affineRestriction a) ≫ Spec.map (affineRestriction b) := by
  rw [←Spec.map_comp]
  apply congrArg Spec.map
  exact X.presheaf.map_comp (homOfLE (show V.val ≤ W.val from b)).op
    (homOfLE (show U.val ≤ V.val from a)).op

def reesChartFunctor : X.directedAffineCover.I₀ ⥤ Scheme.{u} where
  obj U := overAffine (I.ideal U)
  map h := restrictMap I (leOfHom h)
  map_id U := by
    apply ext_of_cartier _ (exceptional_cartier (I.ideal U))
    · rw [restrictMap_projection,specRestrict_id]; exact Category.comp_id _
    · exact Category.id_comp _
  map_comp {U V W} f g := by
    let a : U ≤ V := leOfHom f
    let b : V ≤ W := leOfHom g
    apply ext_of_cartier _ (compareTo_cartier (I.ideal W) (affineRestriction (a.trans b)).hom
      (I.ideal U) (I.map_ideal (a.trans b)))
    · exact restrictMap_projection I (a.trans b)
    · change (restrictMap I a ≫ restrictMap I b) ≫ _ = _
      rw [Category.assoc,restrictMap_projection,restrictMap_projection_assoc]
      exact congrArg (blowupProjection (I.ideal U) ≫ ·) (specRestrict_comp a b).symm

def reesChartProjection : reesChartFunctor I ⟶ X.directedAffineCover.functorOfLocallyDirected where
  app U := blowupProjection (I.ideal U) ≫ U.property.isoSpec.inv
  naturality {_ _} h := by
    change restrictMap I (leOfHom h) ≫ blowupProjection _ ≫ _ = _ ≫ _
    rw [restrictMap_projection_assoc,chart_base_naturality,Category.assoc]; rfl

private theorem chartRestriction_flat {U V : X.affineOpens} (a : U ≤ V) : (affineRestriction a).hom.Flat := by
  apply Flat.SpecMap_iff.mp
  have he : Spec.map (affineRestriction a) = U.property.isoSpec.inv ≫ X.homOfLE a ≫ V.property.isoSpec.hom := by
    rw [←Category.assoc,←chart_base_naturality a,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [he]; infer_instance

theorem reesChartProjection_equifibered : (reesChartProjection I).Equifibered := by
  intro U V h
  let a : U ≤ V := leOfHom h
  have H := cartesian_compareTo (I.ideal V) (affineRestriction a).hom (chartRestriction_flat a)
    (I.ideal U) (I.map_ideal a)
  apply H.of_iso (Iso.refl _) (Iso.refl _) U.property.isoSpec.symm V.property.isoSpec.symm
  · simp; rfl
  · simp; rfl
  · simp; rfl
  · exact chart_base_naturality a

/-- The global geometric blowup is the gluing of the actual local
Rees projective spectra on all affine opens of the base. -/
def relativeReesData : Scheme.Cover.RelativeGluingData X.directedAffineCover where
  functor := reesChartFunctor I
  natTrans := reesChartProjection I
  equifibered := reesChartProjection_equifibered I

abbrev scheme := (relativeReesData I).glued

def projection : scheme I ⟶ X := (relativeReesData I).toBase

/-- Cartesian recognition on every affine open. -/
theorem affineSquare (U : X.affineOpens) :
    IsPullback (blowupProjection (I.ideal U) ≫ U.property.isoSpec.inv)
      ((relativeReesData I).cover.f U) U.val.ι (projection I) :=
  (relativeReesData I).isPullback_natTrans_ι_toBase U

/-- The blowup is proper if the ideal of the centre is of finite type.
The base need not be Noetherian. -/
theorem projection_proper (h : ∀ U : X.affineOpens, (I.ideal U).FG) : IsProper (projection I) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) X.directedAffineCover).mpr
  intro U
  change IsProper (pullback.snd (projection I) U.val.ι)
  rw [← (affineSquare I U).flip.isoPullback_inv_snd]
  have : IsProper (blowupProjection (I.ideal U)) := blowupProjection_proper _ (h U)
  infer_instance

variable {Y : Scheme.{u}} (f : Y ⟶ X)
/-- The canonical part of a test scheme over an affine open. -/
abbrev testPiece (U : X.affineOpens) := pullback f U.val.ι

def testMap (U : X.affineOpens) : testPiece f U ⟶ Spec Γ(X,U.val) :=
  pullback.snd f U.val.ι ≫ U.property.isoSpec.hom

/-- The scheme-theoretic pullback of the quasi-coherent centre is an
effective Cartier divisor, tested on the affine cover of the base. -/
def hasCartierInverseImage : Prop := ∀ U : X.affineOpens, CartierTest (I.ideal U) (testMap f U)

/-- On the blowup, the exceptional closed subscheme is always an
effective Cartier divisor, even if the original ideal had zero divisors. -/
theorem exceptional_effective : hasCartierInverseImage I (projection I) := by
  intro U
  let e := (affineSquare I U).flip.isoPullback
  have h := (exceptional_cartier (I.ideal U)).comp_flat _ e.inv
  have eq : e.inv ≫ blowupProjection (I.ideal U) = testMap (projection I) U := by
    have he := (affineSquare I U).flip.isoPullback_inv_snd
    change e.inv ≫ blowupProjection (I.ideal U) = pullback.snd _ _ ≫ U.property.isoSpec.hom
    rw [←he,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact eq ▸ h

private abbrev testCover : Y.OpenCover := X.directedAffineCover.pullback₁ f

private theorem testMap_naturality {U V : X.affineOpens} (a : U ≤ V) :
    (testCover f).trans (show U ⟶ V from homOfLE a) ≫ testMap f V = testMap f U ≫ Spec.map (affineRestriction a) := by
  have er : X.homOfLE a ≫ V.property.isoSpec.hom = U.property.isoSpec.hom ≫ Spec.map (affineRestriction a) := by
    apply (cancel_mono V.property.isoSpec.inv).mp
    rw [Category.assoc, Iso.hom_inv_id,Category.comp_id,Category.assoc,chart_base_naturality,
      Iso.hom_inv_id_assoc]
  change pullback.map f U.val.ι f V.val.ι (𝟙 _) (X.homOfLE a) (𝟙 _) (by simp) (by simp) ≫
    pullback.snd _ _ ≫ V.property.isoSpec.hom = (pullback.snd f U.val.ι ≫ U.property.isoSpec.hom) ≫ _
  simp only [pullback.map,pullback.lift_snd_assoc,Category.assoc,er]

/-- Stacks 31.33.5 in full: the blowup is terminal among schemes over
the base whose inverse image of the centre is effective Cartier.
Both schemes may be nonaffine and nonseparated; the centre is arbitrary. -/
theorem universal_scheme (H : hasCartierInverseImage I f) :
    ∃! g : Y ⟶ scheme I, g ≫ projection I = f := by
  let B := relativeReesData I
  let T := testCover f
  let ℓ (U : X.affineOpens) := (universal (I.ideal U) (testMap f U) (H U)).choose
  have hℓ (U : X.affineOpens) : ℓ U ≫ blowupProjection (I.ideal U) = testMap f U :=
    (universal _ _ (H U)).choose_spec.1
  let into (U : X.affineOpens) := ℓ U ≫ B.cover.f U
  have agree {U V : X.affineOpens} (h : U ⟶ V) : T.trans h ≫ into V = into U := by
    let a : U ≤ V := leOfHom h
    have hc : CartierTest (I.ideal V) (testMap f U ≫ Spec.map (affineRestriction a)) := by
      apply (cartierTest_base_comp (I.ideal V) (affineRestriction a).hom _).mp
      exact (show (I.ideal V).map (affineRestriction a).hom = I.ideal U from I.map_ideal a).symm ▸ H U
    have eq : T.trans h ≫ ℓ V = ℓ U ≫ restrictMap I a := by
      apply ext_of_cartier _ hc
      · rw [Category.assoc,hℓ]; exact testMap_naturality f a
      · rw [Category.assoc,restrictMap_projection,←Category.assoc,hℓ]
    have w : restrictMap I a ≫ B.cover.f V = B.cover.f U :=
      B.cover.trans_map h
    change T.trans h ≫ ℓ V ≫ B.cover.f V = ℓ U ≫ B.cover.f U
    rw [←Category.assoc,eq,Category.assoc,w]
  let lift := T.glueMorphismsOfLocallyDirected into (fun h ↦ agree h)
  have restriction (U : X.affineOpens) : T.f U ≫ lift = into U := T.map_glueMorphismsOfLocallyDirected into _ U
  have hlift : lift ≫ projection I = f := by
    refine T.hom_ext _ _ (fun (U : X.affineOpens) ↦ ?_)
    rw [←Category.assoc,restriction]
    change (ℓ U ≫ B.cover.f U) ≫ projection I = pullback.fst f U.val.ι ≫ f
    rw [Category.assoc,←(affineSquare I U).w,←Category.assoc,←Category.assoc,hℓ]
    change ((pullback.snd f U.val.ι ≫ U.property.isoSpec.hom) ≫ U.property.isoSpec.inv) ≫ _ = _
    simpa only [Category.assoc,Iso.hom_inv_id_assoc] using (pullback.condition (f:=f) (g:=U.val.ι)).symm
  refine ⟨lift,hlift,?_⟩
  intro g hg
  refine T.hom_ext _ _ (fun (U : X.affineOpens) ↦ ?_)
  let β := affineSquare I U
  have he : pullback.snd f U.val.ι ≫ U.val.ι = (T.f U ≫ g) ≫ projection I := by
    rw [Category.assoc,hg]; exact pullback.condition.symm
  let z := β.lift (pullback.snd f U.val.ι) (T.f U ≫ g) he
  have h₁ : z ≫ (blowupProjection (I.ideal U) ≫ U.property.isoSpec.inv) = pullback.snd f U.val.ι := β.lift_fst ..
  have h₂ : z ≫ B.cover.f U = T.f U ≫ g := β.lift_snd ..
  have ez : z = ℓ U := by
    apply ext_of_cartier _ (H U) _ (hℓ U)
    apply (cancel_mono U.property.isoSpec.inv).mp
    rw [Category.assoc,h₁]
    change _ = (pullback.snd f U.val.ι ≫ U.property.isoSpec.hom) ≫ U.property.isoSpec.inv
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [restriction,←h₂,ez]

end TruthMines.Core.AlgebraicGeometry.Blowup

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.CenterCharts

/-! # The canonical closed family of centres in the deformation -/

open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

def centerRestriction {U V : X.affineOpens} (a : U ≤ V) :
    centerChart (I.ideal U) ⟶ centerChart (I.ideal V) :=
  centerTransition (affineRestriction a).hom _ _ (I.map_ideal a).le

@[reassoc] theorem centerRestriction_inclusion {U V : X.affineOpens} (a : U ≤ V) :
    centerRestriction I a ≫ centerInclusion (I.ideal V) = centerInclusion (I.ideal U) ≫ chartMap I a :=
  centerTransition_inclusion _ _ _ _

def centerFunctor : (gluing I).cover.I₀ ⥤ Scheme.{u} where
  obj U := centerChart (I.ideal U)
  map h := centerRestriction I (leOfHom h)
  map_id U := by
    apply (cancel_mono (centerInclusion (I.ideal U))).mp
    rw [centerRestriction_inclusion,Category.id_comp]
    change _ ≫ (chartFunctor I).map (𝟙 U) = _
    simp
  map_comp {U V W} f g := by
    apply (cancel_mono (centerInclusion (I.ideal W))).mp
    rw [centerRestriction_inclusion,Category.assoc,centerRestriction_inclusion,
      centerRestriction_inclusion_assoc]
    change _ ≫ (chartFunctor I).map (f ≫ g) = _ ≫ (chartFunctor I).map f ≫ (chartFunctor I).map g
    simp

theorem centerOriginalProjection (U : X.affineOpens) :
    centerInclusion (I.ideal U) ≫ toOriginal (I.ideal U) ≫ U.2.isoSpec.inv =
      polynomialProjection _ ≫ I.glueDataObjι U := by
  change _ = polynomialProjection _ ≫ Spec.map _ ≫ U.2.isoSpec.inv
  rw [← Category.assoc,← Category.assoc (polynomialProjection _)]
  apply congrArg (fun m ↦ m ≫ U.2.isoSpec.inv)
  simp only [centerInclusion,toOriginal,polynomialProjection,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (centerPolynomial_constant _))

theorem centerRestrictionCartesian {U V : X.affineOpens} (a : U ≤ V) :
    IsPullback (centerInclusion (I.ideal U)) (centerRestriction I a)
      (chartMap I a) (centerInclusion (I.ideal V)) := by
  have H := (polynomialCartesian (centerMap (affineRestriction a).hom _ _ (I.map_ideal a).le)).paste_horiz
    (quotientRestrictionCartesian I a)
  apply IsPullback.of_right (t := (chartProjection_equifibered I (show U ⟶ V from homOfLE a)).flip)
  · change IsPullback (centerInclusion _ ≫ toOriginal _ ≫ U.2.isoSpec.inv) _
      (X.homOfLE a) (centerInclusion _ ≫ toOriginal _ ≫ V.2.isoSpec.inv)
    rw [centerOriginalProjection,centerOriginalProjection]
    exact H
  · exact (centerRestriction_inclusion I a).symm

def centerGluing : Scheme.Cover.RelativeGluingData (gluing I).cover where
  functor := centerFunctor I
  natTrans := {
    app := fun U ↦ centerInclusion (I.ideal U)
    naturality := fun {_ _} h ↦ centerRestriction_inclusion I (leOfHom h) }
  equifibered := fun {_ _} h ↦ (centerRestrictionCartesian I (leOfHom h)).flip

local instance : Quiver.IsThin (gluing I).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)
abbrev globalCenterFamily := (centerGluing I).glued

def globalCenterInclusion : globalCenterFamily I ⟶ globalDeformation I := (centerGluing I).toBase

theorem centerChartCartesian (U : X.affineOpens) :
    IsPullback (centerInclusion (I.ideal U)) ((centerGluing I).cover.f U)
      ((gluing I).cover.f U) (globalCenterInclusion I) :=
  (centerGluing I).isPullback_natTrans_ι_toBase U

instance : IsClosedImmersion (globalCenterInclusion I) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) (gluing I).cover).mpr
  intro U
  change IsClosedImmersion (pullback.snd (globalCenterInclusion I) ((gluing I).cover.f U))
  rw [← (centerChartCartesian I U).flip.isoPullback_inv_snd]
  infer_instance

def centerProjectionChart (U : X.affineOpens) : centerChart (I.ideal U) ⟶ I.subscheme :=
  polynomialProjection _ ≫ I.subschemeCover.f U

theorem centerProjectionChart_compatible {U V : X.affineOpens} (a : U ≤ V) :
    centerRestriction I a ≫ centerProjectionChart I V = centerProjectionChart I U := by
  have h := (polynomialCartesian (centerMap (affineRestriction a).hom _ _ (I.map_ideal a).le)).w
  change polynomialProjection _ ≫ I.glueDataObjMap a =
    centerRestriction I a ≫ polynomialProjection _ at h
  rw [centerProjectionChart,← Category.assoc,← h,Category.assoc,quotientRestriction_cover]
  rfl

def globalCenterProjection : globalCenterFamily I ⟶ I.subscheme :=
  (centerGluing I).cover.glueMorphismsOfLocallyDirected (centerProjectionChart I)
    (fun h ↦ centerProjectionChart_compatible I (leOfHom h))

@[reassoc (attr := simp)]
theorem chart_globalCenterProjection (U : X.affineOpens) :
    (centerGluing I).cover.f U ≫ globalCenterProjection I = centerProjectionChart I U :=
  (centerGluing I).cover.map_glueMorphismsOfLocallyDirected (centerProjectionChart I)
    (fun h ↦ centerProjectionChart_compatible I (leOfHom h)) U

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

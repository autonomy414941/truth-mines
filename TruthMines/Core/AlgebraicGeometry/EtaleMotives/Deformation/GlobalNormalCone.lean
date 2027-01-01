/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeCartesian

/-! # The normal cone as an independent scheme over the closed centre

The atlas is the spectrum of the associated graded algebra of each affine ideal;
all restrictions and its closed immersion into the deformation are canonical. -/

open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

def coneRestriction {U V : X.affineOpens} (a : U ≤ V) :
    coneChart (I.ideal U) ⟶ coneChart (I.ideal V) :=
  coneTransition (affineRestriction a).hom (I.ideal V) (I.ideal U) (I.map_ideal a).le

@[reassoc] theorem coneRestriction_inclusion {U V : X.affineOpens} (a : U ≤ V) :
    coneRestriction I a ≫ coneInclusion (I.ideal V) = coneInclusion (I.ideal U) ≫ chartMap I a :=
  (coneTransitionCartesian (affineRestriction a).hom _ _ (I.map_ideal a).le).w.symm

def coneFunctor : (gluing I).cover.I₀ ⥤ Scheme.{u} where
  obj U := coneChart (I.ideal U)
  map h := coneRestriction I (leOfHom h)
  map_id U := by
    apply (cancel_mono (coneInclusion (I.ideal U))).mp
    rw [coneRestriction_inclusion,Category.id_comp]
    change _ ≫ (chartFunctor I).map (𝟙 U) = _
    simp
  map_comp {U V W} f g := by
    apply (cancel_mono (coneInclusion (I.ideal W))).mp
    rw [coneRestriction_inclusion,Category.assoc,coneRestriction_inclusion,
      coneRestriction_inclusion_assoc]
    change _ ≫ (chartFunctor I).map (f ≫ g) = _ ≫ (chartFunctor I).map f ≫ (chartFunctor I).map g
    simp

def coneGluing : Scheme.Cover.RelativeGluingData (gluing I).cover where
  functor := coneFunctor I
  natTrans := {
    app := fun U ↦ coneInclusion (I.ideal U)
    naturality := fun {_ _} h ↦ coneRestriction_inclusion I (leOfHom h) }
  equifibered := fun {_ _} h ↦
    (coneTransitionCartesian (affineRestriction (leOfHom h)).hom _ _ (I.map_ideal (leOfHom h)).le).flip

local instance : Quiver.IsThin (gluing I).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)

/-- The normal cone of a closed subscheme, independent of any choice of a base field or time origin. -/
abbrev globalNormalCone := (coneGluing I).glued

def globalConeInclusion : globalNormalCone I ⟶ globalDeformation I := (coneGluing I).toBase

theorem coneChartCartesian (U : X.affineOpens) :
    IsPullback (coneInclusion (I.ideal U)) ((coneGluing I).cover.f U)
      ((gluing I).cover.f U) (globalConeInclusion I) :=
  (coneGluing I).isPullback_natTrans_ι_toBase U

instance : IsClosedImmersion (globalConeInclusion I) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) (gluing I).cover).mpr
  intro U
  change IsClosedImmersion (pullback.snd (globalConeInclusion I) ((gluing I).cover.f U))
  rw [← (coneChartCartesian I U).flip.isoPullback_inv_snd]
  infer_instance

def coneChartCenter (U : X.affineOpens) : coneChart (I.ideal U) ⟶ I.subscheme :=
  Spec.map (CommRingCat.ofHom (normalOverCenter (I.ideal U))) ≫ I.subschemeCover.f U

theorem coneChartCenter_ambient (U : X.affineOpens) :
    coneChartCenter I U ≫ I.subschemeι =
      coneInclusion (I.ideal U) ≫ (gluing I).cover.f U ≫ globalToOriginal I := by
  rw [coneChartCenter,Category.assoc,I.subschemeCover_map_subschemeι]
  rw [← (chartIsPullback I U).w]
  change _ ≫ (Spec.map _ ≫ U.2.isoSpec.inv) ≫ U.1.ι =
    _ ≫ (toOriginal _ ≫ U.2.isoSpec.inv) ≫ U.1.ι
  have eq : Spec.map (CommRingCat.ofHom (normalOverCenter (I.ideal U))) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) =
      coneInclusion (I.ideal U) ≫ toOriginal (I.ideal U) := by
    simp only [coneInclusion,toOriginal,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ (specialize_constant (I.ideal U) x).symm)
  simpa only [Category.assoc] using congrArg (fun m ↦ m ≫ U.2.isoSpec.inv ≫ U.1.ι) eq

theorem coneChartCenter_compatible {U V : X.affineOpens} (a : U ≤ V) :
    coneRestriction I a ≫ coneChartCenter I V = coneChartCenter I U := by
  apply (cancel_mono I.subschemeι).mp
  rw [Category.assoc,coneChartCenter_ambient,coneChartCenter_ambient,coneRestriction_inclusion_assoc]
  change _ ≫ (chartFunctor I).map (homOfLE a) ≫ (gluing I).cover.f V ≫ _ = _
  have h := (gluing I).cover.trans_map (show U ⟶ V from homOfLE a)
  rw [← Category.assoc ((chartFunctor I).map _)]
  exact congrArg (fun m ↦ coneInclusion (I.ideal U) ≫ m ≫ globalToOriginal I) h

/-- The projection factors through the actual closed subscheme, including its nilpotents. -/
def normalConeToCenter : globalNormalCone I ⟶ I.subscheme :=
  (coneGluing I).cover.glueMorphismsOfLocallyDirected (coneChartCenter I)
    (fun h ↦ coneChartCenter_compatible I (leOfHom h))

@[reassoc (attr := simp)]
theorem chart_normalConeToCenter (U : X.affineOpens) :
    (coneGluing I).cover.f U ≫ normalConeToCenter I = coneChartCenter I U :=
  (coneGluing I).cover.map_glueMorphismsOfLocallyDirected (coneChartCenter I)
    (fun h ↦ coneChartCenter_compatible I (leOfHom h)) U

theorem normalConeToCenter_ambient :
    normalConeToCenter I ≫ I.subschemeι = globalConeInclusion I ≫ globalToOriginal I := by
  apply (coneGluing I).cover.hom_ext
  intro U
  rw [chart_normalConeToCenter_assoc,coneChartCenter_ambient,← (coneChartCartesian I U).w_assoc]

variable {k : Type u} [CommRing k] (s : X ⟶ Spec (CommRingCat.of k))

def chartConeOrigin (U : X.affineOpens) : coneChart (I.ideal U) ⟶ originPoint k := by
  let _ := (scalarRestriction s U).toAlgebra
  exact coneToOrigin k (I.ideal U)

theorem chartConeOriginSquare (U : X.affineOpens) :
    IsPullback (coneInclusion (I.ideal U)) (chartConeOrigin I s U) (chartTime s I U)
      (originInclusion k) := by
  let _ := (scalarRestriction s U).toAlgebra
  exact coneOriginCartesian k (I.ideal U)

theorem chartConeOrigin_compatible {U V : X.affineOpens} (a : U ≤ V) :
    coneRestriction I a ≫ chartConeOrigin I s V = chartConeOrigin I s U := by
  have : IsClosedImmersion (originInclusion k) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  apply (cancel_mono (originInclusion k)).mp
  rw [Category.assoc,← (chartConeOriginSquare I s V).w,← (chartConeOriginSquare I s U).w,
    coneRestriction_inclusion_assoc,chartMap_time]

def normalConeToOrigin : globalNormalCone I ⟶ originPoint k :=
  (coneGluing I).cover.glueMorphismsOfLocallyDirected (chartConeOrigin I s)
    (fun h ↦ chartConeOrigin_compatible I s (leOfHom h))

@[reassoc (attr := simp)]
theorem chart_normalConeToOrigin (U : X.affineOpens) :
    (coneGluing I).cover.f U ≫ normalConeToOrigin I s = chartConeOrigin I s U :=
  (coneGluing I).cover.map_glueMorphismsOfLocallyDirected (chartConeOrigin I s)
    (fun h ↦ chartConeOrigin_compatible I s (leOfHom h)) U

/-- The canonical closed embedding of the independently glued normal cone exhibits the
entire normal cone as the scheme-theoretic fibre over zero, not just pointwise on affines. -/
theorem normalConeOriginCartesian :
    IsPullback (globalConeInclusion I) (normalConeToOrigin I s) (globalTime s I) (originInclusion k) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (gluing I).cover
  intro U
  let H := (coneChartCartesian I U).flip
  apply (chartConeOriginSquare I s U).of_iso H.isoPullback (.refl _) (.refl _) (.refl _)
  · simp [Scheme.Cover.pullbackHom]
  · rw [Iso.refl_hom,Category.comp_id]
    change chartConeOrigin I s U = H.isoPullback.hom ≫ pullback.fst _ _ ≫ normalConeToOrigin I s
    rw [← Category.assoc,H.isoPullback_hom_fst,chart_normalConeToOrigin]
  · simpa only [Iso.refl_hom,Category.comp_id,Category.id_comp] using (chart_globalTime s I U).symm
  · simp

def normalConeOriginIso : globalNormalCone I ≅ pullback (globalTime s I) (originInclusion k) :=
  (normalConeOriginCartesian I s).isoPullback

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

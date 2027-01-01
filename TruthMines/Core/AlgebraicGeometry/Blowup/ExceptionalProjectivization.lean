/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalRestriction
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.CenterCharts

/-! # The exceptional divisor is the relative projective spectrum of the conormal algebra

The diagram uses the graded coefficient-restriction maps on **all** affine opens.
The colimit here is in schemes; no separation or finiteness of the centre is required. -/
open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
@[expose] public noncomputable section
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

instance (U : X.affineOpens) : IsOpenImmersion (exceptionalChartInclusion I U) :=
  (exceptionalProjectiveCover I).map_prop U

/-- The honest graded restriction diagram defining the relative projective spectrum. -/
def normalProjDiagram : X.affineOpens ⥤ Scheme.{u} where
  obj U := projectivizedNormal (I.ideal U)
  map {U V} f := projectivizedNormalMap (affineRestriction (leOfHom f)).hom
    (I.ideal V) (I.ideal U) (I.map_ideal (leOfHom f))
  map_id U := by
    apply (cancel_mono (exceptionalChartInclusion I U)).mp
    rw [exceptionalChartInclusion_naturality,Category.id_comp]
  map_comp {U V W} f g := by
    apply (cancel_mono (exceptionalChartInclusion I W)).mp
    rw [Category.assoc,exceptionalChartInclusion_naturality,exceptionalChartInclusion_naturality,
      exceptionalChartInclusion_naturality]

/-- The canonical cocone from the genuine local graded-ring projective spectra. -/
def exceptionalCocone : Cocone (normalProjDiagram I) where
  pt := exceptional I
  ι := { app := exceptionalChartInclusion I
         naturality := by
           intro U V f
           change projectivizedNormalMap _ _ _ (I.map_ideal (leOfHom f)) ≫ exceptionalChartInclusion I V =
             exceptionalChartInclusion I U ≫ 𝟙 _
           rw [Category.comp_id]
           exact exceptionalChartInclusion_naturality I (leOfHom f) }

abbrev exceptionalAmbientCover : (exceptional I).OpenCover :=
  X.directedAffineCover.pullback₁ (divisorOverCenter I ≫ I.subschemeι)

def exceptionalChartAsPreimage (U : X.affineOpens) :
    projectivizedNormal (I.ideal U) ≅ (exceptionalAmbientCover I).X U :=
  ((projectivizedNormal_chart I U).paste_horiz (closedCenterCartesian I U)).flip.isoPullback

private theorem chartAsPreimage_inv_chart (U : X.affineOpens) :
    (exceptionalChartAsPreimage I U).inv ≫ exceptionalChartInclusion I U = (exceptionalAmbientCover I).f U :=
  ((projectivizedNormal_chart I U).paste_horiz (closedCenterCartesian I U)).flip.isoPullback_inv_fst

private theorem preimage_transition {U V : X.affineOpens} (i : U ⟶ V) :
    (exceptionalAmbientCover I).trans i ≫ (exceptionalChartAsPreimage I V).inv =
      (exceptionalChartAsPreimage I U).inv ≫ (normalProjDiagram I).map i := by
  apply (cancel_mono (exceptionalChartInclusion I V)).mp
  rw [Category.assoc,chartAsPreimage_inv_chart,Category.assoc]
  exact ((exceptionalAmbientCover I).trans_map i).trans
    ((chartAsPreimage_inv_chart I U).symm.trans
      (congrArg ((exceptionalChartAsPreimage I U).inv ≫ ·)
        (exceptionalChartInclusion_naturality I (leOfHom i)).symm))

private theorem preimage_cocone_compat (c : Cocone (normalProjDiagram I))
    {U V : (exceptionalAmbientCover I).I₀} (i : U ⟶ V) :
    (exceptionalAmbientCover I).trans i ≫ (exceptionalChartAsPreimage I V).inv ≫ c.ι.app V =
      (exceptionalChartAsPreimage I U).inv ≫ c.ι.app U := by
  rw [←Category.assoc,preimage_transition,Category.assoc,c.w i]

def fromExceptionalProjCocone (c : Cocone (normalProjDiagram I)) : exceptional I ⟶ c.pt :=
  (exceptionalAmbientCover I).glueMorphismsOfLocallyDirected (fun U ↦ (exceptionalChartAsPreimage I U).inv ≫ c.ι.app U)
    (by exact preimage_cocone_compat I c)

private theorem fromCocone_fac (c : Cocone (normalProjDiagram I)) (U : X.affineOpens) :
    exceptionalChartInclusion I U ≫ fromExceptionalProjCocone I c = c.ι.app U := by
  apply (cancel_epi (exceptionalChartAsPreimage I U).inv).mp
  rw [←Category.assoc,chartAsPreimage_inv_chart]
  exact (exceptionalAmbientCover I).map_glueMorphismsOfLocallyDirected
    (fun V ↦ (exceptionalChartAsPreimage I V).inv ≫ c.ι.app V) (preimage_cocone_compat I c) U

/-- For an arbitrary scheme and arbitrary quasi-coherent ideal, the actual
scheme-theoretic inverse image of the centre in its blowup *is* the relative
projective spectrum of the associated graded algebra: it has the full gluing
universal property in schemes for the genuine affine restriction diagram. -/
def exceptionalIsColimit : IsColimit (exceptionalCocone I) where
  desc := by exact fromExceptionalProjCocone I
  fac := by exact fromCocone_fac I
  uniq c m hm := by
    apply (exceptionalProjectiveCover I).hom_ext
    intro U
    change exceptionalChartInclusion I U ≫ m = exceptionalChartInclusion I U ≫ fromExceptionalProjCocone I c
    rw [fromCocone_fac]; exact hm U

instance : HasColimit (normalProjDiagram I) :=
  HasColimit.mk ⟨exceptionalCocone I,exceptionalIsColimit I⟩

/-- The scheme glued from the local conormal projective spectra is canonically
isomorphic to the exceptional divisor. -/
def exceptionalRelativeProjIso : colimit (normalProjDiagram I) ≅ exceptional I :=
  (colimit.isColimit (normalProjDiagram I)).coconePointUniqueUpToIso (exceptionalIsColimit I)

@[reassoc (attr := simp)] theorem ι_exceptionalRelativeProjIso (U : X.affineOpens) :
    colimit.ι (normalProjDiagram I) U ≫ (exceptionalRelativeProjIso I).hom =
      exceptionalChartInclusion I U :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ U

end TruthMines.Core.AlgebraicGeometry.Blowup

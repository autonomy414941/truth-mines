/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalAffine
public import TruthMines.Core.AlgebraicGeometry.Blowup.Functorial

/-! # The exceptional divisor on every affine open of its closed centre -/
@[expose] public noncomputable section

open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The exceptional divisor as a scheme over the actual closed centre. -/
abbrev exceptional := pullback (projection I) I.subschemeι

abbrev divisorOverCenter : exceptional I ⟶ I.subscheme := pullback.snd _ _
abbrev divisorInBlowup : exceptional I ⟶ scheme I := pullback.fst _ _

/-- The Rees affine chart over the spectrum of the coordinate ring of the open. -/
theorem affineSquare_overSpec (U : X.affineOpens) :
    IsPullback (blowupProjection (I.ideal U)) ((relativeReesData I).cover.f U)
      U.property.fromSpec (projection I) := by
  apply (affineSquare I U).of_iso (.refl _) U.property.isoSpec (.refl _) (.refl _)
  · simp only [Iso.refl_hom,Category.id_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
  · simp only [Iso.refl_hom,Category.comp_id,IsAffineOpen.fromSpec,Iso.hom_inv_id_assoc]
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]

private theorem center_square (U : X.affineOpens) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.property.fromSpec =
      I.subschemeCover.f U ≫ I.subschemeι :=
  (I.glueDataObjι_ι U).symm.trans (I.subschemeCover_map_subschemeι U).symm

private theorem full_chart (U : X.affineOpens) :
    IsPullback (exceptionalEmbedding (I.ideal U) ≫ (relativeReesData I).cover.f U)
      (exceptionalProjection (I.ideal U)) (projection I) (I.subschemeCover.f U ≫ I.subschemeι) := by
  rw [←center_square I U]
  exact (exceptional_cartesian (I.ideal U)).paste_horiz (affineSquare_overSpec I U).flip

/-- The canonical map from the unmodified projective spectrum of
the associated graded algebra on an affine open into the exceptional divisor. -/
def exceptionalChartInclusion (U : X.affineOpens) : projectivizedNormal (I.ideal U) ⟶ exceptional I :=
  pullback.lift (exceptionalEmbedding (I.ideal U) ≫ (relativeReesData I).cover.f U)
    (exceptionalProjection (I.ideal U) ≫ I.subschemeCover.f U)
    (by exact (full_chart I U).w.trans (Category.assoc ..).symm)

@[reassoc (attr := simp)] theorem exceptionalChartInclusion_toBlowup (U : X.affineOpens) :
    exceptionalChartInclusion I U ≫ divisorInBlowup I =
      exceptionalEmbedding (I.ideal U) ≫ (relativeReesData I).cover.f U := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem exceptionalChartInclusion_toCenter (U : X.affineOpens) :
    exceptionalChartInclusion I U ≫ divisorOverCenter I =
      exceptionalProjection (I.ideal U) ≫ I.subschemeCover.f U := pullback.lift_snd ..

/-- In all the canonical affine charts of the closed centre, the
exceptional divisor is the projectivized conormal algebra. The maps
are over the centre and into the same blowup, so the charts glue with
their scheme structures, not just their sets of points. -/
theorem projectivizedNormal_chart (U : X.affineOpens) :
    IsPullback (exceptionalProjection (I.ideal U)) (exceptionalChartInclusion I U)
      (I.subschemeCover.f U) (divisorOverCenter I) := by
  apply IsPullback.of_bot (t := (IsPullback.of_hasPullback (projection I) I.subschemeι).flip)
  · rw [exceptionalChartInclusion_toBlowup]
    exact (full_chart I U).flip
  · exact (exceptionalChartInclusion_toCenter I U).symm

/-- The exceptional subscheme is covered by the genuine projective spectra of the
associated graded algebras. The index ranges over all affine opens of the ambient scheme;
nothing is assumed about generation or the existence of a single affine centre. -/
def exceptionalProjectiveCover : (exceptional I).OpenCover :=
  Scheme.Cover.copy (P := @IsOpenImmersion)
    (I.subschemeCover.openCover.pullback₁ (divisorOverCenter I)) X.affineOpens
    (fun U ↦ projectivizedNormal (I.ideal U)) (exceptionalChartInclusion I) (Equiv.refl _)
    (fun U ↦ (projectivizedNormal_chart I U).flip.isoPullback)
    (fun U ↦ (projectivizedNormal_chart I U).flip.isoPullback_hom_fst.symm)

end TruthMines.Core.AlgebraicGeometry.Blowup

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectivizationTransition
public import Mathlib.AlgebraicGeometry.RelativeGluing

/-! # Relative projectivization of a genuine locally free sheaf

Over each affine open subordinate to a frame, the chart is Proj of the symmetric
algebra of the actual sections. Symmetric generators give the gluing identities;
arbitrary affine inclusions, not only principal opens, yield Cartesian squares. -/

open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (specMap_affineRestriction)
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule localBasis scalarRes chartGraded chart_eq_framed chart_id chart_comp)
@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry SymmetricAlgebra
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
namespace Relative
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ)
set_option backward.isDefEq.respectTransparency false

/-- The restriction on actual sections is admissible for projectivization, since in a frame it is scalar extension. -/
theorem chartIrrelevant {U V : FramedAffine E d} (h : U ≤ V) :
    HomogeneousIdeal.irrelevant (gradedPiece (sectionRing E d U) (sectionModule E d U)) ≤
      (HomogeneousIdeal.irrelevant (gradedPiece (sectionRing E d V) (sectionModule E d V))).map (chartGraded E d h) := by
  rw [chart_eq_framed]
  exact framedGraded_irrelevant (scalarRes E d h) (localBasis E d (le_refl V)) (localBasis E d h)

/-- The projective spaces on the affine basis form a functor independent of
coordinate choices: on generators the transition is exactly restriction. -/
def chartFunctor (he : HasLocalFrames E d) : (frameCover E d he).I₀ ⥤ Scheme.{u} where
  obj U := affineProjectivization (sectionRing E d U) (sectionModule E d U)
  map h := Proj.map (chartGraded E d (leOfHom h)) (chartIrrelevant E d (leOfHom h))
  map_id U := by
    calc
      _ = Proj.map (GradedRingHom.id _) (by simp) := by congr 1; exact chart_id E d U
      _ = _ := Proj.map_id
  map_comp a b := by
    rw [← Proj.map_comp]; congr 1
    exact chart_comp E d (leOfHom a) (leOfHom b)

abbrev localProjection (U : FramedAffine E d) :=
  affineProjection (R := sectionRing E d U) (M := sectionModule E d U) ≫ U.val.property.isoSpec.inv

theorem chartCartesian (he : HasLocalFrames E d) {U V : FramedAffine E d} (h : U ≤ V) :
    IsPullback ((chartFunctor E d he).map (homOfLE h)) (localProjection E d U)
      (localProjection E d V) (X.homOfLE (show U.val.val ≤ V.val.val from h)) := by
  have H := framedMap_cartesian (scalarRes E d h) (localBasis E d (le_refl V)) (localBasis E d h)
  apply H.of_iso (Iso.refl _) (Iso.refl _) U.val.property.isoSpec.symm V.val.property.isoSpec.symm
  · simp
    change framedMap _ _ _ = Proj.map (chartGraded E d h) _
    unfold framedMap
    congr 1
    exact (chart_eq_framed E d h).symm
  · simp
  · simp
  · exact specMap_affineRestriction (show U.val ≤ V.val from h)

def localProjectionHom (he : HasLocalFrames E d) :
    chartFunctor E d he ⟶ (frameCover E d he).functorOfLocallyDirected where
  app U := localProjection E d U
  naturality {_ _} h := (chartCartesian E d he (leOfHom h)).w

/-- The locally defined relative Proj glues along all affine frame subdomains. -/
def gluing (he : HasLocalFrames E d) : Scheme.Cover.RelativeGluingData (frameCover E d he) where
  functor := chartFunctor E d he
  natTrans := localProjectionHom E d he
  equifibered := by intro U V h; exact chartCartesian E d he (leOfHom h)

/-- Grothendieck projectivization of an actual finite rank locally free sheaf. -/
abbrev projectivization (he : HasLocalFrames E d) : Scheme.{u} := (gluing E d he).glued

/-- The structural morphism of the projectivization. -/
def projection (he : HasLocalFrames E d) : projectivization E d he ⟶ X := (gluing E d he).toBase

/-- On every affine open lying inside a trivializing neighborhood, the global
projection pulls back to Proj of the symmetric algebra of the module of sections. -/
theorem affineChart_isPullback (he : HasLocalFrames E d) (U : FramedAffine E d) :
    IsPullback (affineProjection (R := sectionRing E d U) (M := sectionModule E d U) ≫ U.val.property.isoSpec.inv)
      ((gluing E d he).cover.f U) U.val.val.ι (projection E d he) :=
  (gluing E d he).isPullback_natTrans_ι_toBase U

end Relative
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization

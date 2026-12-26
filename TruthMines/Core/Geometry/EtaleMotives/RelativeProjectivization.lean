/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.VectorFrameCover
public import TruthMines.Core.Geometry.EtaleMotives.ProjectivizationTransition
public import TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction
public import Mathlib.AlgebraicGeometry.RelativeGluing

/-! # Relative projectivization of a genuine locally free sheaf

Over each affine open subordinate to a frame, the chart is Proj of the symmetric
algebra of the actual sections. Symmetric generators give the gluing identities;
arbitrary affine inclusions, not only principal opens, yield Cartesian squares. -/

open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction specMap_affineRestriction)
@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry SymmetricAlgebra
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization
namespace Relative
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ)
set_option backward.isDefEq.respectTransparency false

abbrev sectionRing (U : FramedAffine E d) := Γ(X,U.val.val)
abbrev sectionModule (U : FramedAffine E d) := Γ(E,U.val.val)

def localBasis {U V : FramedAffine E d} (h : U ≤ V) :
    Module.Basis (ULift.{u} (Fin d)) (sectionRing E d U) (sectionModule E d U) :=
  (sectionBasis V.property.choose_spec.2.some ((show U.val.val ≤ V.val.val from h).trans V.property.choose_spec.1)).reindex Equiv.ulift.symm

abbrev scalarRes {U V : FramedAffine E d} (h : U ≤ V) : sectionRing E d V →+* sectionRing E d U :=
  (affineRestriction (show U.val ≤ V.val from h)).hom

abbrev res {U V : FramedAffine E d} (h : U ≤ V) :
    sectionModule E d V →ₛₗ[scalarRes E d h] sectionModule E d U :=
  E.val.restrictₛₗ (homOfLE (show U.val.val ≤ V.val.val from h)).op

private theorem res_basis {U V : FramedAffine E d} (h : U ≤ V) (i : ULift.{u} (Fin d)) :
    res E d h (localBasis E d (le_refl V) i) = localBasis E d h i := by
  simp only [localBasis,Module.Basis.reindex_apply,res]
  exact sectionBasis_restrict V.property.choose_spec.2.some
    V.property.choose_spec.1 (show U.val.val ≤ V.val.val from h) i.down

/-- The graded transition on symmetric algebras of actual sections. -/
def chartGraded {U V : FramedAffine E d} (h : U ≤ V) :
    gradedPiece (sectionRing E d V) (sectionModule E d V) →+*ᵍ gradedPiece (sectionRing E d U) (sectionModule E d U) :=
  framedGraded (scalarRes E d h) (localBasis E d (le_refl V)) (localBasis E d h)

theorem chart_scalar {U V : FramedAffine E d} (h : U ≤ V) (r : sectionRing E d V) :
    chartGraded E d h (algebraMap (sectionRing E d V) _ r) = algebraMap (sectionRing E d U) _ (scalarRes E d h r) :=
  framedGraded_scalar _ _ _ _

theorem chart_generator {U V : FramedAffine E d} (h : U ≤ V) (v : sectionModule E d V) :
    chartGraded E d h (ι (sectionRing E d V) (sectionModule E d V) v) = ι (sectionRing E d U) _ (res E d h v) :=
  framedGraded_generator _ _ _ _ (res_basis E d h) v

theorem chart_id (U : FramedAffine E d) :
    chartGraded E d (le_refl U) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro z
  change chartGraded E d (le_refl U) z = z
  induction z using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [chart_scalar]; congr 1
    change (X.presheaf.map (𝟙 _)).hom r = r
    rw [X.presheaf.map_id]; rfl
  | ι v =>
    rw [chart_generator]; congr 1
    change E.presheaf.map (𝟙 _) v = v
    rw [E.presheaf.map_id]; rfl
  | mul _ _ ha hb => simp [map_mul,ha,hb]
  | add _ _ ha hb => simp [map_add,ha,hb]

theorem chart_comp {U V W : FramedAffine E d} (a : U ≤ V) (b : V ≤ W) :
    chartGraded E d (a.trans b) = (chartGraded E d a).comp (chartGraded E d b) := by
  apply DFunLike.ext; intro z
  change chartGraded E d (a.trans b) z = chartGraded E d a (chartGraded E d b z)
  induction z using SymmetricAlgebra.induction with
  | algebraMap r =>
    simp only [chart_scalar]; congr 1
    exact congrArg (fun m : sectionRing E d W ⟶ sectionRing E d U ↦ m.hom r)
      (X.presheaf.map_comp (homOfLE (show V.val.val ≤ W.val.val from b)).op
        (homOfLE (show U.val.val ≤ V.val.val from a)).op)
  | ι v =>
    simp only [chart_generator]; congr 1
    exact E.val.map_comp_apply (homOfLE (show V.val.val ≤ W.val.val from b)).op
      (homOfLE (show U.val.val ≤ V.val.val from a)).op v
  | mul _ _ ha hb => simp [map_mul,ha,hb]
  | add _ _ ha hb => simp [map_add,ha,hb]

/-- The projective spaces on the affine basis form a functor independent of
coordinate choices: on generators the transition is exactly restriction. -/
def chartFunctor (he : HasLocalFrames E d) : (frameCover E d he).I₀ ⥤ Scheme.{u} where
  obj U := affineProjectivization (sectionRing E d U) (sectionModule E d U)
  map h := Proj.map (chartGraded E d (leOfHom h)) (framedGraded_irrelevant _ _ _)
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
  · simp; rfl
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
end TruthMines.Core.Geometry.EtaleMotives.Projectivization

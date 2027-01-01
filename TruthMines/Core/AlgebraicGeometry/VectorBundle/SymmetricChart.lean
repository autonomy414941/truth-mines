/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.SymmetricGrading.FrameMap
public import TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorFrameCover

/-! # Symmetric algebras on affine frame charts
The degree-preserving restriction on sections is shared by the affine and
projective spectra. Its identity and composition laws are proved on scalars
and linear generators before either geometric family is glued. -/

@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry SymmetricAlgebra
namespace TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart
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
  linearGraded (res E d h)

/-- Local coordinates recover the same transition; the definition itself uses only restriction. -/
theorem chart_eq_framed {U V : FramedAffine E d} (h : U ≤ V) :
    chartGraded E d h =
      framedGraded (scalarRes E d h) (localBasis E d (le_refl V)) (localBasis E d h) :=
  linearGraded_eq_framed _ _ _ _ (res_basis E d h)

theorem chart_scalar {U V : FramedAffine E d} (h : U ≤ V) (r : sectionRing E d V) :
    chartGraded E d h (algebraMap (sectionRing E d V) _ r) = algebraMap (sectionRing E d U) _ (scalarRes E d h r) :=
  linearGraded_scalar _ _

theorem chart_generator {U V : FramedAffine E d} (h : U ≤ V) (v : sectionModule E d V) :
    chartGraded E d h (ι (sectionRing E d V) (sectionModule E d V) v) = ι (sectionRing E d U) _ (res E d h v) :=
  linearGraded_generator _ _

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

end TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart

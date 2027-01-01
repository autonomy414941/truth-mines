/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.AffineSpace

/-! # The abelian cone of a locally free sheaf
The chart over a framed affine open is the affine spectrum of the actual
symmetric algebra of its sections. The transition functions act by restriction
on those sections; every chart is Cartesian. This is the quotient convention
for the total space, as in Stacks Project, Section 27.6. -/

open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (specMap_affineRestriction)
open TruthMines.Core.Algebra.SymmetricGrading (framedGraded)
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule localBasis scalarRes chartGraded chart_eq_framed chart_id chart_comp)
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SymmetricAlgebra
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S M N J : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

abbrev affineModel (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] :=
  Spec (.of (SymmetricAlgebra R M))

abbrev affineProjection := Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)))

/-- A frame gives a genuine affine-space isomorphism on the affine base. -/
def modelFrame (b : Module.Basis J R M) : affineModel R M ≅ 𝔸(J; Spec (.of R)) :=
  Scheme.Spec.mapIso (equivMvPolynomial b).symm.toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso J (.of R)).symm

theorem modelFrame_over (b : Module.Basis J R M) :
    (modelFrame b).hom ≫ (𝔸(J; Spec (.of R)) ↘ Spec (.of R)) = affineProjection (R := R) (M := M) := by
  rw [modelFrame,Iso.trans_hom,Category.assoc,Iso.symm_hom,AffineSpace.SpecIso_inv_over]
  change Spec.map (CommRingCat.ofHom (equivMvPolynomial b).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom MvPolynomial.C) = _
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun f : R →+* SymmetricAlgebra R M ↦ Spec.map (CommRingCat.ofHom f))
    (RingHom.ext (equivMvPolynomial b).symm.commutes)

theorem framedAffine_cartesian (φ : R →+* S) (b : Module.Basis J R M) (c : Module.Basis J S N) :
    IsPullback (Spec.map (CommRingCat.ofHom (framedGraded φ b c).toRingHom))
      (affineProjection (R := S) (M := N)) (affineProjection (R := R) (M := M))
      (Spec.map (CommRingCat.ofHom φ)) := by
  apply (AffineSpace.isPullback_map (n := J) (Spec.map (CommRingCat.ofHom φ))).of_iso'
    (modelFrame c) (modelFrame b) (.refl _) (.refl _)
  · simp only [modelFrame,Iso.trans_hom,Iso.symm_hom,AffineSpace.map_SpecMap,Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← Category.assoc,← Category.assoc]
    apply congrArg (fun f ↦ f ≫ (AffineSpace.SpecIso J (.of R)).inv)
    change Spec.map (CommRingCat.ofHom (equivMvPolynomial c).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map φ)) =
      Spec.map (CommRingCat.ofHom (framedGraded φ b c).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (equivMvPolynomial b).symm.toRingHom)
    rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    apply congrArg (fun f : MvPolynomial J R →+* SymmetricAlgebra S N ↦ Spec.map (CommRingCat.ofHom f))
    apply RingHom.ext
    intro p
    exact congrArg (fun q ↦ (equivMvPolynomial c).symm (MvPolynomial.map φ q))
      ((equivMvPolynomial b).apply_symm_apply p).symm
  · simpa using modelFrame_over c
  · simpa using modelFrame_over b
  · simp

variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ)

/-- The full affine transition algebra is determined by restrictions of
sections, including changes between two different trivializations. -/
def chartFunctor (he : HasLocalFrames E d) : (frameCover E d he).I₀ ⥤ Scheme.{u} where
  obj U := affineModel (sectionRing E d U) (sectionModule E d U)
  map f := Spec.map (CommRingCat.ofHom (chartGraded E d (leOfHom f)).toRingHom)
  map_id U := by
    change Spec.map (CommRingCat.ofHom (chartGraded E d (le_refl U)).toRingHom) = _
    rw [chart_id]
    change Spec.map (𝟙 _) = _
    exact Scheme.Spec.map_id _
  map_comp f g := by
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun l ↦ Spec.map (CommRingCat.ofHom l))
      (congrArg GradedRingHom.toRingHom (chart_comp E d (leOfHom f) (leOfHom g)))

abbrev chartProjection (U : FramedAffine E d) :=
  affineProjection (R := sectionRing E d U) (M := sectionModule E d U) ≫ U.val.property.isoSpec.inv

theorem chartCartesian (he : HasLocalFrames E d) {U V : FramedAffine E d} (h : U ≤ V) :
    IsPullback ((chartFunctor E d he).map (homOfLE h)) (chartProjection E d U)
      (chartProjection E d V) (X.homOfLE (show U.val.val ≤ V.val.val from h)) := by
  have H := framedAffine_cartesian (scalarRes E d h) (localBasis E d (le_refl V)) (localBasis E d h)
  rw [← chart_eq_framed E d h] at H
  apply H.of_iso (.refl _) (.refl _) U.val.property.isoSpec.symm V.val.property.isoSpec.symm
  · simp; rfl
  · simp
  · simp
  · exact specMap_affineRestriction (show U.val ≤ V.val from h)

/-- The abelian cone gluing, with every change of affine basis Cartesian. -/
def gluing (he : HasLocalFrames E d) : Scheme.Cover.RelativeGluingData (frameCover E d he) where
  functor := chartFunctor E d he
  natTrans := { app U := chartProjection E d U
                naturality := fun {_ _} f ↦ (chartCartesian E d he (leOfHom f)).w }
  equifibered := by intro U V f; exact chartCartesian E d he (leOfHom f)

/-- The geometric vector bundle associated to the module sheaf, with the
contravariant convention V(E) = Spec Sym(E). -/
abbrev total (he : HasLocalFrames E d) := (gluing E d he).glued

def projection (he : HasLocalFrames E d) : total E d he ⟶ X := (gluing E d he).toBase

theorem affineChart_isPullback (he : HasLocalFrames E d) (U : FramedAffine E d) :
    IsPullback (chartProjection E d U) ((gluing E d he).cover.f U) U.val.val.ι (projection E d he) :=
  (gluing E d he).isPullback_natTrans_ι_toBase U

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace

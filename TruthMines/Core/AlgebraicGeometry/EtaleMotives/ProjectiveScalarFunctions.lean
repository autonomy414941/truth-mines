/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineProjectivization

/-! # Scalar functions on a projective spectrum

The structure morphism sends a degree-zero element to its actual regular
homogeneous fraction with denominator one, at every homogeneous prime. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist
universe u
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : ℕ → σ) [GradedRing G]

theorem oneChart_toSpecZero : (Proj.basicOpen G 1).ι ≫ Proj.toSpecZero G =
    Proj.basicOpenToSpec G 1 ≫ Spec.map (CommRingCat.ofHom (fromZeroRingHom G _)) := by
  let D := Proj.basicOpen G 1
  let e := Scheme.isoOfEq (Proj G) (Proj.basicOpen_one G)
  have h : D.ι ≫ (Scheme.topIso _).inv ≫ e.inv = 𝟙 (D : Scheme.{u}) :=
    (cancel_mono D.ι).mp (by simp [D,e])
  change D.ι ≫ (Scheme.topIso _).inv ≫ e.inv ≫ _ ≫ _ = _
  simpa only [Category.assoc,Category.id_comp] using congrArg
    (fun q : (D : Scheme.{u}) ⟶ D.toScheme ↦ q ≫ Proj.basicOpenToSpec G 1 ≫
      Spec.map (CommRingCat.ofHom (fromZeroRingHom G _))) h

/-- The section induced by the structure morphism is the expected scalar at
every point, including on a nonreduced base. -/
theorem toSpecZero_value (r : G 0) (x : ProjectiveSpectrum G) :
    ((((Proj.toSpecZero G).appTop ((Scheme.ΓSpecIso _).inv r)).val ⟨x,trivial⟩).val) =
      algebraMap A (fiber G x) r.val := by
  let D := Proj.basicOpen G 1
  have hx : x ∈ D := by rw [show D = ⊤ from Proj.basicOpen_one G]; trivial
  let y : D := ⟨x,hx⟩
  have hg := congrArg (fun g : (D : Scheme.{u}) ⟶ Spec (.of (G 0)) ↦
    (Scheme.ΓSpecIso _).inv ≫ g.appTop) (oneChart_toSpecZero G)
  simp only [Scheme.Hom.comp_appTop,← Category.assoc,← Scheme.ΓSpecIso_inv_naturality] at hg
  rw [show (Proj.basicOpenToSpec G 1).appTop = _ from Proj.basicOpenToSpec_app_top G 1] at hg
  simp only [Category.assoc,Iso.inv_hom_id_assoc] at hg
  have hv := congrArg (fun m : CommRingCat.of (G 0) ⟶ Γ(D.toScheme,⊤) ↦
    (D.topIso.hom (m r)).val y) hg
  change ((Proj.toSpecZero G).appTop ((Scheme.ΓSpecIso _).inv r)).val ⟨x,trivial⟩ = _ at hv
  rw [hv]
  change (((ProjectiveSpectrum.Proj.awayToSection G 1).hom (fromZeroRingHom G _ r)).val y).val = _
  erw [ProjectiveSpectrum.Proj.awayToSection_apply]
  change IsLocalization.map _ (RingHom.id A) _ (Localization.mk r.val 1) = _
  rw [Localization.mk_one_eq_algebraMap,IsLocalization.map_eq]
  rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open TruthMines.Core.Algebra.SymmetricGrading
universe v
variable {R M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

theorem affineProjection_value (r : R) (x : affineProjectivization R M) :
    (((affineProjection (R := R) (M := M)).appTop ((Scheme.ΓSpecIso _).inv r)).val ⟨x,trivial⟩).val =
      algebraMap (SymmetricAlgebra R M) (ProjTwist.fiber (gradedPiece R M) x) (algebraMap R _ r) := by
  have h := congrArg (fun f : CommRingCat.of R ⟶ Γ(Spec (.of (gradedPiece R M 0)),⊤) ↦ f r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (scalarZero (R := R) (M := M))))
  change (((Proj.toSpecZero (gradedPiece R M)).appTop _).val ⟨x,trivial⟩).val = _
  change (Scheme.ΓSpecIso (CommRingCat.of (gradedPiece R M 0))).inv (scalarZero (M := M) r) = _ at h
  exact (congrArg (fun z : Γ(Spec (.of (gradedPiece R M 0)),⊤) ↦
    (((Proj.toSpecZero (gradedPiece R M)).appTop z).val ⟨x,trivial⟩).val) h.symm).trans
    (ProjTwist.toSpecZero_value _ (scalarZero (R := R) (M := M) r) x)

variable {X : Scheme.{v}} (U : X.affineOpens) (V : Type v) [AddCommGroup V] [Module Γ(X,U.val) V]

theorem chartProjection_value (g : affineProjectivization Γ(X,U.val) V ⟶ X)
    (hg : g = affineProjection (R := Γ(X,U.val)) (M := V) ≫ U.property.fromSpec)
    (r : Γ(X,U.val)) (x : affineProjectivization Γ(X,U.val) V) (hx : g x ∈ U.val) :
    ((g.app U.val r).val ⟨x,hx⟩).val =
    algebraMap (SymmetricAlgebra Γ(X,U.val) V) (ProjTwist.fiber (gradedPiece Γ(X,U.val) V) x) (algebraMap Γ(X,U.val) _ r) := by
  subst g
  let p := affineProjection (R := Γ(X,U.val)) (M := V)
  let k := U.property.fromSpec
  let i := (homOfLE (show k ⁻¹ᵁ U.val ≤ ⊤ from le_top)).op
  have h : k.app U.val = (Scheme.ΓSpecIso _).inv ≫ (Spec Γ(X,U.val)).presheaf.map i := U.property.fromSpec_app_self
  have h' := p.naturality i
  rw [Scheme.Hom.comp_app]
  change ((p.app (k ⁻¹ᵁ U.val) (k.app U.val r)).val _).val = _
  rw [h]
  have hh := congrArg (fun f : Γ(Spec Γ(X,U.val),⊤) ⟶ Γ(affineProjectivization Γ(X,U.val) V,p ⁻¹ᵁ (k ⁻¹ᵁ U.val)) ↦
    f ((Scheme.ΓSpecIso _).inv r)) h'
  change p.app (k ⁻¹ᵁ U.val) ((Spec Γ(X,U.val)).presheaf.map i ((Scheme.ΓSpecIso _).inv r)) = _ at hh
  rw [CommRingCat.comp_apply,hh]
  exact affineProjection_value r x

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CenterFamily
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GlobalNormalCone
public import Mathlib.RingTheory.PolynomialAlgebra

/-! # The centre times the line, with its genuine affine charts -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

abbrev polynomialScheme (R : Type u) [CommRing R] := Spec (CommRingCat.of (Polynomial R))

def polynomialProjection (R : Type u) [CommRing R] : polynomialScheme R ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C (R := R)))

def polynomialTransition (f : R →+* S) : polynomialScheme S ⟶ polynomialScheme R :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f))

theorem polynomialCartesian (f : R →+* S) :
    IsPullback (polynomialProjection S) (polynomialTransition f)
      (Spec.map (CommRingCat.ofHom f)) (polynomialProjection R) := by
  let _ := f.toAlgebra
  let e := (polyEquivTensor' R S).symm
  let i := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso R S (Polynomial R)).symm
  have fst : i.hom ≫ pullback.fst _ _ = polynomialProjection S := by
    change (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
      (pullbackSpecIso R S (Polynomial R)).inv) ≫ pullback.fst _ _ = _
    rw [Category.assoc,pullbackSpecIso_inv_fst,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ e.commutes a)
  have snd : i.hom ≫ pullback.snd _ _ = polynomialTransition f := by
    change (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
      (pullbackSpecIso R S (Polynomial R)).inv) ≫ pullback.snd _ _ = _
    rw [Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp]
    apply congrArg Spec.map
    refine CommRingCat.hom_ext (RingHom.ext fun p ↦ ?_)
    change (polyEquivTensor' R S).symm ((1:S) ⊗ₜ[R] p) = p.map f
    change (polyEquivTensor R S).symm ((1:S) ⊗ₜ[R] p) = p.map f
    rw [polyEquivTensor_symm_apply_tmul_eq_smul,one_smul]; rfl
  refine IsPullback.of_iso_pullback ⟨?_⟩ i fst snd
  simp only [polynomialProjection,polynomialTransition,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦ (Polynomial.map_C (a := a) f).symm)

abbrev centerChart (I : Ideal R) := polynomialScheme (R ⧸ I)

def centerInclusion (I : Ideal R) : centerChart I ⟶ deformationScheme I :=
  Spec.map (CommRingCat.ofHom (centerPolynomial I))

instance (I : Ideal R) : IsClosedImmersion (centerInclusion I) :=
  IsClosedImmersion.spec_of_surjective _ (centerPolynomial_surjective I)

def centerTransition (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) :
    centerChart J ⟶ centerChart I := polynomialTransition (centerMap f I J h)

@[reassoc] theorem centerTransition_inclusion (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map f ≤ J) : centerTransition f I J h ≫ centerInclusion I =
      centerInclusion J ≫ morphism f I J h := by
  simp only [centerTransition,polynomialTransition,centerInclusion,morphism,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun z ↦ (centerPolynomial_natural f I J h z).symm)

variable {X : Scheme.{u}} (I : X.IdealSheafData)

def quotientRestriction {U V : X.affineOpens} (h : U ≤ V) :
    I.glueDataObj U ⟶ I.glueDataObj V :=
  Spec.map (CommRingCat.ofHom (centerMap (affineRestriction h).hom _ _ (I.map_ideal h).le))

@[reassoc] theorem quotientRestriction_chart {U V : X.affineOpens} (h : U ≤ V) :
    quotientRestriction I h ≫ I.glueDataObjι V = I.glueDataObjι U ≫ X.homOfLE h := by
  change _ ≫ Spec.map _ ≫ V.2.isoSpec.inv = (Spec.map _ ≫ U.2.isoSpec.inv) ≫ _
  rw [Category.assoc,← chart_base_naturality h]
  rw [← Category.assoc,← Category.assoc]
  apply congrArg (fun m ↦ m ≫ V.2.isoSpec.inv)
  simp only [quotientRestriction,← Spec.map_comp]
  rfl

@[reassoc] theorem quotientRestriction_cover {U V : X.affineOpens} (h : U ≤ V) :
    quotientRestriction I h ≫ I.subschemeCover.f V = I.subschemeCover.f U := by
  apply (cancel_mono I.subschemeι).mp
  simp only [Category.assoc,I.subschemeCover_map_subschemeι,quotientRestriction_chart_assoc]
  simp

/-- This square remembers the nonreduced scheme structure on the closed centre. -/
theorem closedCenterCartesian (U : X.affineOpens) :
    IsPullback (I.glueDataObjι U) (I.subschemeCover.f U) U.1.ι I.subschemeι := by
  apply IsOpenImmersion.isPullback
  · exact I.subschemeCover_map_subschemeι U
  · simp

theorem quotientRestrictionCartesian {U V : X.affineOpens} (h : U ≤ V) :
    IsPullback (I.glueDataObjι U) (quotientRestriction I h) (X.homOfLE h) (I.glueDataObjι V) := by
  apply IsPullback.of_bot (t := closedCenterCartesian I V)
  · rw [quotientRestriction_cover,Scheme.homOfLE_ι]
    exact closedCenterCartesian I U
  · exact (quotientRestriction_chart I h).symm

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

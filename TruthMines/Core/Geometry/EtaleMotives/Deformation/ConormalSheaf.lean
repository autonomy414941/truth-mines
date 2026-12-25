/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Adjunction.Unique
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahJetExact
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahConormalKernel
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.PulledNormalBundle

/-! # The intrinsic conormal sheaf of a closed immersion

The ambient ideal is the kernel of the actual map of structure sheaves. Its
pullback to the closed subscheme is computed, on an affine spectrum, as the
quasicoherent sheaf of the ordinary conormal module I/I². No finite generation
or regularity is needed for this affine comparison. -/

open CategoryTheory AlgebraicGeometry Limits Opposite
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
abbrev ambientIdealModule : X.Modules := kernel (ambientToStructure I.subschemeι)
abbrev conormalModule : I.subscheme.Modules := (Scheme.Modules.pullback I.subschemeι).obj (ambientIdealModule I)

/-- Sections of the ambient ideal module on affine opens recover the *same* ideal
used to construct both original and normal cone charts. -/
def idealModuleOnAffine (U : X.affineOpens) :
    (sectionEval X U.val).obj (ambientIdealModule I) ≅ ModuleCat.of Γ(X,U.val) (I.ideal U) :=
  moduleKernelSections (ambientToStructure I.subschemeι) U.val ≪≫
  (LinearEquiv.ofEq _ _ (show ((sectionEval X U.val).map (ambientToStructure I.subschemeι)).hom.ker =
    (I.ideal U : Submodule Γ(X,U.val) Γ(X,U.val)) from by
    change (RingHom.ker (I.subschemeι.app U.val).hom : Ideal Γ(X,U.val)) = I.ideal U
    exact I.ker_subschemeι_app U)).toModuleIso

@[reassoc] theorem idealModuleOnAffine_ι (U : X.affineOpens) :
    (idealModuleOnAffine I U).hom ≫ ModuleCat.ofHom (I.ideal U).subtype =
      (sectionEval X U.val).map (kernel.ι (ambientToStructure I.subschemeι)) := by
  exact moduleKernelSections_ι _ _


variable {R : CommRingCat.{u}} (J : (Spec R).IdealSheafData)

abbrev affineIdeal : Ideal R :=
  (J.ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso R).inv.hom

theorem affineIdeal_map (U : (Spec R).affineOpens) :
    (affineIdeal J).map (algebraMap R Γ(Spec R,U.val)) = J.ideal U := by
  have hx : (affineIdeal J).map (Scheme.ΓSpecIso R).inv.hom = J.ideal ⟨⊤,isAffineOpen_top _⟩ :=
    Ideal.map_comap_of_surjective _ (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.surjective _
  rw [←J.map_ideal (U:=U) (V:=⟨⊤,isAffineOpen_top _⟩) (show U.val ≤ ⊤ from le_top),←hx,Ideal.map_map]
  rfl

def idealModuleOverRing (U : (Spec R).affineOpens) :
    (modulesSpecToSheaf.obj (ambientIdealModule J)).obj.obj (op U.val) ≅
      ModuleCat.of R ((affineIdeal J).map (algebraMap R Γ(Spec R,U.val))) :=
by
  let A := (modulesSpecToSheaf.obj (ambientIdealModule J)).obj.obj (op U.val)
  let B := (affineIdeal J).map (algebraMap R Γ(Spec R,U.val))
  let e := (idealModuleOnAffine J U).toLinearEquiv.trans (LinearEquiv.ofEq _ _ (affineIdeal_map J U).symm)
  let q : A →ₗ[R] B :=
    { toFun := fun m ↦ e m
      map_add' := fun m n ↦ e.map_add m n
      map_smul' := fun r m ↦ by
        have hs := IsScalarTower.algebraMap_smul Γ(Spec R,U.val) r
          (show Γ(ambientIdealModule J,U.val) from m)
        have ht := IsScalarTower.algebraMap_smul Γ(Spec R,U.val) r (e m)
        exact (congrArg (fun z ↦ e z) hs.symm).trans ((e.map_smul _ _).trans ht) }
  exact (LinearEquiv.ofBijective q e.bijective).toModuleIso

theorem idealModuleOverRing_val (U : (Spec R).affineOpens)
    (m : (modulesSpecToSheaf.obj (ambientIdealModule J)).obj.obj (op U.val)) :
    ((idealModuleOverRing J U).hom m).val =
      ((sectionEval (Spec R) U.val).map (kernel.ι (ambientToStructure J.subschemeι))) m :=
by
  change ((idealModuleOnAffine J U).hom m).val = _
  exact congr($(idealModuleOnAffine_ι J U).hom m)

def globalIdealSections :
    ModuleCat.of R (affineIdeal J) ≅ (modulesSpecToSheaf.obj (ambientIdealModule J)).obj.obj (op ⊤) := by
  let q := Algebra.idealMap Γ(Spec R,⊤) (affineIdeal J)
  have e : Function.Bijective (algebraMap R Γ(Spec R,⊤)) :=
    (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.bijective
  have hq : Function.Bijective q := by
    refine ⟨fun a b h ↦ Subtype.ext (e.1 (congrArg Subtype.val h)),fun b ↦ ?_⟩
    obtain ⟨a,ha,hb⟩ := (Ideal.mem_map_iff_of_surjective _ e.2).mp b.property
    exact ⟨⟨a,ha⟩,Subtype.ext hb⟩
  exact (LinearEquiv.ofBijective q hq).toModuleIso ≪≫
    (idealModuleOverRing J ⟨⊤,isAffineOpen_top _⟩).symm

@[reassoc] theorem globalIdealSections_over :
    (globalIdealSections J).hom ≫ (idealModuleOverRing J ⟨⊤,isAffineOpen_top _⟩).hom =
      ModuleCat.ofHom (Algebra.idealMap Γ(Spec R,⊤) (affineIdeal J)) := by
  simp [globalIdealSections]
  rfl

theorem idealModuleOnAffine_restriction (U : (Spec R).affineOpens) :
    (globalIdealSections J).hom ≫
      (modulesSpecToSheaf.obj (ambientIdealModule J)).obj.map U.val.leTop.op ≫
      (idealModuleOverRing J U).hom =
        ModuleCat.ofHom (Algebra.idealMap Γ(Spec R,U.val) (affineIdeal J)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  change ((idealModuleOverRing J U).hom _).val = _
  rw [idealModuleOverRing_val]
  let i := kernel.ι (ambientToStructure J.subschemeι)
  change i.val.app (op U.val)
    ((ambientIdealModule J).val.map U.val.leTop.op ((globalIdealSections J).hom a)) = _
  rw [PresheafOfModules.naturality_apply]
  have ht : (i.val.app (op ⊤)) ((globalIdealSections J).hom a) =
      algebraMap R Γ(Spec R,⊤) a.val := by
    exact (idealModuleOverRing_val J ⟨⊤,isAffineOpen_top _⟩ ((globalIdealSections J).hom a)).symm.trans
      (congrArg Subtype.val (congr($(globalIdealSections_over J).hom a)))
  rw [ht]
  rfl

theorem idealModule_isLocalizing :
    IsLocalizing (modulesSpecToSheaf.obj (ambientIdealModule J)) := by
  intro f
  let U : (Spec R).affineOpens := ⟨PrimeSpectrum.basicOpen f,IsAffineOpen.Spec_basicOpen f⟩
  let g := (modulesSpecToSheaf.obj (ambientIdealModule J)).obj.map U.val.leTop.op
  let a := (globalIdealSections J).hom
  let b := (idealModuleOverRing J U).hom
  have ha : Function.Bijective a.hom := (globalIdealSections J).toLinearEquiv.bijective
  have hb : Function.Bijective b.hom := (idealModuleOverRing J U).toLinearEquiv.bijective
  change IsLocalizedModule (Submonoid.powers f) g.hom
  rw [← IsLocalizedModule.comp_iff_of_bijective_left _ b.hom hb,
    ← IsLocalizedModule.comp_iff_of_bijective_right _ a.hom ha]
  change IsLocalizedModule (Submonoid.powers f) (a ≫ g ≫ b).hom
  rw [show a ≫ g ≫ b = _ from idealModuleOnAffine_restriction J U]
  exact Algebra.idealMap_isLocalizedModule (M := Submonoid.powers f) (S := Γ(Spec R,PrimeSpectrum.basicOpen f)) (affineIdeal J)

instance idealModule_quasicoherent : (ambientIdealModule J).IsQuasicoherent :=
  (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
    ((isIso_fromTildeΓ_iff_isLocalizing _).mpr (idealModule_isLocalizing J))

def idealModuleTilde :
    tilde (ModuleCat.of R (affineIdeal J)) ≅ ambientIdealModule J :=
  (tilde.functor R).mapIso (globalIdealSections J) ≪≫ asIso (ambientIdealModule J).fromTildeΓ
section Scalars
variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Ordinary affine global sections commute with the direct image at a map of rings. -/
def affinePushΓ : Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
    moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
      (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op ⊤)) ≪≫
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp; rfl)

/-- Pullback of the associated quasicoherent sheaf is the sheaf associated to
the honest scalar extension, for all modules and all ring maps. -/
def tildePullbackBaseChange : tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
    ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  Adjunction.leftAdjointUniq
    (((tilde.adjunction (R := R)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight (affinePushΓ φ))
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S)))
end Scalars
open scoped TensorProduct

/-- The structural quotient kills I exactly; scalar extension of the literal
ideal module along it is the native conormal module over the quotient. -/
def affineConormalTensor {A : Type u} [CommRing A] (K : Ideal A) :
    ((A ⧸ K) ⊗[A] K) ≃ₗ[A ⧸ K] K.Cotangent := by
  let e := TensorProduct.quotTensorEquivQuotSMul K K
  let q : ((A ⧸ K) ⊗[A] K) →ₗ[A ⧸ K] K.Cotangent :=
    { toFun := fun x ↦ e x
      map_add' := e.map_add
      map_smul' := fun r x ↦ by
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
        exact (congrArg e (IsScalarTower.algebraMap_smul (A ⧸ K) a x)).trans
          ((e.map_smul a x).trans (IsScalarTower.algebraMap_smul (A ⧸ K) a (e x)).symm) }
  exact LinearEquiv.ofBijective q e.bijective

/-- In the actual affine chart of the closed subscheme the conormal is the
sheaf associated with I/I², not a choice of coordinates or a bundle assumption. -/
def affineConormalSheafIso (J : (Spec R).IdealSheafData) :
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (affineIdeal J))))).obj
        (ambientIdealModule J) ≅
    tilde (ModuleCat.of (R ⧸ affineIdeal J) (affineIdeal J).Cotangent) :=
  let φ : R ⟶ CommRingCat.of (R ⧸ affineIdeal J) := CommRingCat.ofHom (Ideal.Quotient.mk (affineIdeal J))
  (Scheme.Modules.pullback (Spec.map φ)).mapIso (idealModuleTilde J).symm ≪≫
  (tildePullbackBaseChange φ).app (ModuleCat.of R (affineIdeal J)) ≪≫
  (tilde.functor _).mapIso (affineConormalTensor (affineIdeal J)).toModuleIso

abbrev affineCenterProjection (J : (Spec R).IdealSheafData) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (affineIdeal J)))

theorem affineCenterProjection_ker (J : (Spec R).IdealSheafData) :
    (affineCenterProjection J).ker = J := by
  let φ : R ⟶ CommRingCat.of (R ⧸ affineIdeal J) := CommRingCat.ofHom (Ideal.Quotient.mk (affineIdeal J))
  apply Scheme.IdealSheafData.ext_of_isAffine
  ext b
  obtain ⟨a,rfl⟩ := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.surjective b
  rw [Scheme.Hom.ker_apply]
  change (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv a) = 0 ↔ a ∈ affineIdeal J
  have he : (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ affineIdeal J))).inv (φ a) =
        (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv a) :=
    congr($(Scheme.ΓSpecIso_inv_naturality φ).hom a)
  let e := (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ affineIdeal J))).symm.commRingCatIsoToRingEquiv
  exact (Iff.of_eq (congrArg (fun x ↦ x = 0) he.symm)).trans
    ((map_eq_zero_iff e e.injective).trans Ideal.Quotient.eq_zero_iff_mem)

private theorem imageCenter_of_eq {A B : Scheme.{u}} (f : A ⟶ B)
    [IsClosedImmersion f] (K : B.IdealSheafData) (h : f.ker = K) :
    (asIso f.toImage ≪≫ eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ K.subschemeι = f := by
  subst K
  simp

def affineCenterIso (J : (Spec R).IdealSheafData) :
    Spec (CommRingCat.of (R ⧸ affineIdeal J)) ≅ J.subscheme :=
  asIso (affineCenterProjection J).toImage ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.subscheme (affineCenterProjection_ker J))

@[reassoc] theorem affineCenterIso_over (J : (Spec R).IdealSheafData) :
    (affineCenterIso J).hom ≫ J.subschemeι = affineCenterProjection J :=
  imageCenter_of_eq (affineCenterProjection J) J (affineCenterProjection_ker J)

/-- The comparison takes place on the actual closed subscheme, through its
canonical affine model; it is not merely a module over an abstract ring. -/
def affineIntrinsicConormal (J : (Spec R).IdealSheafData) :
    (Scheme.Modules.pullback (affineCenterIso J).hom).obj (conormalModule J) ≅
      tilde (ModuleCat.of (R ⧸ affineIdeal J) (affineIdeal J).Cotangent) :=
  (Scheme.Modules.pullbackComp (affineCenterIso J).hom J.subschemeι).app (ambientIdealModule J) ≪≫
    (Scheme.Modules.pullbackCongr (affineCenterIso_over J)).app (ambientIdealModule J) ≪≫
    affineConormalSheafIso J

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

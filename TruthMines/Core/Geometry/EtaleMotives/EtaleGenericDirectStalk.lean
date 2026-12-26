/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.EtaleGenericRingStalk
public import TruthMines.Core.Geometry.EtaleMotives.EtaleClosedImmersionEquivalence
public import TruthMines.Core.Geometry.EtaleMotives.FiniteAffineNeighborhoods
public import TruthMines.Core.CategoryTheory.DerivedExactPostcomposition

/-!
# Generic points and direct-image stalks on the étale site

At a geometric point over the generic point of an integral scheme,
actual base change of pointed étale neighborhoods to its function field
is initial. The proof uses the genuine affine pointed-ring colimit and
finite-presentation descent, not an assumption on the stalk functor.
This identifies the adjunction unit at the generic point and annihilates
the generic stalks of all positive higher direct images.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Limits Opposite
open GrothendieckTopology TopologicalSpace IsLocalRing
open scoped nonZeroDivisors
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.Geometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.Geometry.EtaleMotives.AffineEtalePointColimit
open TruthMines.Core.Geometry.EtaleMotives.CurveGeometricGerm
open TruthMines.Core.Geometry.EtaleMotives.CurveGenericStalk

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000

namespace TruthMines.Core.Geometry.EtaleMotives.EtaleGenericDirectStalk

universe u

section Affine
variable {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsIntegral X]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (f : Y ⟶ X)
  (hs : underlyingPoint s = genericPoint X)
  (hf : letI := f.appTop.hom.toAlgebra; IsFractionRing Γ(X,⊤) Γ(Y,⊤))

include hs hf in
private theorem limitRingFieldAndResidue :
    ∃ h : IsField (limitRing s f),
      letI : Field (limitRing s f) := h.toField
      IsSepClosed (ResidueField (limitRing s f)) := by
  let A := Γ(X,⊤)
  let B := Γ(Y,⊤)
  let R := germRing s
  let L := limitRing s f
  have hR : IsField R := geometricGermField s (by
    change IsField (X.presheaf.stalk (underlyingPoint s))
    rw [hs]
    change IsField X.functionField
    exact Field.toIsField _)
  letI : Field R := hR.toField
  letI : Algebra A B := f.appTop.hom.toAlgebra
  letI : Algebra A R := (globalBase s).hom.toAlgebra
  letI : Algebra R L := (baseToLimit s f).hom.toAlgebra
  letI : Algebra B L := (limitBase s f).hom.toAlgebra
  letI : Algebra A L := ((globalBase s ≫ baseToLimit s f).hom).toAlgebra
  letI : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (pushout.condition (f:=globalBase s) (g:=f.appTop)))
  letI : IsFractionRing A B := hf
  have hp : Algebra.IsPushout A R B L := CommRingCat.isPushout_iff_isPushout.mp
    (IsPushout.of_hasPushout (globalBase s) f.appTop)
  let M : Submonoid R := Algebra.algebraMapSubmonoid R A⁰
  letI : IsLocalization M L := (Algebra.isLocalization_iff_isPushout A⁰ B).mpr hp
  have hM : M ≤ IsUnit.submonoid R := by
    rintro _ ⟨a,ha,rfl⟩
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (affineGlobalBase_injective s)).2 (mem_nonZeroDivisors_iff_ne_zero.mp ha))
  letI : IsLocalization M R := IsLocalization.of_le_isUnit hM
  let e := IsLocalization.algEquiv M L R
  let hL : IsField L := e.toRingEquiv.toMulEquiv.isField hR
  letI : Field L := hL.toField
  exact ⟨hL,TruthMines.Core.NumberTheory.Transcendence.isSepClosed_transfer
    (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv)⟩

include hs hf in
private theorem affineGenericLift {W : Scheme.{u}} [IsAffine W]
    (g : W ⟶ Y) [Etale g] (z : Lift s f) (w : Spec (.of Ω) ⟶ W)
    (hw : w ≫ g = z.left) :
    ∃ (P : (affinePointed s)ᵒᵖ) (m : Spec (stageRing s f P) ⟶ W),
      m ≫ g = stageSchemeMap s f P ∧
      Spec.map (pointToLimit s f z) ≫ Spec.map (stageMapToLimit s f P) ≫ m = w := by
  obtain ⟨hL,hres⟩ := limitRingFieldAndResidue s f hs hf
  let L := limitRing s f
  letI : Field L := hL.toField
  letI : IsSepClosed (ResidueField L) := hres
  letI : HenselianLocalRing L := Field.henselian L
  let k := (pointToLimit s f z).hom
  letI : IsLocalHom k := ⟨fun a ha => isUnit_iff_ne_zero.mpr (by
    intro hz
    rw [hz,map_zero] at ha
    exact not_isUnit_zero ha)⟩
  have hq : Spec.map (pointToLimit s f z) ≫ limitSchemeMap s f = z.left := by
    rw [specMap_affineMap,pointToLimit_Y,affineMap_affineRingMap]
  obtain ⟨l,hl,hr⟩ := localPointLift (C:=L) (limitSchemeMap s f) k g w (hw.trans hq.symm)
  let b := affineRingMap l
  have hb : g.appTop ≫ b = limitBase s f := by
    calc
      _ = affineRingMap (l ≫ g) := (Scheme.Hom.comp_appTop_assoc _ _ _).symm
      _ = affineRingMap (limitSchemeMap s f) := congrArg affineRingMap hl
      _ = _ := affineRingMap_affineMap (limitBase s f)
  have hfp : g.appTop.hom.FinitePresentation :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp
      ((HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp
        (show Etale g from inferInstance))).2.2
  obtain ⟨P,b',hb',hfac⟩ := stageFactorization s f g.appTop hfp b hb
  have hfac' : b = b' ≫ stageMapToLimit s f P := hfac
  refine ⟨P,affineMap (Z:=W) b',?_,?_⟩
  · exact (affineMap_comp b' g).trans (congrArg (affineMap (Z:=Y)) hb')
  · rw [specMap_affineMap_chain,← hfac',← specMap_affineMap,affineMap_affineRingMap]
    exact hr
end Affine

variable {X : Scheme.{u}} [IsIntegral X]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (z : Spec (.of Ω) ⟶ ChowPush.genericSpec X)

/-- Each actual pointed étale neighborhood over the function field
admits an arrow from a base-changed pointed neighborhood of the
original scheme. -/
theorem genericPointedBase_nonempty_hom
    (V : (Scheme.pointSmallEtale z).fiber.Elements) :
    ∃ W : (Scheme.pointSmallEtale (z ≫ ChowPush.genericMap X)).fiber.Elements,
      Nonempty ((pointedBase (ChowPush.genericMap X) z).obj W ⟶ V) := by
  let j := ChowPush.genericMap X
  let x := genericPoint X
  obtain ⟨U',hU,hx,-⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) by trivial)
  let U : X.Opens := U'
  letI : Nonempty U := ⟨⟨x,hx⟩⟩
  letI : IsAffine U.toScheme := hU
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let f := ηU U
  let s := z ≫ f
  have hf : f ≫ U.ι = j := genericInclusion_fac U
  have hs : underlyingPoint s = genericPoint U.toScheme := by
    apply U.ι.isOpenEmbedding.injective
    rw [genericPoint_eq_of_isOpenImmersion U.ι]
    change U.ι (s (closedPoint Ω)) = x
    rw [← Scheme.Hom.comp_apply,Category.assoc,hf,Scheme.Hom.comp_apply]
    letI : Subsingleton (ChowPush.genericSpec X) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
    exact (congrArg j (Subsingleton.elim _ (genericPoint (ChowPush.genericSpec X)))).trans
      ChowPush.genericMap_generic
  let y : Spec (.of Ω) ⟶ V.obj.left := V.val.left
  obtain ⟨R,a,ha,hy,-⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := y default) (U := ⊤) (by simp)
  letI : IsOpenImmersion a := ha
  letI : Etale V.obj.hom := V.obj.prop
  have hy' : Set.range y ⊆ Set.range a := by
    rintro _ ⟨q,rfl⟩
    rwa [Subsingleton.elim q (default : Spec (.of Ω))]
  let w := IsOpenImmersion.lift a y hy'
  have hw : w ≫ (a ≫ V.obj.hom) = z := by
    rw [← Category.assoc,IsOpenImmersion.lift_fac]
    exact Over.w V.val
  let z' : Lift s f := Over.homMk z rfl
  obtain ⟨P,m,hm,he⟩ := affineGenericLift s f hs (genericInOpen_fraction U hU)
    (a ≫ V.obj.hom) z' w hw
  let W₀ := stageScheme s P
  let W := Scheme.Etale.mk (W₀.hom ≫ U.ι)
  let t := stagePoint s P
  have ht : t ≫ W.hom = z ≫ j := by
    change t ≫ W₀.hom ≫ U.ι = z ≫ j
    rw [← Category.assoc,show t ≫ W₀.hom = s from Over.w P.unop.val,Category.assoc,hf]
  let Wp := (Scheme.pointSmallEtale (z ≫ j)).fiber.elementsMk W (Over.homMk t ht)
  have hP := stageIsPullback s f P
  have hP' : IsPullback (stageToEtale s f P) (stageSchemeMap s f P) W.hom j := by
    rw [← hf]
    exact IsPullback.of_isLimit (PullbackCone.isLimitOfCompMono W₀.hom f U.ι _ hP.isLimit)
  let E := hP'.isoPullback
  have hEa : (E.inv ≫ m ≫ a) ≫ V.obj.hom = pullback.snd W.hom j := by
    simp only [Category.assoc,hm]
    exact hP'.isoPullback_inv_snd
  let b : (etaleBase j).obj W ⟶ V.obj := MorphismProperty.Over.homMk (E.inv ≫ m ≫ a) hEa
  refine ⟨Wp,⟨⟨b,?_⟩⟩⟩
  apply Over.OverMorphism.ext
  change pullback.lift t z ht ≫ E.inv ≫ m ≫ a = y
  let r := Spec.map (pointToLimit s f z') ≫ Spec.map (stageMapToLimit s f P)
  have hr : r ≫ E.hom = pullback.lift t z ht := by
    apply pullback.hom_ext
    · rw [Category.assoc,hP'.isoPullback_hom_fst,pullback.lift_fst]
      exact pointToLimit_stageBase s f z' P
    · rw [Category.assoc,hP'.isoPullback_hom_snd,pullback.lift_snd]
      exact pointToLimit_stage s f z' P
  rw [← hr,Category.assoc,E.hom_inv_id_assoc]
  rw [← Category.assoc,show r ≫ m = w from he]
  exact IsOpenImmersion.lift_fac _ _ _

/-- The ordinary generic inclusion has initial actual pointed étale
base change. -/
theorem genericPointedBase_initial :
    (pointedBase (ChowPush.genericMap X) z).Initial :=
  pointedBase_initial_of_nonempty_hom _ z (genericPointedBase_nonempty_hom z)

variable (X) in
theorem geometricGenericLift (s : Spec (.of Ω) ⟶ X)
    (hs : underlyingPoint s = genericPoint X) :
    ∃ z : Spec (.of Ω) ⟶ ChowPush.genericSpec X, z ≫ ChowPush.genericMap X = s := by
  have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X s
  change Spec.map (geometricResidueMap s) ≫ X.fromSpecResidueField (underlyingPoint s) = s at h
  change Spec.map (geometricResidueMap s) ≫
    (Spec.map (X.residue (underlyingPoint s)) ≫ X.fromSpecStalk (underlyingPoint s)) = s at h
  rw [← Spec.map_comp_assoc] at h
  generalize X.residue (underlyingPoint s) ≫ geometricResidueMap s = e at h
  revert e
  rw [hs]
  intro e he
  exact ⟨Spec.map e,he⟩

theorem genericUnitStalk_isIso (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    IsIso ((Scheme.pointSmallEtale (z ≫ ChowPush.genericMap X)).sheafFiber.map
      ((etaleInverseAdjunction (ChowPush.genericMap X) Ab.{u}).unit.app F)) := by
  let j := ChowPush.genericMap X
  letI := genericPointedBase_initial z
  have he := unitStalkIso j Ab.{u} z F
  exact (isIso_comp_right_iff _ ((directStalkIso j Ab.{u} z).hom.app
      ((etaleInverseImage j Ab.{u}).obj F))).1 (he ▸ inferInstance)

open HomologicalComplex TruthMines.Core.CategoryTheory.DerivedExactPostcomposition in
/-- Positive higher direct images from the generic point have zero
geometric stalk over that point, for arbitrary abelian coefficients. -/
theorem higherGenericStalkZero
    (F : Sheaf (ChowPush.genericSpec X).smallEtaleTopology Ab.{u}) (n : ℕ) :
    IsZero ((Scheme.pointSmallEtale (z ≫ ChowPush.genericMap X)).sheafFiber.obj
      (((etaleDirectImage (C:=Ab.{u}) (ChowPush.genericMap X)).rightDerived (n+1)).obj F)) := by
  let j := ChowPush.genericMap X
  letI := genericPointedBase_initial z
  let D := etaleDirectImage (C:=Ab.{u}) j
  let A := (Scheme.pointSmallEtale (z ≫ j)).sheafFiber (A:=Ab.{u})
  let B := (Scheme.pointSmallEtale z).sheafFiber (A:=Ab.{u})
  letI : D.Additive := Functor.additive_of_preserves_binary_products _
  letI : A.Additive := Functor.additive_of_preserves_binary_products _
  letI : B.Additive := Functor.additive_of_preserves_binary_products _
  let e := ((rightDerivedExactPostcompIso D A (n+1)).symm ≪≫
    rightDerivedMapIso (directStalkIso j Ab.{u} z) (n+1)).app F
  let I := injectiveResolution F
  let C := (B.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  have hC : C.ExactAt (n+1) := by
    rw [C.exactAt_iff' n (n+1) (n+2) (by simp) (by simp)]
    exact (I.exact_succ n).map B
  exact (hC.isZero_homology).of_iso (e ≪≫ I.isoRightDerivedObj B (n+1))

end TruthMines.Core.Geometry.EtaleMotives.EtaleGenericDirectStalk

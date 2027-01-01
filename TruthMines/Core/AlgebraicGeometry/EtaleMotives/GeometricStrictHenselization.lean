module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGeometricGerm
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselization
public import Mathlib.AlgebraicGeometry.EffectiveEpi
public import Mathlib.RingTheory.Adjoin.Field
/-!
# Geometric structure stalks are strict henselizations

Stacks, Lemma 59.33.1 (04HX). For every scheme and geometric
point, its actual small étale structure stalk is isomorphic over
the ordinary local ring to the strict henselization. The isomorphism
respects the specified embedding of the separable closure of the
ordinary residue field in the geometric point field.

No noetherian hypothesis is used. We compare the canonical closed
geometric point first using henselian lifts and then show that
an extension of separably closed point fields preserves each genuine
pointed étale fiber and therefore the colimit itself.
-/
@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open GrothendieckTopology TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHenselianLocal
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
variable (x : X) (hs : s (default : Spec (.of Ω)) = x)
section GermUniqueness
open IsLocalRing
variable {S : Type u} [CommRing S] [HenselianLocalRing S]
include hs
private theorem affineRefineOver (V : X.Etale) (v : (Φ s).fiber.obj V) :
    ∃ (U : X.Opens) (hu : x ∈ U) (hU : IsAffineOpen U)
      (W : X.Etale) (g : W ⟶ V) (w : (Φ s).fiber.obj W) (a : W.left ⟶ U),
      IsAffine W.left ∧ a ≫ U.ι = W.hom ∧ (Φ s).fiber.map g w = v := by
  obtain ⟨U,hU,hu,-⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) by trivial)
  have hv : V.hom (v.left (default : Spec (.of Ω))) = x := by
    have h := congrArg (fun f : Spec (.of Ω) ⟶ X => f default) (Over.w v)
    exact h.trans hs
  have hvU : v.left (default : Spec (.of Ω)) ∈ V.hom ⁻¹ᵁ U := by
    change V.hom (v.left (default : Spec (.of Ω))) ∈ U
    rwa [hv]
  obtain ⟨W,hW,hw,hWU⟩ := Opens.isBasis_iff_nbhd.mp V.left.isBasis_affineOpens hvU
  let U' : X.Opens := U
  let W' : V.left.Opens := W
  let l := IsOpenImmersion.lift W'.ι v.left (by
    rintro _ ⟨p,rfl⟩
    have hp : p = (default : Spec (.of Ω)) := @Subsingleton.elim (Spec (.of Ω)) inferInstance p _
    rw [hp,Scheme.Opens.range_ι]
    exact hw)
  let V' := Scheme.Etale.mk (W'.ι ≫ V.hom)
  let g : V' ⟶ V := MorphismProperty.Over.homMk W'.ι rfl
  let w : (Φ s).fiber.obj V' := Over.homMk l (by
    change l ≫ W'.ι ≫ V.hom = s
    rw [← Category.assoc,IsOpenImmersion.lift_fac]; exact Over.w v)
  let a := IsOpenImmersion.lift U'.ι (W'.ι ≫ V.hom) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p,rfl⟩
    exact hWU p.2)
  refine ⟨U',hu,hU,V',g,w,a,hW,IsOpenImmersion.lift_fac _ _ _,?_⟩
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

omit hs in
private theorem affineHom_eq {P Q : Scheme.{u}} [IsAffine Q] {f g : P ⟶ Q} (h : f.appTop = g.appTop) : f = g := by
  apply (cancel_mono Q.toSpecΓ).1
  apply ext_to_Spec
  simp only [Scheme.Γ_map_op,Scheme.Hom.comp_appTop,h]

omit hs in
private theorem etaleMap_residue_unique {V : Scheme.{u}} (f : V ⟶ X) [Etale f]
    (l l' : Spec (.of S) ⟶ V) (hb : l ≫ f = l' ≫ f)
    (hr : closedResidueMap S ≫ l = closedResidueMap S ≫ l') : l = l' := by
  let q : Spec (.of S) ⟶ X := l ≫ f
  let p := pullback.fst q f
  have hq : 𝟙 (Spec (.of S)) ≫ q = l ≫ f := Category.id_comp _
  have hq' : 𝟙 (Spec (.of S)) ≫ q = l' ≫ f := hq.trans hb
  let k := pullback.lift (𝟙 (Spec (.of S))) l hq
  let k' := pullback.lift (𝟙 (Spec (.of S))) l' hq'
  let y := closedResidueMap S ≫ k
  have hres : closedResidueMap S ≫ k' = y := by
    apply pullback.hom_ext
    · simp [k,k',y]
    · simpa [k,k',y,Category.assoc] using hr.symm
  have h := etaleSection_unique p y (σ := k) (τ := k') (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _) rfl hres
  have h' := congrArg (fun m : Spec (.of S) ⟶ pullback q f => m ≫ pullback.snd q f) h
  simpa only [k,k',pullback.lift_snd] using h'

/-- Maps out of the genuine étale germ into a henselian local ring are
uniquely determined by their ordinary local-ring and residue maps. -/
theorem germ_hom_ext (η η' : germRing s ⟶ CommRingCat.of S)
    (hb : ordinaryGermMap s x hs ≫ η = ordinaryGermMap s x hs ≫ η')
    (hr : η ≫ CommRingCat.ofHom (residue S) = η' ≫ CommRingCat.ofHom (residue S)) : η = η' := by
  apply (Φ s).presheafFiber_hom_ext
  intro V v
  obtain ⟨U,hu,hU,W,g,w,a,hW,ha,hw⟩ := affineRefineOver s x hs V v
  letI : IsAffine W.left := hW
  letI : IsAffine U.toScheme := hU
  let j : Γ(W.left,⊤) ⟶ germRing s := (Φ s).toPresheafFiber W w (structurePresheaf X)
  let k : Γ(W.left,⊤) ⟶ CommRingCat.of S := j ≫ η
  let k' : Γ(W.left,⊤) ⟶ CommRingCat.of S := j ≫ η'
  let l : Spec (.of S) ⟶ W.left := affineLift (W:=W.left) k
  let l' : Spec (.of S) ⟶ W.left := affineLift (W:=W.left) k'
  let a' : W ⟶ openEtale U := MorphismProperty.Over.homMk a ha
  have hpoint : (Φ s).fiber.map a' w = openPoint s x hs U hu := by
    apply Over.OverMorphism.ext
    apply (cancel_mono U.ι).1
    change (w.left ≫ a) ≫ U.ι = (openPoint s x hs U hu).left ≫ U.ι
    rw [Category.assoc,ha]
    exact (Over.w w).trans (openPoint_fac s x hs U hu).symm
  have hbase : a.appTop ≫ k = a.appTop ≫ k' := by
    apply (cancel_epi U.topIso.inv).1
    have h := congrArg (fun f : R x ⟶ CommRingCat.of S => X.presheaf.germ U x hu ≫ f) hb
    rw [← Category.assoc,← Category.assoc,ordinaryGermMap_germ] at h
    unfold openGerm at h
    change U.topIso.inv ≫ (structurePresheaf X).map a'.op ≫ j ≫ η =
      U.topIso.inv ≫ (structurePresheaf X).map a'.op ≫ j ≫ η'
    have hmap : (structurePresheaf X).map a'.op ≫ j =
        (Φ s).toPresheafFiber (openEtale U) (openPoint s x hs U hu) (structurePresheaf X) := by
      change (structurePresheaf X).map a'.op ≫ (Φ s).toPresheafFiber W w (structurePresheaf X) = _
      rw [Point.toPresheafFiber_w,hpoint]
    rw [← Category.assoc ((structurePresheaf X).map a'.op) j η,
      ← Category.assoc ((structurePresheaf X).map a'.op) j η',hmap]
    simpa only [Category.assoc] using h
  have hlbase : l ≫ W.hom = l' ≫ W.hom := by
    have hac : l ≫ a = l' ≫ a := by
      apply affineHom_eq
      apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of S)).hom).1
      rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,Category.assoc,Category.assoc]
      change a.appTop ≫ (affineLift k).appTop ≫ _ = a.appTop ≫ (affineLift k').appTop ≫ _
      rw [affineLift_appTop,affineLift_appTop,hbase]
    rw [← ha,← Category.assoc,← Category.assoc,hac]
  have hlres : closedResidueMap S ≫ l = closedResidueMap S ≫ l' := by
    apply affineHom_eq
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of (ResidueField S))).hom).1
    rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,Category.assoc,Category.assoc]
    change l.appTop ≫ (Spec.map (CommRingCat.ofHom (residue S))).appTop ≫ _ = _
    simp only [Scheme.ΓSpecIso_naturality,← Category.assoc]
    change ((affineLift k).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) ≫ _ =
        ((affineLift k').appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) ≫ _
    rw [affineLift_appTop,affineLift_appTop]
    dsimp [k,k']
    rw [Category.assoc,Category.assoc,hr]
  have he := etaleMap_residue_unique W.hom l l' hlbase hlres
  have hk : k = k' := by
    rw [← affineLift_appTop k,← affineLift_appTop k']
    exact congrArg (fun f : Spec (.of S) ⟶ W.left => f.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) he
  rw [← hw,← Point.toPresheafFiber_w_assoc,← Point.toPresheafFiber_w_assoc]
  change _ ≫ k = _ ≫ k'
  rw [hk]

end GermUniqueness
omit hs
section Canonical
open IsLocalRing
variable (X) (x : X)
abbrev canonicalLocalPoint := geometricClosedPoint (R x : Type u)
abbrev canonicalPoint := canonicalLocalPoint X x ≫ X.fromSpecStalk x
abbrev canonicalResidueMap := CommRingCat.ofHom
  ((algebraMap (ResidueField (R x)) (ΩR (R x))).comp (residue (R x)))

instance canonicalResidueMap_local : IsLocalHom (canonicalResidueMap X x).hom := by
  constructor
  intro a ha
  apply (residue_ne_zero_iff_isUnit _).mp
  intro h
  apply ha.ne_zero
  change algebraMap (ResidueField (R x)) (ΩR (R x)) (residue (R x) a) = 0
  rw [h,map_zero]

theorem canonicalPoint_x : canonicalPoint X x (default : Spec (.of (ΩR (R x)))) = x := by
  change X.fromSpecStalk x (Spec.map (canonicalResidueMap X x) default) = x
  rw [Subsingleton.elim (default : Spec (.of (ΩR (R x)))) (closedPoint (ΩR (R x))),
    Spec_closedPoint,Scheme.fromSpecStalk_closedPoint]

abbrev canonicalOrdinaryGermMap :=
  ordinaryGermMap (canonicalPoint X x) x (canonicalPoint_x X x)

theorem canonicalOrdinaryGermMap_evaluation :
    canonicalOrdinaryGermMap X x ≫ evaluation (canonicalPoint X x) = canonicalResidueMap X x :=
  ordinaryGermMap_evaluation _ _ _ _ rfl

instance canonicalOrdinaryGermMap_local :
    IsLocalHom (canonicalOrdinaryGermMap X x).hom :=
  ordinaryGermMap_isLocalHom _ _ _ (canonicalResidueMap X x) rfl

abbrev strictResidueInclusion := CommRingCat.ofHom (strictResidueEquiv (R x)).symm.toRingHom

theorem strictResidueInclusion_base :
    canonicalResidueMap X x ≫ strictResidueInclusion X x =
      baseMap (R x) ≫ CommRingCat.ofHom (residue (strictHenselization (R x))) := by
  ext a
  apply (strictResidueEquiv (R x)).injective
  change strictResidueEquiv (R x) ((strictResidueEquiv (R x)).symm
    (algebraMap _ _ (residue (R x) a))) = strictResidueEquiv (R x) (residue _ (baseMap (R x) a))
  rw [RingEquiv.apply_symm_apply,strictResidueEquiv_base]

theorem strictTargetCompatibility :
    Spec.map (strictResidueInclusion X x) ≫ canonicalPoint X x =
      closedResidueMap (strictHenselization (R x)) ≫ (Spec.map (baseMap (R x)) ≫ X.fromSpecStalk x) := by
  change Spec.map (strictResidueInclusion X x) ≫ Spec.map (canonicalResidueMap X x) ≫ _ =
    Spec.map (CommRingCat.ofHom (residue (strictHenselization (R x)))) ≫ Spec.map (baseMap (R x)) ≫ _
  rw [← Spec.map_comp_assoc,← Spec.map_comp_assoc,strictResidueInclusion_base]

/-- Comparison from the actual scheme stalk to the strict henselization of the ordinary stalk. -/
abbrev localComparison : germRing (canonicalPoint X x) ⟶ strictHenselization (R x) :=
  extendOverScheme (S := strictHenselization (R x)) _ (Spec.map (baseMap (R x)) ≫ X.fromSpecStalk x)
    (Spec.map (strictResidueInclusion X x)) (strictTargetCompatibility X x)

theorem localComparison_evaluation :
    localComparison X x ≫ strictEvaluation (R x) = evaluation (canonicalPoint X x) := by
  have h := extendOverScheme_residue (S := strictHenselization (R x)) (canonicalPoint X x) _ _ (strictTargetCompatibility X x)
  rw [Spec.preimage_map] at h
  have he : CommRingCat.ofHom (residue (strictHenselization (R x))) ≫
      CommRingCat.ofHom (strictResidueEquiv (R x)).toRingHom = strictEvaluation (R x) := by
    ext1
    ext1 a
    exact strictResidueEquiv_residue _ a
  change localComparison X x ≫ _ = _ at h
  rw [← he,← Category.assoc,h,Category.assoc]
  have h' : strictResidueInclusion X x ≫ CommRingCat.ofHom (strictResidueEquiv (R x)).toRingHom = 𝟙 _ := by
    ext1
    ext1 a
    exact (strictResidueEquiv (R x)).apply_symm_apply a
  rw [h',Category.comp_id]

theorem localComparison_base :
    canonicalOrdinaryGermMap X x ≫ localComparison X x = baseMap (R x) :=
  extendOverScheme_base (S := strictHenselization (R x)) _ _ _ _ _ (strictTargetCompatibility X x) _ rfl


open Polynomial
theorem canonicalEvaluation_surjective : Function.Surjective (evaluation (canonicalPoint X x)) := by
  intro a
  let m := minpoly (ResidueField (R x)) a
  have hm : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
  have hroot : aeval a m = 0 := minpoly.aeval _ _
  have hder : aeval a m.derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable (ResidueField (R x)) a).aeval_derivative_ne_zero hroot
  have hL : m ∈ Polynomial.lifts (residue (R x)) := mem_lifts_of_surjective (IsLocalRing.residue_surjective (R := R x)) _
  obtain ⟨q,hq,-,hqmonic⟩ := lifts_and_natDegree_eq_and_monic hL hm
  let p := q.map (canonicalOrdinaryGermMap X x).hom
  have hp : p.Monic := hqmonic.map _
  obtain ⟨V,v,f,hf,hfp⟩ := liftMonicPolynomial (canonicalPoint X x) p hp
  let j := ((Φ (canonicalPoint X x)).toPresheafFiber V v (structurePresheaf X)).hom
  let ev := (evaluation (canonicalPoint X x)).hom
  have hc : ev.comp j = (evalNeighborhood (canonicalPoint X x) v).hom :=
    congrArg CommRingCat.Hom.hom (evaluation_germ (canonicalPoint X x) v)
  have hb : ev.comp (canonicalOrdinaryGermMap X x).hom = (canonicalResidueMap X x).hom :=
    congrArg CommRingCat.Hom.hom (canonicalOrdinaryGermMap_evaluation X x)
  have hqa : f.eval₂ (evalNeighborhood (canonicalPoint X x) v).hom a = 0 := by
    rw [← hc,← Polynomial.eval₂_map,hfp]
    change (q.map (canonicalOrdinaryGermMap X x).hom).eval₂ ev a = 0
    rw [Polynomial.eval₂_map,hb]
    change q.eval₂ ((algebraMap (ResidueField (R x)) (ΩR (R x))).comp (residue (R x))) a = 0
    rw [← Polynomial.eval₂_map,hq]
    exact hroot
  have hqd : f.derivative.eval₂ (evalNeighborhood (canonicalPoint X x) v).hom a ≠ 0 := by
    have hdm : f.derivative.map j = p.derivative := (Polynomial.derivative_map f j).symm.trans (congrArg Polynomial.derivative hfp)
    rw [← hc,← Polynomial.eval₂_map,hdm]
    change (q.map (canonicalOrdinaryGermMap X x).hom).derivative.eval₂ ev a ≠ 0
    rw [Polynomial.derivative_map,Polynomial.eval₂_map,hb]
    change q.derivative.eval₂ ((algebraMap (ResidueField (R x)) (ΩR (R x))).comp (residue (R x))) a ≠ 0
    have hdm' : q.derivative.map (residue (R x)) = m.derivative := (Polynomial.derivative_map q _).symm.trans (congrArg Polynomial.derivative hq)
    rw [← Polynomial.eval₂_map,hdm']
    exact hder
  obtain ⟨z,-,hz⟩ := liftSimpleRoot (canonicalPoint X x) v f hf a hqa hqd
  exact ⟨z,hz⟩

def canonicalResidueEquiv : ResidueField (germRing (canonicalPoint X x)) ≃+* ΩR (R x) :=
  (Ideal.quotEquivOfEq (evaluation_ker_eq_maximalIdeal (canonicalPoint X x)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (canonicalEvaluation_surjective X x))

theorem canonicalResidueEquiv_residue (a : germRing (canonicalPoint X x)) :
    canonicalResidueEquiv X x (residue _ a) = evaluation (canonicalPoint X x) a := rfl

abbrev canonicalResidueInclusion := CommRingCat.ofHom (canonicalResidueEquiv X x).symm.toRingHom

theorem canonicalResidueInclusion_base :
    canonicalResidueMap X x ≫ canonicalResidueInclusion X x =
      canonicalOrdinaryGermMap X x ≫ CommRingCat.ofHom (residue (germRing (canonicalPoint X x))) := by
  ext1
  ext1 a
  apply (canonicalResidueEquiv X x).injective
  change canonicalResidueEquiv X x ((canonicalResidueEquiv X x).symm (canonicalResidueMap X x a)) =
    canonicalResidueEquiv X x (residue _ (canonicalOrdinaryGermMap X x a))
  rw [RingEquiv.apply_symm_apply,canonicalResidueEquiv_residue]
  exact (congrArg (fun f : R x ⟶ CommRingCat.of (ΩR (R x)) => f a) (canonicalOrdinaryGermMap_evaluation X x)).symm

theorem canonicalTargetCompatibility :
    Spec.map (canonicalResidueInclusion X x) ≫ canonicalLocalPoint X x =
      closedResidueMap (germRing (canonicalPoint X x)) ≫ Spec.map (canonicalOrdinaryGermMap X x) := by
  change Spec.map (canonicalResidueInclusion X x) ≫ Spec.map (canonicalResidueMap X x) =
    Spec.map (CommRingCat.ofHom (residue (germRing (canonicalPoint X x)))) ≫ Spec.map (canonicalOrdinaryGermMap X x)
  rw [← Spec.map_comp,← Spec.map_comp,canonicalResidueInclusion_base]

def localComparisonInv : strictHenselization (R x) ⟶ germRing (canonicalPoint X x) :=
  extendOver (R x) (S := germRing (canonicalPoint X x)) (Spec.map (canonicalOrdinaryGermMap X x))
    (Spec.map (canonicalResidueInclusion X x)) (canonicalTargetCompatibility X x)

theorem localComparisonInv_base :
    baseMap (R x) ≫ localComparisonInv X x = canonicalOrdinaryGermMap X x := by
  unfold localComparisonInv
  rw [extendOver_base,Spec.preimage_map]

theorem localComparisonInv_evaluation :
    localComparisonInv X x ≫ evaluation (canonicalPoint X x) = strictEvaluation (R x) := by
  have h := extendOver_residue (R x) (S := germRing (canonicalPoint X x)) (Spec.map (canonicalOrdinaryGermMap X x))
    (Spec.map (canonicalResidueInclusion X x)) (canonicalTargetCompatibility X x)
  rw [Spec.preimage_map] at h
  change localComparisonInv X x ≫ _ = _ at h
  have he : CommRingCat.ofHom (residue (germRing (canonicalPoint X x))) ≫
      CommRingCat.ofHom (canonicalResidueEquiv X x).toRingHom = evaluation (canonicalPoint X x) := by
    ext1
    ext1 a
    exact canonicalResidueEquiv_residue _ _ a
  rw [← he,← Category.assoc,h,Category.assoc]
  have h' : canonicalResidueInclusion X x ≫ CommRingCat.ofHom (canonicalResidueEquiv X x).toRingHom = 𝟙 _ := by
    ext1
    ext1 a
    exact (canonicalResidueEquiv X x).apply_symm_apply a
  rw [h',Category.comp_id]

theorem strictTargetCompatibilityLocal :
    Spec.map (strictResidueInclusion X x) ≫ canonicalLocalPoint X x =
      closedResidueMap (strictHenselization (R x)) ≫ Spec.map (baseMap (R x)) := by
  change Spec.map (strictResidueInclusion X x) ≫ Spec.map (canonicalResidueMap X x) =
    Spec.map (CommRingCat.ofHom (residue (strictHenselization (R x)))) ≫ Spec.map (baseMap (R x))
  rw [← Spec.map_comp,← Spec.map_comp,strictResidueInclusion_base]

theorem localComparisonInv_comp :
    localComparisonInv X x ≫ localComparison X x = 𝟙 _ := by
  let η := localComparisonInv X x ≫ localComparison X x
  have hb : baseMap (R x) ≫ η = baseMap (R x) := by
    dsimp [η]
    rw [← Category.assoc,localComparisonInv_base,localComparison_base]
  have he : η ≫ strictEvaluation (R x) = strictEvaluation (R x) := by
    dsimp [η]
    rw [Category.assoc,localComparison_evaluation,localComparisonInv_evaluation]
  have hr : η ≫ CommRingCat.ofHom (residue (strictHenselization (R x))) =
      strictEvaluation (R x) ≫ strictResidueInclusion X x := by
    ext1
    ext1 a
    apply (strictResidueEquiv (R x)).injective
    change strictResidueEquiv (R x) (residue _ (η a)) =
      strictResidueEquiv (R x) ((strictResidueEquiv (R x)).symm (strictEvaluation (R x) a))
    rw [RingEquiv.apply_symm_apply,strictResidueEquiv_residue]
    exact congrArg (fun f : strictHenselization (R x) ⟶ CommRingCat.of (ΩR (R x)) => f a) he
  have hid : 𝟙 (strictHenselization (R x)) ≫ CommRingCat.ofHom (residue (strictHenselization (R x))) =
      strictEvaluation (R x) ≫ strictResidueInclusion X x := by
    ext1
    ext1 a
    apply (strictResidueEquiv (R x)).injective
    change strictResidueEquiv (R x) (residue _ a) =
      strictResidueEquiv (R x) ((strictResidueEquiv (R x)).symm (strictEvaluation (R x) a))
    rw [RingEquiv.apply_symm_apply,strictResidueEquiv_residue]
  let q := Spec.map (baseMap (R x))
  let t := Spec.map (strictResidueInclusion X x)
  let ht := strictTargetCompatibilityLocal X x
  have h₁ := extendOver_unique (R x) (S := strictHenselization (R x)) q t ht η (by rw [Spec.preimage_map]; exact hb) (by rw [Spec.preimage_map]; exact hr)
  have h₂ := extendOver_unique (R x) (S := strictHenselization (R x)) q t ht (𝟙 _) (by change _ = Spec.preimage (Spec.map (baseMap (R x))); rw [Spec.preimage_map,Category.comp_id]) (by rw [Spec.preimage_map]; exact hid)
  exact h₁.trans h₂.symm

theorem localComparison_comp :
    localComparison X x ≫ localComparisonInv X x = 𝟙 _ := by
  apply germ_hom_ext (S := germRing (canonicalPoint X x)) (canonicalPoint X x) x (canonicalPoint_x X x)
  · rw [← Category.assoc,localComparison_base,localComparisonInv_base,Category.comp_id]
  · ext1
    ext1 a
    apply (canonicalResidueEquiv X x).injective
    change canonicalResidueEquiv X x (residue _ ((localComparison X x ≫ localComparisonInv X x) a)) =
      canonicalResidueEquiv X x (residue _ a)
    rw [canonicalResidueEquiv_residue,canonicalResidueEquiv_residue]
    have h : (localComparison X x ≫ localComparisonInv X x) ≫ evaluation (canonicalPoint X x) =
        evaluation (canonicalPoint X x) := by
      rw [Category.assoc,localComparisonInv_evaluation,localComparison_evaluation]
    exact congrArg (fun f : germRing (canonicalPoint X x) ⟶ CommRingCat.of (ΩR (R x)) => f a) h

/-- The full comparison at the canonical separable-closure geometric point. -/
def canonicalGermIso : germRing (canonicalPoint X x) ≅ strictHenselization (R x) where
  hom := localComparison X x
  inv := localComparisonInv X x
  hom_inv_id := localComparison_comp X x
  inv_hom_id := localComparisonInv_comp X x

end Canonical


section FieldExtension
variable {K L A B : Type u} [Field K] [Field L] [Field A] [Field B]
    [Algebra K L] [Algebra.IsSeparable K L] [IsSepClosed A]

/-- A specified embedding of a separable algebraic extension into a larger field
factors through a separably closed intermediate field. -/
private theorem separableMap_factor (b : K →+* A) (e : A →+* B) (a : L →+* B)
    (ha : a.comp (algebraMap K L) = e.comp b) :
    ∃ d : L →+* A, e.comp d = a ∧ d.comp (algebraMap K L) = b := by
  letI : Algebra K A := b.toAlgebra
  letI : Algebra K B := (e.comp b).toAlgebra
  let a' : L →ₐ[K] B := ⟨a,fun k => congrArg (fun f : K →+* B => f k) ha⟩
  let e' : A →ₐ[K] B := ⟨e,fun _ => rfl⟩
  have hr (z : L) : a z ∈ e.range := by
    have hsep : IsSeparable K (a' z) :=
      IsSeparable.map a' a.injective (Algebra.IsSeparable.isSeparable K z)
    exact hsep.isIntegral.mem_range_algHom_of_minpoly_splits
      (IsSepClosed.splits_codomain (f := b) _ hsep) e'
  let er : A ≃+* e.range := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun x y h => e.injective (congrArg Subtype.val h),e.rangeRestrict_surjective⟩
  let d := er.symm.toRingHom.comp (a.codRestrict e.range hr)
  have hd : e.comp d = a := by
    ext z
    exact congrArg Subtype.val (er.apply_symm_apply (⟨a z,hr z⟩ : e.range))
  refine ⟨d,hd,?_⟩
  ext k
  apply e.injective
  have h₁ := congrArg (fun f : L →+* B => f (algebraMap K L k)) hd
  have h₂ := congrArg (fun f : K →+* B => f k) ha
  exact h₁.trans h₂

end FieldExtension
section ExtensionPoints
variable {A B : Type u} [Field A] [IsSepClosed A] [Field B] [IsSepClosed B]
variable (s₀ : Spec (.of A) ⟶ X) (e : CommRingCat.of A ⟶ CommRingCat.of B)
abbrev enlargedPoint := Spec.map e ≫ s₀

private theorem fieldSpec_epi : Epi (Spec.map e) := by
  letI : Algebra A B := e.hom.toAlgebra
  letI : Flat (Spec.map e) := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  letI : Surjective (Spec.map e) := ⟨fun p => ⟨default,Subsingleton.elim _ _⟩⟩
  letI := isRegularEpi_of_flat_of_surjective_of_isAffine (Spec.map e)
  infer_instance

def extendFiberPoint (V : X.Etale) (v : (Φ s₀).fiber.obj V) :
    (Φ (enlargedPoint s₀ e)).fiber.obj V :=
  Over.homMk (Spec.map e ≫ v.left) (by rw [Category.assoc,Over.w v]; rfl)

theorem extendFiberPoint_bijective (V : X.Etale) :
    Function.Bijective (extendFiberPoint s₀ e V) := by
  letI := fieldSpec_epi e
  constructor
  · intro v w h
    apply Over.OverMorphism.ext
    apply (cancel_epi (Spec.map e)).1
    exact congrArg Over.Hom.left h
  · intro v
    obtain ⟨⟨x,b⟩,hb⟩ := (Scheme.SpecToEquivOfField A X).symm.surjective s₀
    obtain ⟨⟨y,a⟩,ha⟩ := (Scheme.SpecToEquivOfField B V.left).symm.surjective v.left
    change Spec.map b ≫ X.fromSpecResidueField x = s₀ at hb
    change Spec.map a ≫ V.left.fromSpecResidueField y = v.left at ha
    let f : V.left ⟶ X := V.hom
    have h := Over.w v
    change v.left ≫ f = Spec.map e ≫ s₀ at h
    rw [← ha,← hb] at h
    have hx : f y = x := by
      have h' := congrArg (fun f : Spec (.of B) ⟶ X => f default) h
      change f (V.left.fromSpecResidueField y (Spec.map a default)) = X.fromSpecResidueField x (Spec.map b (Spec.map e default)) at h'
      simpa only [Scheme.fromSpecResidueField_apply] using h'
    subst x
    let m := f.residueFieldMap y
    have hcomp : m ≫ a = b ≫ e := by
      apply Spec.map_injective
      apply (cancel_mono (X.fromSpecResidueField (f y))).1
      rw [Spec.map_comp,Spec.map_comp,Category.assoc]
      change Spec.map a ≫ Spec.map (f.residueFieldMap y) ≫ _ = _
      rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,← Category.assoc,Category.assoc (Spec.map e)]
      exact h
    let m' := (f.residueFieldMap y).hom
    dsimp at m'
    letI : Etale f := inferInstanceAs (Etale V.hom)
    algebraize [m']
    obtain ⟨d,hd,hdb⟩ := separableMap_factor b.hom e.hom a.hom
      (congrArg CommRingCat.Hom.hom hcomp)
    let w : (Φ s₀).fiber.obj V := Over.homMk
      (Spec.map (CommRingCat.ofHom d) ≫ V.left.fromSpecResidueField y) (by
        change (Spec.map (CommRingCat.ofHom d) ≫ V.left.fromSpecResidueField y) ≫ f = s₀
        rw [Category.assoc,← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,← Spec.map_comp_assoc]
        have : m ≫ CommRingCat.ofHom d = b := CommRingCat.hom_ext hdb
        rw [this,hb])
    refine ⟨w,?_⟩
    apply Over.OverMorphism.ext
    change Spec.map e ≫ Spec.map (CommRingCat.ofHom d) ≫ V.left.fromSpecResidueField y = v.left
    rw [← Spec.map_comp_assoc]
    have : CommRingCat.ofHom d ≫ e = a := CommRingCat.hom_ext hd
    rw [this,ha]

/-- Extending the field of a geometric point changes no pointed étale neighborhoods. -/
def extendFiberIso : (Φ s₀).fiber ≅ (Φ (enlargedPoint s₀ e)).fiber :=
  NatIso.ofComponents (fun V => Equiv.toIso (Equiv.ofBijective _ (extendFiberPoint_bijective s₀ e V))) (by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro v
    apply Over.OverMorphism.ext
    change Spec.map e ≫ (v.left ≫ f.left) = (Spec.map e ≫ v.left) ≫ f.left
    exact (Category.assoc _ _ _).symm)

/-- Extension of a geometric point's separably closed field preserves its actual structure stalk. -/


def contractGerm : germRing (enlargedPoint s₀ e) ⟶ germRing s₀ :=
  (Φ (enlargedPoint s₀ e)).presheafFiberDesc
    (fun V v => (Φ s₀).toPresheafFiber V ((extendFiberIso s₀ e).inv.app V v) (structurePresheaf X))
    (by
      intro V W f v
      rw [Point.toPresheafFiber_w]
      congr 1
      exact (ConcreteCategory.congr_hom ((extendFiberIso s₀ e).inv.naturality f) v).symm)

def enlargeGerm : germRing s₀ ⟶ germRing (enlargedPoint s₀ e) :=
  (Φ s₀).presheafFiberDesc
    (fun V v => (Φ (enlargedPoint s₀ e)).toPresheafFiber V ((extendFiberIso s₀ e).hom.app V v) (structurePresheaf X))
    (by
      intro V W f v
      rw [Point.toPresheafFiber_w]
      congr 1)

@[reassoc] theorem contractGerm_germ {V : X.Etale} (v : (Φ (enlargedPoint s₀ e)).fiber.obj V) :
    (Φ (enlargedPoint s₀ e)).toPresheafFiber V v (structurePresheaf X) ≫ contractGerm s₀ e =
      (Φ s₀).toPresheafFiber V ((extendFiberIso s₀ e).inv.app V v) (structurePresheaf X) :=
  Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

@[reassoc] theorem enlargeGerm_germ {V : X.Etale} (v : (Φ s₀).fiber.obj V) :
    (Φ s₀).toPresheafFiber V v (structurePresheaf X) ≫ enlargeGerm s₀ e =
      (Φ (enlargedPoint s₀ e)).toPresheafFiber V ((extendFiberIso s₀ e).hom.app V v) (structurePresheaf X) :=
  Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

def extendGermIso : germRing (enlargedPoint s₀ e) ≅ germRing s₀ where
  hom := contractGerm s₀ e
  inv := enlargeGerm s₀ e
  hom_inv_id := by
    apply (Φ (enlargedPoint s₀ e)).presheafFiber_hom_ext
    intro V v
    rw [contractGerm_germ_assoc,enlargeGerm_germ,Category.comp_id]
    congr 1
    exact ConcreteCategory.congr_hom ((extendFiberIso s₀ e).inv_hom_id_app V) v
  inv_hom_id := by
    apply (Φ s₀).presheafFiber_hom_ext
    intro V v
    rw [enlargeGerm_germ_assoc,contractGerm_germ,Category.comp_id]
    congr 1
    exact ConcreteCategory.congr_hom ((extendFiberIso s₀ e).hom_inv_id_app V) v


variable (x : X) (hs₀ : s₀ (default : Spec (.of A)) = x)

include hs₀ in
theorem enlargedPoint_x : enlargedPoint s₀ e (default : Spec (.of B)) = x := by
  change s₀ (Spec.map e default) = x
  rw [Subsingleton.elim (Spec.map e default) (default : Spec (.of A)),hs₀]

include hs₀ in
theorem extendFiber_open (U : X.Opens) (hu : x ∈ U) :
    (extendFiberIso s₀ e).hom.app (openEtale U) (openPoint s₀ x hs₀ U hu) =
      openPoint (enlargedPoint s₀ e) x (enlargedPoint_x s₀ e x hs₀) U hu := by
  apply Over.OverMorphism.ext
  apply (cancel_mono U.ι).1
  change (Spec.map e ≫ (openPoint s₀ x hs₀ U hu).left) ≫ U.ι = _
  rw [Category.assoc,openPoint_fac,openPoint_fac]

theorem contractGerm_base :
    ordinaryGermMap (enlargedPoint s₀ e) x (enlargedPoint_x s₀ e x hs₀) ≫ contractGerm s₀ e =
      ordinaryGermMap s₀ x hs₀ := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hu
  rw [ordinaryGermMap_germ_assoc,ordinaryGermMap_germ]
  unfold openGerm
  rw [Category.assoc,contractGerm_germ]
  congr 1
  have h := congrArg ((extendFiberIso s₀ e).inv.app (openEtale U))
    (extendFiber_open s₀ e x hs₀ U hu)
  have hinv := ConcreteCategory.congr_hom ((extendFiberIso s₀ e).hom_inv_id_app (openEtale U))
    (openPoint s₀ x hs₀ U hu)
  exact congrArg (fun v => (Φ s₀).toPresheafFiber (openEtale U) v (structurePresheaf X)) (h.symm.trans hinv)

theorem contractGerm_evaluation :
    contractGerm s₀ e ≫ evaluation s₀ ≫ e = evaluation (enlargedPoint s₀ e) := by
  apply (Φ (enlargedPoint s₀ e)).presheafFiber_hom_ext
  intro V v
  rw [contractGerm_germ_assoc,evaluation_germ_assoc,evaluation_germ]
  let w := (extendFiberIso s₀ e).inv.app V v
  have hv : (extendFiberIso s₀ e).hom.app V w = v :=
    ConcreteCategory.congr_hom ((extendFiberIso s₀ e).inv_hom_id_app V) v
  have hh : Spec.map e ≫ w.left = v.left := congrArg Over.Hom.left hv
  change w.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ e = v.left.appTop ≫ _
  rw [← Scheme.ΓSpecIso_naturality,← Scheme.Hom.comp_appTop_assoc,hh]

end ExtensionPoints

section GeneralComparison
open IsLocalRing
variable (s : Spec (.of Ω) ⟶ X)

abbrev underlyingPoint := s (closedPoint Ω)

def geometricResidueMap : CommRingCat.of (ResidueField (R (underlyingPoint s))) ⟶ CommRingCat.of Ω :=
  X.descResidueField (Scheme.stalkClosedPointTo s)

/-- The canonical chosen separable closure embeds in the residue field
of any geometric point above this ordinary point. -/
def geometricClosureEmbedding :
    CommRingCat.of (ΩR (R (underlyingPoint s))) ⟶ CommRingCat.of Ω := by
  letI : Algebra (ResidueField (R (underlyingPoint s))) Ω := (geometricResidueMap s).hom.toAlgebra
  exact CommRingCat.ofHom (IsSepClosed.lift :
    ΩR (R (underlyingPoint s)) →ₐ[ResidueField (R (underlyingPoint s))] Ω).toRingHom

theorem geometricClosureEmbedding_base :
    CommRingCat.ofHom (algebraMap (ResidueField (R (underlyingPoint s))) (ΩR (R (underlyingPoint s)))) ≫
      geometricClosureEmbedding s = geometricResidueMap s := by
  letI : Algebra (ResidueField (R (underlyingPoint s))) Ω := (geometricResidueMap s).hom.toAlgebra
  ext1
  ext1 a
  exact (IsSepClosed.lift :
    ΩR (R (underlyingPoint s)) →ₐ[ResidueField (R (underlyingPoint s))] Ω).commutes a

theorem geometricPoint_extension :
    s = enlargedPoint (canonicalPoint X (underlyingPoint s)) (geometricClosureEmbedding s) := by
  have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X s
  change Spec.map (geometricResidueMap s) ≫ X.fromSpecResidueField (underlyingPoint s) = s at h
  refine h.symm.trans ?_
  unfold enlargedPoint canonicalPoint canonicalLocalPoint
  change Spec.map (geometricResidueMap s) ≫
      (Spec.map (X.residue (underlyingPoint s)) ≫ X.fromSpecStalk (underlyingPoint s)) =
    Spec.map (geometricClosureEmbedding s) ≫ Spec.map (canonicalResidueMap X (underlyingPoint s)) ≫ _
  rw [← Spec.map_comp_assoc,← Spec.map_comp_assoc]
  congr 2
  change X.residue _ ≫ geometricResidueMap s =
    (X.residue _ ≫ CommRingCat.ofHom (algebraMap (ResidueField (R (underlyingPoint s))) (ΩR (R (underlyingPoint s))))) ≫ geometricClosureEmbedding s
  rw [Category.assoc,geometricClosureEmbedding_base]

variable (x : X) (e : CommRingCat.of (ΩR (R x)) ⟶ CommRingCat.of Ω)
variable (h : s = enlargedPoint (canonicalPoint X x) e)

def compareGeometricPoint : germRing s ≅ strictHenselization (R x) :=
  eqToIso (congrArg (fun a : Spec (.of Ω) ⟶ X => germRing a) h) ≪≫
    extendGermIso (canonicalPoint X x) e ≪≫ canonicalGermIso X x

theorem compareGeometricPoint_base (hs : s (default : Spec (.of Ω)) = x) :
    ordinaryGermMap s x hs ≫ (compareGeometricPoint s x e h).hom = baseMap (R x) := by
  subst s
  change ordinaryGermMap _ _ _ ≫ (𝟙 _ ≫ contractGerm (canonicalPoint X x) e ≫ localComparison X x) = _
  rw [Category.id_comp,← Category.assoc,contractGerm_base _ _ _ (canonicalPoint_x X x),localComparison_base]

/-- Stacks Lemma 59.33.1: for every scheme and every geometric point,
the actual small-étale structure stalk is the strict henselization
of the ordinary local ring, relative to the chosen closure embedding. -/
def geometricStrictHenselizationIso :
    germRing s ≅ strictHenselization (R (underlyingPoint s)) :=
  compareGeometricPoint s (underlyingPoint s) (geometricClosureEmbedding s) (geometricPoint_extension s)

theorem geometricStrictHenselizationIso_base :
    ordinaryGermMap s (underlyingPoint s)
      (congrArg s (Subsingleton.elim (default : Spec (.of Ω)) (closedPoint Ω))) ≫
      (geometricStrictHenselizationIso s).hom = baseMap (R (underlyingPoint s)) :=
  compareGeometricPoint_base s _ _ _ _


theorem compareGeometricPoint_evaluation :
    (compareGeometricPoint s x e h).hom ≫ strictEvaluation (R x) ≫ e = evaluation s := by
  subst s
  change (𝟙 _ ≫ contractGerm (canonicalPoint X x) e ≫ localComparison X x) ≫ _ ≫ _ = _
  simp only [Category.id_comp,Category.assoc]
  rw [← Category.assoc (localComparison X x) (strictEvaluation (R x)) e,localComparison_evaluation,contractGerm_evaluation]

/-- The comparison preserves the actual residue embedding into the geometric point field. -/
theorem geometricStrictHenselizationIso_evaluation :
    (geometricStrictHenselizationIso s).hom ≫ strictEvaluation (R (underlyingPoint s)) ≫
      geometricClosureEmbedding s = evaluation s :=
  compareGeometricPoint_evaluation s _ _ _

theorem geometricEvaluation_range :
    Set.range (evaluation s) = Set.range (geometricClosureEmbedding s) := by
  rw [← geometricStrictHenselizationIso_evaluation]
  change Set.range (geometricClosureEmbedding s ∘ strictEvaluation (R (underlyingPoint s)) ∘
    (geometricStrictHenselizationIso s).hom) = _
  have hsurj : Function.Surjective (strictEvaluation (R (underlyingPoint s)) ∘ (geometricStrictHenselizationIso s).hom) :=
    (strictEvaluation_surjective _).comp (ConcreteCategory.bijective_of_isIso (geometricStrictHenselizationIso s).hom).2
  exact hsurj.range_comp _


/-- Precisely the separable algebraic elements of the geometric point field
occur as values of the true geometric structure germ. -/
theorem geometricEvaluation_range_iff (a : Ω) :
    letI : Algebra (ResidueField (R (underlyingPoint s))) Ω := (geometricResidueMap s).hom.toAlgebra
    a ∈ Set.range (evaluation s) ↔ IsSeparable (ResidueField (R (underlyingPoint s))) a := by
  letI : Algebra (ResidueField (R (underlyingPoint s))) Ω := (geometricResidueMap s).hom.toAlgebra
  rw [geometricEvaluation_range]
  let e : ΩR (R (underlyingPoint s)) →ₐ[ResidueField (R (underlyingPoint s))] Ω := IsSepClosed.lift
  change a ∈ e.range ↔ IsSeparable (ResidueField (R (underlyingPoint s))) a
  constructor
  · rintro ⟨z,rfl⟩
    exact IsSeparable.map e e.injective (Algebra.IsSeparable.isSeparable _ z)
  · intro h
    exact h.isIntegral.mem_range_algHom_of_minpoly_splits (IsSepClosed.splits_codomain _ h) e

end GeneralComparison
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization

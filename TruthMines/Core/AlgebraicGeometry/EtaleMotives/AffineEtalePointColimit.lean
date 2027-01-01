module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HenselianFiniteAlgebra
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselizationColimit
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedImmersionDirectImage
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.FieldTheory.PurelyInseparable.Basic
/-!
# Affine pointed étale neighborhoods and a finite algebra over their colimit

The actual affine pointed étale neighborhood category is initial in the full
pointed neighborhood category. Its affine coordinate-ring diagram computes
the genuine structure-sheaf stalk. Pushout over the affine base commutes with
this filtered colimit, so finite-presentation morphisms from the base-changed
limit descend to a stage. For a finite map, the resulting ring is finite over
the strictly henselian local stalk; its local factors index the geometric lifts
over an algebraically closed field.

This is the affine algebraic part of the proof of Stacks Project, Lemma 59.55.2
(tag 03QP).
-/

@[expose] public section
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory Limits Opposite
open GrothendieckTopology
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
abbrev affineFiber := AffineEtale.Spec X ⋙ (Φ s).fiber
abbrev affinePointed := (affineFiber s).Elements
abbrev pointed := (Φ s).fiber.Elements
abbrev affineInclusion : affinePointed s ⥤ pointed s :=
  Functor.Elements.precomp (AffineEtale.Spec X) (Φ s).fiber

theorem affineInclusion_exists (P : pointed s) :
    ∃ Q : affinePointed s, Nonempty ((affineInclusion s).obj Q ⟶ P) := by
  let V := P.obj
  let v := P.val
  obtain ⟨R,j,_,hj,-⟩ := exists_affine_mem_range_and_range_subset
    (x := v.left (default : Spec (.of Ω))) (U := ⊤) (by simp)
  have hr : Set.range v.left ⊆ Set.range j := by
    rintro _ ⟨p,rfl⟩
    have hp : p = (default : Spec (.of Ω)) := @Subsingleton.elim (Spec (.of Ω)) inferInstance p _
    rw [hp]
    exact hj
  let l := IsOpenImmersion.lift j v.left hr
  have hl : l ≫ j = v.left := IsOpenImmersion.lift_fac _ _ _
  let W : X.AffineEtale := AffineEtale.mk (j ≫ V.hom)
  let w : (affineFiber s).obj W := Over.homMk l (by
    change l ≫ j ≫ V.hom = s
    rw [← Category.assoc,hl]
    exact Over.w v)
  let Q := (affineFiber s).elementsMk W w
  let g : (AffineEtale.Spec X).obj W ⟶ V := MorphismProperty.Over.homMk j rfl
  refine ⟨Q,⟨⟨g,?_⟩⟩⟩
  apply Over.OverMorphism.ext
  exact hl

instance affineInclusionFull : (affineInclusion s).Full where
  map_surjective {P Q} f := by
    obtain ⟨g,hg⟩ := (AffineEtale.Spec X).map_surjective f.hom
    refine ⟨⟨g,?_⟩,?_⟩
    · change (Φ s).fiber.map ((AffineEtale.Spec X).map g) P.val = Q.val
      rw [hg]
      exact f.map_val
    · apply Functor.Elements.hom_ext
      exact hg

instance affineInclusionFaithful : (affineInclusion s).Faithful where
  map_injective {P Q} f g h := by
    apply Functor.Elements.hom_ext
    apply (AffineEtale.Spec X).map_injective
    exact congrArg Functor.Elements.Hom.hom h

instance affineInclusionInitial : (affineInclusion s).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _ (affineInclusion_exists s)

instance affinePointedCofilteredOrEmpty : IsCofilteredOrEmpty (affinePointed s) :=
  IsCofilteredOrEmpty.of_exists_of_isCofiltered_of_fullyFaithful _ (affineInclusion_exists s)

instance affinePointedNonempty : Nonempty (affinePointed s) := by
  let P : pointed s := (Φ s).fiber.elementsMk (terminalEtale X) (Over.homMk s (by simp))
  obtain ⟨Q,-⟩ := affineInclusion_exists s P
  exact ⟨Q⟩

instance affinePointedCofiltered : IsCofiltered (affinePointed s) where

abbrev affineRingDiagram : (affinePointed s)ᵒᵖ ⥤ CommRingCat.{u} :=
  (affineInclusion s).op ⋙ (Functor.Elements.π (Φ s).fiber).op ⋙ structurePresheaf X

abbrev terminalPoint : (Φ s).fiber.obj (terminalEtale X) := Over.homMk s (by simp)
abbrev globalBase : Γ(X,⊤) ⟶ germRing s :=
  (Φ s).toPresheafFiber (terminalEtale X) (terminalPoint s) (structurePresheaf X)

abbrev stageBase (P : affinePointed s) : Γ(X,⊤) ⟶ (affineRingDiagram s).obj (op P) :=
  ((AffineEtale.Spec X).obj P.obj).hom.appTop

def affineBaseDiagram : (Functor.const (affinePointed s)ᵒᵖ).obj Γ(X,⊤) ⟶ affineRingDiagram s where
  app P := stageBase s P.unop
  naturality {P Q} f := by
    change 𝟙 _ ≫ stageBase s Q.unop =
      stageBase s P.unop ≫ (structurePresheaf X).map ((affineInclusion s).map f.unop).hom.op
    rw [Category.id_comp]
    change _ = _ ≫ ((affineInclusion s).map f.unop).hom.left.appTop
    rw [← Scheme.Hom.comp_appTop]
    exact (congrArg Scheme.Hom.appTop (MorphismProperty.Over.w ((affineInclusion s).map f.unop).hom)).symm

abbrev affineRingCocone : Cocone (affineRingDiagram s) :=
  ((Φ s).presheafFiberCocone (structurePresheaf X)).whisker (affineInclusion s).op

def affineRingCoconeIsColimit : IsColimit (affineRingCocone s) :=
  (Functor.Final.isColimitWhiskerEquiv (affineInclusion s).op _).symm
    ((Φ s).isColimitPresheafFiberCocone (structurePresheaf X))

theorem affineRingCocone_base (P : (affinePointed s)ᵒᵖ) :
    (affineBaseDiagram s).app P ≫ (affineRingCocone s).ι.app P = globalBase s := by
  let V := (AffineEtale.Spec X).obj P.unop.obj
  let v : (Φ s).fiber.obj V := P.unop.val
  let g : V ⟶ terminalEtale X := MorphismProperty.Over.homMk V.hom (by change V.hom ≫ 𝟙 _ = V.hom; simp)
  have hg : (Φ s).fiber.map g v = terminalPoint s := by
    apply Over.OverMorphism.ext
    exact Over.w v
  change (structurePresheaf X).map g.op ≫ (Φ s).toPresheafFiber V v (structurePresheaf X) = _
  rw [Point.toPresheafFiber_w,hg]

def affineAlgebraDiagram : (affinePointed s)ᵒᵖ ⥤ Under Γ(X,⊤) :=
  Under.lift (affineRingDiagram s) (affineBaseDiagram s)

def affineAlgebraCocone : Cocone (affineAlgebraDiagram s) :=
  Under.liftCocone _ _ (affineRingCocone s) (globalBase s) (affineRingCocone_base s)

def affineAlgebraCoconeIsColimit : IsColimit (affineAlgebraCocone s) :=
  Under.isColimitLiftCocone _ _ _ _ _ (affineRingCoconeIsColimit s)


instance affinePointedSmall : EssentiallySmall.{u} (affinePointed s) := inferInstance

instance affineForgetPreserves : PreservesColimitsOfShape (affinePointed s)ᵒᵖ (forget CommRingCat.{u}) := by
  let e := equivSmallModel.{u} ((affinePointed s)ᵒᵖ)
  letI : IsFiltered (SmallModel.{u} ((affinePointed s)ᵒᵖ)) := IsFiltered.of_equivalence e
  exact preservesColimitsOfShape_of_equiv e.symm _

variable {Y : Scheme.{u}} (f : Y ⟶ X)

abbrev changedAlgebraDiagram : (affinePointed s)ᵒᵖ ⥤ Under Γ(Y,⊤) :=
  affineAlgebraDiagram s ⋙ Under.pushout f.appTop

abbrev changedAlgebraCocone : Cocone (changedAlgebraDiagram s f) :=
  (Under.pushout f.appTop).mapCocone (affineAlgebraCocone s)

def changedAlgebraCoconeIsColimit : IsColimit (changedAlgebraCocone s f) :=
  isColimitOfPreserves _ (affineAlgebraCoconeIsColimit s)

abbrev changedRingDiagram : (affinePointed s)ᵒᵖ ⥤ CommRingCat.{u} :=
  changedAlgebraDiagram s f ⋙ Under.forget Γ(Y,⊤)

abbrev changedRingCocone : Cocone (changedRingDiagram s f) :=
  (Under.forget Γ(Y,⊤)).mapCocone (changedAlgebraCocone s f)

def changedRingCoconeIsColimit : IsColimit (changedRingCocone s f) :=
  isColimitOfPreserves _ (changedAlgebraCoconeIsColimit s f)

abbrev limitRing : CommRingCat.{u} := pushout (globalBase s) f.appTop
abbrev stageRing (P : (affinePointed s)ᵒᵖ) : CommRingCat.{u} :=
  pushout (stageBase s P.unop) f.appTop
abbrev baseToLimit : germRing s ⟶ limitRing s f := pushout.inl (globalBase s) f.appTop
abbrev changedBase (P : (affinePointed s)ᵒᵖ) :
    Γ(Y,⊤) ⟶ stageRing s f P := pushout.inr (stageBase s P.unop) f.appTop

abbrev limitBase : Γ(Y,⊤) ⟶ limitRing s f := pushout.inr (globalBase s) f.appTop

theorem stageFactorization {C : CommRingCat.{u}} (b : Γ(Y,⊤) ⟶ C) (hb : b.hom.FinitePresentation)
    (g : C ⟶ limitRing s f) (hg : b ≫ g = limitBase s f) :
    ∃ (P : (affinePointed s)ᵒᵖ) (g' : C ⟶ (changedRingDiagram s f).obj P),
      b ≫ g' = changedBase s f P ∧ g = g' ≫ (changedRingCocone s f).ι.app P := by
  let α : (Functor.const _).obj Γ(Y,⊤) ⟶ changedRingDiagram s f := {
    app := changedBase s f
    naturality {P Q} a := by
      change (𝟙 Γ(Y,⊤)) ≫ changedBase s f Q =
         changedBase s f P ≫ (changedRingDiagram s f).map a
      rw [Category.id_comp]
      exact (Under.w ((changedAlgebraDiagram s f).map a)).symm }
  apply RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit _ _ α b _ (changedRingCoconeIsColimit s f) hb g
  intro P
  rw [hg]
  exact (Under.w ((changedAlgebraCocone s f).ι.app P)).symm

instance germResidueSepClosed : IsSepClosed (IsLocalRing.ResidueField (germRing s)) := by
  let e := (GeometricStrictHenselization.geometricStrictHenselizationIso s).commRingCatIsoToRingEquiv
  exact TruthMines.Core.NumberTheory.Transcendence.isSepClosed_transfer (IsLocalRing.ResidueField.mapEquiv e)


def stageMapToLimit (P : (affinePointed s)ᵒᵖ) : stageRing s f P ⟶ limitRing s f :=
  (changedRingCocone s f).ι.app P

theorem stageMapToLimit_right (P : (affinePointed s)ᵒᵖ) :
    changedBase s f P ≫ stageMapToLimit s f P = limitBase s f :=
  Under.w ((changedAlgebraCocone s f).ι.app P)

set_option backward.isDefEq.respectTransparency false in
theorem stageMapToLimit_left (P : (affinePointed s)ᵒᵖ) :
    pushout.inl (stageBase s P.unop) f.appTop ≫ stageMapToLimit s f P =
      (affineRingCocone s).ι.app P ≫ baseToLimit s f := by
  change _ ≫ pushout.desc _ _ _ = _
  rw [pushout.inl_desc]
  rfl


section AffineGeometry
variable [IsAffine X] [IsAffine Y]

theorem baseToLimit_finite [IsFinite f] : (baseToLimit s f).hom.Finite :=
  RingHom.finite_isStableUnderBaseChange.pushout_inl RingHom.finite_respectsIso
    (globalBase s) f.appTop f.finite_appTop

/-- The scheme morphism associated to a homomorphism from the global sections of an affine scheme. -/
abbrev affineMap {Z : Scheme.{u}} [IsAffine Z] {C : CommRingCat.{u}} (g : Γ(Z,⊤) ⟶ C) :
    Spec C ⟶ Z := Spec.map g ≫ Z.isoSpec.inv

abbrev affineRingMap {Z : Scheme.{u}} {C : CommRingCat.{u}} (g : Spec C ⟶ Z) :
    Γ(Z,⊤) ⟶ C := g.appTop ≫ (Scheme.ΓSpecIso C).hom

theorem affineMap_affineRingMap {Z : Scheme.{u}} [IsAffine Z] {C : CommRingCat.{u}} (g : Spec C ⟶ Z) :
    affineMap (affineRingMap g) = g := by
  change Spec.map (g.appTop ≫ (Scheme.ΓSpecIso C).hom) ≫ Z.isoSpec.inv = g
  rw [Spec.map_comp,SpecMap_ΓSpecIso_hom,Category.assoc,← Scheme.toSpecΓ_naturality_assoc,Scheme.toSpecΓ_isoSpec_inv,Category.comp_id]

theorem affineRingMap_affineMap {Z : Scheme.{u}} [IsAffine Z] {C : CommRingCat.{u}} (g : Γ(Z,⊤) ⟶ C) :
    affineRingMap (affineMap g) = g := by
  have h := affineMap_affineRingMap (affineMap g)
  change Spec.map (affineRingMap (affineMap g)) ≫ Z.isoSpec.inv =
    Spec.map g ≫ Z.isoSpec.inv at h
  exact Spec.map_injective ((cancel_mono Z.isoSpec.inv).1 h)

@[reassoc] theorem affineMap_comp {Z T : Scheme.{u}} [IsAffine Z] [IsAffine T]
    {C : CommRingCat.{u}} (k : Γ(Z,⊤) ⟶ C) (h : Z ⟶ T) :
    affineMap k ≫ h = affineMap (h.appTop ≫ k) := by
  change (Spec.map k ≫ Z.isoSpec.inv) ≫ h = Spec.map (h.appTop ≫ k) ≫ T.isoSpec.inv
  rw [Spec.map_comp,Category.assoc,Category.assoc,Scheme.isoSpec_inv_naturality]

@[reassoc] theorem specMap_affineMap {Z : Scheme.{u}} [IsAffine Z] {C D : CommRingCat.{u}}
    (k : Γ(Z,⊤) ⟶ C) (g : C ⟶ D) :
    Spec.map g ≫ affineMap k = affineMap (k ≫ g) := by
  simp [affineMap,Spec.map_comp,Category.assoc]

theorem globalBase_evaluation :
    globalBase s ≫ evaluation s = affineRingMap s := by
  rw [evaluation_germ]
  rfl

abbrev strictBaseScheme : Spec (germRing s) ⟶ X := affineMap (globalBase s)
abbrev limitSchemeMap : Spec (limitRing s f) ⟶ Y := affineMap (limitBase s f)

theorem strictBaseScheme_point :
    Spec.map (evaluation s) ≫ strictBaseScheme s = s := by
  rw [specMap_affineMap,globalBase_evaluation,affineMap_affineRingMap]

theorem limitSchemeMap_comm :
    limitSchemeMap s f ≫ f = Spec.map (baseToLimit s f) ≫ strictBaseScheme s := by
  rw [affineMap_comp,specMap_affineMap]
  congr 1
  exact (pushout.condition (f:= globalBase s) (g:=f.appTop)).symm

abbrev stageSchemeMap (P : (affinePointed s)ᵒᵖ) :
    Spec (stageRing s f P) ⟶ Y := affineMap (changedBase s f P)

abbrev stageScheme (P : (affinePointed s)ᵒᵖ) := (AffineEtale.Spec X).obj P.unop.obj

instance stageAffine (P : (affinePointed s)ᵒᵖ) : IsAffine (stageScheme s P).left := by
  change IsAffine (Spec _)
  infer_instance

abbrev stageToEtale (P : (affinePointed s)ᵒᵖ) :
    Spec (stageRing s f P) ⟶ (stageScheme s P).left :=
  affineMap (Z := (stageScheme s P).left)
    (pushout.inl (stageBase s P.unop) f.appTop)

theorem stageIsPullback (P : (affinePointed s)ᵒᵖ) :
    IsPullback (stageToEtale s f P) (stageSchemeMap s f P) (stageScheme s P).hom f := by
  let W := stageScheme s P
  letI hW : IsAffine W.left := stageAffine s P
  let h := isPullback_SpecMap_pushout (stageBase s P.unop) f.appTop
  refine h.of_iso (Iso.refl _) W.left.isoSpec.symm Y.isoSpec.symm X.isoSpec.symm ?_ ?_ ?_ ?_
  · change Spec.map (pushout.inl (stageBase s P.unop) f.appTop) ≫ W.left.isoSpec.inv =
      𝟙 _ ≫ stageToEtale s f P
    rw [Category.id_comp] <;> rfl
  · change Spec.map (pushout.inr (stageBase s P.unop) f.appTop) ≫ Y.isoSpec.inv =
      𝟙 _ ≫ stageSchemeMap s f P
    rw [Category.id_comp] <;> rfl
  · change Spec.map W.hom.appTop ≫ X.isoSpec.inv = W.left.isoSpec.inv ≫ W.hom
    exact @Scheme.isoSpec_inv_naturality W.left X hW inferInstance W.hom
  · exact Scheme.isoSpec_inv_naturality f

end AffineGeometry

section LocalComponent
open IsLocalRing
variable {A C K : Type u} [CommRing A] [IsLocalRing A] [IsSepClosed (ResidueField A)]
  [CommRing C] [IsLocalRing C] [Algebra A C] [Module.Finite A C]
  [IsLocalHom (algebraMap A C)] [Field K] [IsAlgClosed K]
  (r : A →+* K) [IsLocalHom r]

theorem finiteLocalPoint_local (k : C →+* K) (hk : k.comp (algebraMap A C) = r) :
    IsLocalHom k := by
  have hr := IsLocalRing.maximalIdeal_comap r
  rw [maximalIdeal_eq_bot] at hr
  have hq : (RingHom.ker k).under A = maximalIdeal A := by
    change (RingHom.ker k).comap (algebraMap A C) = maximalIdeal A
    rw [RingHom.comap_ker,hk]
    exact hr
  letI : (RingHom.ker k).IsPrime := RingHom.ker_isPrime k
  letI : (RingHom.ker k).IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R:=A) _ (by
    rw [hq]; infer_instance)
  exact ((local_hom_TFAE k).out 5 1).mp (by
    rw [maximalIdeal_eq_bot]
    exact IsLocalRing.eq_maximalIdeal (show (RingHom.ker k).IsMaximal from inferInstance))

/-- Each finite local component has exactly one algebraically closed geometric lift over the
specified local point of the strictly henselian base. -/
theorem finiteLocalPoint_existsUnique :
    ∃! k : C →+* K, k.comp (algebraMap A C) = r := by
  letI : Algebra (ResidueField A) K := (ResidueField.lift r).toAlgebra
  letI : Module.Finite A (ResidueField C) := Module.Finite.trans C _
  letI : Module.Finite (ResidueField A) (ResidueField C) := Module.Finite.of_restrictScalars_finite A _ _
  let j : ResidueField C →ₐ[ResidueField A] K := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp (residue C),?_,?_⟩
  · ext a
    change j (residue C (algebraMap A C a)) = r a
    rw [← ResidueField.algebraMap_residue,j.commutes]
    exact ResidueField.lift_residue_apply r a
  · intro k hk
    letI : IsLocalHom k := finiteLocalPoint_local r k hk
    let t : ResidueField C →ₐ[ResidueField A] K := {
      toRingHom := ResidueField.lift k
      commutes' a := by
        obtain ⟨b,rfl⟩ := residue_surjective a
        rw [ResidueField.algebraMap_residue]
        change k (algebraMap A C b) = r b
        exact DFunLike.congr_fun hk b }
    have ht : t = j := Subsingleton.elim _ _
    ext c
    exact DFunLike.congr_fun ht (residue C c)
end LocalComponent


section AffineLifts
set_option maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
variable [IsAffine X] [IsAffine Y] [IsFinite f] [IsAlgClosed Ω]
abbrev Lift := Over.mk s ⟶ Over.mk f

abbrev pointMap (z : Lift s f) : Γ(Y,⊤) ⟶ CommRingCat.of Ω :=
  affineRingMap z.left

theorem pointMap_base (z : Lift s f) :
    f.appTop ≫ pointMap s f z = globalBase s ≫ evaluation s := by
  rw [globalBase_evaluation]
  change f.appTop ≫ z.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
    s.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom
  have hz : z.left ≫ f = s := Over.w z
  rw [← Scheme.Hom.comp_appTop_assoc,hz]

def pointToLimit (z : Lift s f) : limitRing s f ⟶ CommRingCat.of Ω :=
  pushout.desc (evaluation s) (pointMap s f z) (pointMap_base s f z).symm

@[reassoc, simp] theorem pointToLimit_base (z : Lift s f) :
    baseToLimit s f ≫ pointToLimit s f z = evaluation s := by
  change pushout.inl (globalBase s) f.appTop ≫ pushout.desc (evaluation s) (pointMap s f z) _ = _
  rw [pushout.inl_desc]

@[reassoc, simp] theorem pointToLimit_Y (z : Lift s f) :
    limitBase s f ≫ pointToLimit s f z = pointMap s f z := by
  change pushout.inr (globalBase s) f.appTop ≫ pushout.desc (evaluation s) (pointMap s f z) _ = _
  rw [pushout.inr_desc]

def pointFromLimit (k : limitRing s f ⟶ CommRingCat.of Ω)
    (hk : baseToLimit s f ≫ k = evaluation s) : Lift s f :=
  Over.homMk (affineMap (Z := Y) (limitBase s f ≫ k)) (by
    change affineMap (Z:=Y) (limitBase s f ≫ k) ≫ f = s
    rw [affineMap_comp,← Category.assoc]
    have hp : f.appTop ≫ limitBase s f = globalBase s ≫ baseToLimit s f := pushout.condition.symm
    rw [hp,Category.assoc,hk,globalBase_evaluation,affineMap_affineRingMap])

theorem pointFromLimit_toLimit (z : Lift s f) :
    pointFromLimit s f (pointToLimit s f z) (pointToLimit_base s f z) = z := by
  apply Over.OverMorphism.ext
  change affineMap (limitBase s f ≫ pointToLimit s f z) = z.left
  rw [pointToLimit_Y,affineMap_affineRingMap]

theorem pointToLimit_fromLimit (k : limitRing s f ⟶ CommRingCat.of Ω)
    (hk : baseToLimit s f ≫ k = evaluation s) :
    pointToLimit s f (pointFromLimit s f k hk) = k := by
  apply pushout.hom_ext
  · change baseToLimit s f ≫ pointToLimit s f _ = baseToLimit s f ≫ k
    rw [pointToLimit_base,hk]
  · change limitBase s f ≫ pointToLimit s f _ = limitBase s f ≫ k
    rw [pointToLimit_Y]
    exact affineRingMap_affineMap _


theorem pointToLimit_stage (z : Lift s f) (P : (affinePointed s)ᵒᵖ) :
    Spec.map (pointToLimit s f z) ≫ Spec.map (stageMapToLimit s f P) ≫
      stageSchemeMap s f P = z.left := by
  let a := changedBase s f P
  let b := stageMapToLimit s f P
  let c := pointToLimit s f z
  calc
    _ = Spec.map c ≫ affineMap (Z:=Y) (a ≫ b) :=
      congrArg (fun t => Spec.map c ≫ t) (specMap_affineMap a b)
    _ = affineMap (Z:=Y) ((a ≫ b) ≫ c) := specMap_affineMap _ _
    _ = affineMap (Z:=Y) (pointMap s f z) := congrArg (affineMap (Z:=Y)) (by
      change (changedBase s f P ≫ stageMapToLimit s f P) ≫ pointToLimit s f z = pointMap s f z
      rw [stageMapToLimit_right,pointToLimit_Y])
    _ = z.left := affineMap_affineRingMap (Z:=Y) z.left


def stagePoint (P : (affinePointed s)ᵒᵖ) : Spec (.of Ω) ⟶ (stageScheme s P).left :=
  P.unop.val.left

set_option backward.isDefEq.respectTransparency false in
theorem stageRingCocone_eval (P : (affinePointed s)ᵒᵖ) :
    (affineRingCocone s).ι.app P ≫ evaluation s =
      affineRingMap (Z:=(stageScheme s P).left) (stagePoint s P) := by
  let v : (Φ s).fiber.obj (stageScheme s P) := P.unop.val
  exact evaluation_germ s v

theorem specMap_affineMap_chain {Z : Scheme.{u}} [IsAffine Z] {A B C : CommRingCat.{u}}
    (k : Γ(Z,⊤) ⟶ A) (g : A ⟶ B) (h : B ⟶ C) :
    Spec.map h ≫ Spec.map g ≫ affineMap k = affineMap ((k ≫ g) ≫ h) := by
  rw [specMap_affineMap,specMap_affineMap]

theorem pointToLimit_stageBase_ring (z : Lift s f) (P : (affinePointed s)ᵒᵖ) :
    (pushout.inl (stageBase s P.unop) f.appTop ≫ stageMapToLimit s f P) ≫
      pointToLimit s f z = affineRingMap (Z:=(stageScheme s P).left) (stagePoint s P) := by
  have h₁ := congrArg (fun h => h ≫ pointToLimit s f z) (stageMapToLimit_left s f P)
  have h₂ := Category.assoc ((affineRingCocone s).ι.app P) (baseToLimit s f) (pointToLimit s f z)
  have h₃ := congrArg (fun h => (affineRingCocone s).ι.app P ≫ h) (pointToLimit_base s f z)
  have h₄ := stageRingCocone_eval s P
  exact h₁.trans (h₂.trans (h₃.trans h₄))

theorem pointToLimit_stageBase (z : Lift s f) (P : (affinePointed s)ᵒᵖ) :
    Spec.map (pointToLimit s f z) ≫ Spec.map (stageMapToLimit s f P) ≫
      stageToEtale s f P = stagePoint s P := by
  let Z := (stageScheme s P).left
  letI hZ : IsAffine Z := stageAffine s P
  have h₁ := specMap_affineMap_chain (Z:=Z)
    (pushout.inl (stageBase s P.unop) f.appTop) (stageMapToLimit s f P) (pointToLimit s f z)
  have h₂ := congrArg (affineMap (Z:=Z)) (pointToLimit_stageBase_ring s f z P)
  have h₃ := affineMap_affineRingMap (Z:=Z) (stagePoint s P)
  exact h₁.trans (h₂.trans h₃)

end AffineLifts


section PointedLocalLifting
open IsLocalRing
open GeometricStrictHenselization EtaleHenselianLocal
set_option maxHeartbeats 40000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option backward.defeqAttrib.useBackward false
variable {C : Type u} [CommRing C] [HenselianLocalRing C] [IsSepClosed (ResidueField C)]
  (q : Spec (.of C) ⟶ Y) (k : C →+* Ω) [IsLocalHom k]
  {W : Scheme.{u}} (g : W ⟶ Y) [Etale g] (w : Spec (.of Ω) ⟶ W)
  (hw : w ≫ g = Spec.map (CommRingCat.ofHom k) ≫ q)

include hw in
theorem localPointLift : ∃ l : Spec (.of C) ⟶ W, l ≫ g = q ∧
      Spec.map (CommRingCat.ofHom k) ≫ l = w := by
  let e : CommRingCat.of (ResidueField C) ⟶ CommRingCat.of Ω := CommRingCat.ofHom (ResidueField.lift k)
  let s₀ := closedResidueMap C ≫ q
  have he' : CommRingCat.ofHom (residue C) ≫ e = CommRingCat.ofHom k :=
    CommRingCat.hom_ext (ResidueField.lift_comp_residue k)
  have he : Spec.map e ≫ closedResidueMap C = Spec.map (CommRingCat.ofHom k) :=
    (Spec.map_comp _ _).symm.trans (congrArg (fun t => Spec.map t) he')
  have hpoint : enlargedPoint s₀ e = Spec.map (CommRingCat.ofHom k) ≫ q :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ q) he)
  let V : Y.Etale := Scheme.Etale.mk g
  let w' : (Scheme.pointSmallEtale (enlargedPoint s₀ e)).fiber.obj V :=
    Over.homMk w (hw.trans hpoint.symm)
  obtain ⟨v,hv⟩ := (extendFiberPoint_bijective s₀ e V).2 w'
  obtain ⟨l,hl,hr⟩ := schemeNeighborhoodLift_exists s₀ q (𝟙 (Spec (.of (ResidueField C))))
    (by simp [s₀]) v
  refine ⟨l,hl,?_⟩
  have hv' : Spec.map e ≫ v.left = w :=
    congrArg (fun z : (Scheme.pointSmallEtale (enlargedPoint s₀ e)).fiber.obj V => z.left) hv
  have hr' : closedResidueMap C ≫ l = v.left := hr.trans (Category.id_comp _)
  have h₁ := congrArg (fun (a : Spec (.of Ω) ⟶ Spec (.of C)) => a ≫ l) he.symm
  have h₂ := Category.assoc (Spec.map e) (closedResidueMap C) l
  have h₃ := congrArg (fun a => Spec.map e ≫ a) hr'
  exact h₁.trans (h₂.trans (h₃.trans hv'))

end PointedLocalLifting


section FiniteModel
set_option maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option backward.defeqAttrib.useBackward false
open IsLocalRing HenselianFiniteAlgebra
variable [IsAffine X] [IsAffine Y] [IsFinite f] [IsAlgClosed Ω]

local instance limitAlgebra : Algebra (germRing s) (limitRing s f) := (baseToLimit s f).hom.toAlgebra

local instance limitFinite : Module.Finite (germRing s) (limitRing s f) :=
  (RingHom.finite_algebraMap).mp (baseToLimit_finite s f)

local instance evalLocal : IsLocalHom (evaluation s).hom :=
  ((local_hom_TFAE (evaluation s).hom).out 5 1).mp (by
    rw [maximalIdeal_eq_bot]
    exact evaluation_ker_eq_maximalIdeal s)

structure FiniteModel where
  n : ℕ
  d : Fin n → limitRing s f
  hd : CompleteOrthogonalIdempotents d
  localFinite : ∀ i, HenselianLocalRing ((limitRing s f) ⧸ componentIdeal (limitRing s f) d i) ∧
    Module.Finite (germRing s) ((limitRing s f) ⧸ componentIdeal (limitRing s f) d i)

def finiteModel : FiniteModel s f := Classical.choice (by
  obtain ⟨n,d,hd,hC,-⟩ := exists_finite_henselian_product (germRing s) (limitRing s f)
  exact ⟨⟨n,d,hd,hC⟩⟩)

variable (M : FiniteModel s f)

abbrev component (i : Fin M.n) := (limitRing s f) ⧸ componentIdeal (limitRing s f) M.d i
local instance componentHenselian (i : Fin M.n) : HenselianLocalRing (component s f M i) :=
  (M.localFinite i).1
local instance componentFinite (i : Fin M.n) : Module.Finite (germRing s) (component s f M i) :=
  (M.localFinite i).2
local instance componentLocalHom (i : Fin M.n) :
    IsLocalHom (algebraMap (germRing s) (component s f M i)) :=
  finiteLocal_isLocalHom (germRing s) (component s f M i)
local instance componentSepClosed (i : Fin M.n) :
    IsSepClosed (ResidueField (component s f M i)) :=
  finiteLocal_residue_isSepClosed (germRing s) (component s f M i)

abbrev componentQuotient (i : Fin M.n) :
    limitRing s f ⟶ CommRingCat.of (component s f M i) :=
  CommRingCat.ofHom (Ideal.Quotient.mk _)

def componentPoint (i : Fin M.n) : component s f M i →+* Ω :=
  (finiteLocalPoint_existsUnique (C:=component s f M i) (evaluation s).hom).choose

theorem componentPoint_base (i : Fin M.n) :
    (componentPoint s f M i).comp (algebraMap (germRing s) (component s f M i)) = (evaluation s).hom :=
  (finiteLocalPoint_existsUnique (C:=component s f M i) (evaluation s).hom).choose_spec.1

local instance componentPointLocal (i : Fin M.n) : IsLocalHom (componentPoint s f M i) :=
  finiteLocalPoint_local (evaluation s).hom _ (componentPoint_base s f M i)

def componentPointLimit (i : Fin M.n) : limitRing s f ⟶ CommRingCat.of Ω :=
  componentQuotient s f M i ≫ CommRingCat.ofHom (componentPoint s f M i)

theorem componentPointLimit_base (i : Fin M.n) :
    baseToLimit s f ≫ componentPointLimit s f M i = evaluation s := by
  ext a
  exact DFunLike.congr_fun (componentPoint_base s f M i) a

def componentLift (i : Fin M.n) : Lift s f :=
  pointFromLimit s f (componentPointLimit s f M i) (componentPointLimit_base s f M i)

theorem componentLift_surjective : Function.Surjective (componentLift s f M) := by
  intro z
  let φ := pointToLimit s f z
  have hi : ∃ i : Fin M.n, φ (M.d i) ≠ 0 := by
    by_contra! h
    have h₁ : φ (∑ i, M.d i) = 1 := by rw [M.hd.complete,map_one]
    rw [map_sum] at h₁
    simp [h] at h₁
  obtain ⟨i,hi⟩ := hi
  have he : φ (M.d i) = 1 :=
    (IsIdempotentElem.iff_eq_zero_or_one.mp ((M.hd.idem i).map φ.hom)).resolve_left hi
  have hker : componentIdeal (limitRing s f) M.d i ≤ RingHom.ker φ.hom := by
    apply Ideal.span_le.mpr
    intro a ha
    obtain rfl : a = 1 - M.d i := Set.mem_singleton_iff.mp ha
    change φ.hom (1 - M.d i) = 0
    rw [map_sub,map_one]
    exact sub_eq_zero.mpr he.symm
  let γ : component s f M i →+* Ω := Ideal.Quotient.lift _ φ.hom (fun a ha => hker ha)
  have hγ : γ.comp (algebraMap (germRing s) (component s f M i)) = (evaluation s).hom := by
    ext a
    change φ ((baseToLimit s f) a) = (evaluation s) a
    exact congrArg (fun g : germRing s ⟶ CommRingCat.of Ω => g a) (pointToLimit_base s f z)
  have hγ' : γ = componentPoint s f M i :=
    (finiteLocalPoint_existsUnique (C:=component s f M i) (evaluation s).hom).choose_spec.2 γ hγ
  have hmap : componentPointLimit s f M i = pointToLimit s f z := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change componentPoint s f M i (Ideal.Quotient.mk _ a) = φ a
    rw [← hγ']
    rfl
  refine ⟨i,?_⟩
  apply Over.OverMorphism.ext
  change affineMap (limitBase s f ≫ componentPointLimit s f M i) = z.left
  rw [hmap,pointToLimit_Y,affineMap_affineRingMap]

theorem finiteAffineLifts : Finite (Lift s f) :=
  Finite.of_surjective _ (componentLift_surjective s f (finiteModel s f))


end FiniteModel
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit

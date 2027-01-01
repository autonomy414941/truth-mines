module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGenericGraphField
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RingedSiteFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.KummerSheaf
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Localization.FractionRing
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurveGerms

/-! # EtaleGenericRingStalk

Actual geometric stalks of the generic direct image. Uses the native cofinal affine pointed diagram, ring pushouts, and their compatibility with open restriction to identify the middle stalk as the fraction ring of the genuine geometric germ.
-/

@[expose] public section
noncomputable section

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleUnitStalk
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
variable (P : X.Etaleᵒᵖ ⥤ CommRingCat.{u})
abbrev ringStalk := ((Φ s).presheafFiber (A:=CommRingCat.{u})).obj P
abbrev unitsStalk := ((Φ s).presheafFiber (A:=AddCommGrpCat.{u})).obj (P ⋙ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor)

def unitsStalkEval : unitsStalk s P ⟶ AddCommGrpCat.of (Additive (ringStalk s P)ˣ) :=
  (Φ s).presheafFiberDesc (fun V v =>
    TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map ((Φ s).toPresheafFiber V v P)) (by
      intro V W h v
      change TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map (P.map h.op) ≫
        TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map ((Φ s).toPresheafFiber V v P) =
        TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map ((Φ s).toPresheafFiber W ((Φ s).fiber.map h v) P)
      rw [← Functor.map_comp,Point.toPresheafFiber_w])

theorem unitsStalkEval_germ {V : X.Etale} (v : (Φ s).fiber.obj V) :
    (Φ s).toPresheafFiber V v (P ⋙ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor) ≫ unitsStalkEval s P =
      TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map ((Φ s).toPresheafFiber V v P) :=
  Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

theorem unitsStalkEval_val {V : X.Etale} (v : (Φ s).fiber.obj V)
    (a : (P ⋙ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor).obj (op V)) :
    (unitsStalkEval s P ((Φ s).toPresheafFiber V v (P ⋙ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor) a)).toMul.val =
      (Φ s).toPresheafFiber V v P a.toMul.val := by
  have h := congrArg (fun h => (h a).toMul.val) (unitsStalkEval_germ s P v)
  exact h

theorem unitsStalkEval_surjective : Function.Surjective (unitsStalkEval s P) := by
  intro u
  obtain ⟨V,v,a,b,ha,hb⟩ := (Φ s).toPresheafFiber_jointly_surjective₂ (P:=P)
    u.toMul.val u.toMul.inv
  have h : (Φ s).toPresheafFiber V v P (a*b) =
      (Φ s).toPresheafFiber V v P 1 := by
    rw [map_mul,ha,hb,map_one]
    exact u.toMul.val_inv
  obtain ⟨W,f,w,hw,hab⟩ := ((Φ s).toPresheafFiber_eq_iff' (P:=P)
    V v (a*b) 1).mp h
  let a' := P.map f.op a
  let b' := P.map f.op b
  have hab' : a' * b' = 1 := by simpa only [map_mul,map_one] using hab
  let u' : (P.obj (op W))ˣ := ⟨a',b',hab',by rw [mul_comm,hab']⟩
  let ua : (P ⋙ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor).obj (op W) := (show Additive ((P.obj (op W))ˣ) from Additive.ofMul u')
  refine ⟨(Φ s).toPresheafFiber W w (P ⋙ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor) ua,?_⟩
  have hv := unitsStalkEval_val s P w ua
  have htarget : (Φ s).toPresheafFiber W w P ua.toMul.val = u.toMul.val := by
    change (Φ s).toPresheafFiber W w P a' = u.toMul.val
    rw [← ConcreteCategory.comp_apply,Point.toPresheafFiber_w,hw,ha]
  have hval := hv.trans htarget
  exact congrArg Additive.ofMul (Units.ext hval)

theorem unitsStalkEval_injective : Function.Injective (unitsStalkEval s P) := by
  intro x y h
  obtain ⟨V,v,a,b,rfl,rfl⟩ := (Φ s).toPresheafFiber_jointly_surjective₂ (P:=(P ⋙ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor)) x y
  have hraw := congrArg (fun z : Additive (ringStalk s P)ˣ => z.toMul.val) h
  have hv := (unitsStalkEval_val s P v a).symm.trans (hraw.trans (unitsStalkEval_val s P v b))
  obtain ⟨W,f,w,hw,hR⟩ := ((Φ s).toPresheafFiber_eq_iff' (P:=P)
    V v a.toMul.val b.toMul.val).mp hv
  apply ((Φ s).toPresheafFiber_eq_iff' (P:=(P ⋙ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor)) V v a b).2
  refine ⟨W,f,w,hw,?_⟩
  apply congrArg Additive.ofMul
  apply Units.ext
  exact hR

def unitsStalkIso : unitsStalk s P ≅ AddCommGrpCat.of (Additive (ringStalk s P)ˣ) := by
  letI : Mono (unitsStalkEval s P) := (AddCommGrpCat.mono_iff_injective _).2 (unitsStalkEval_injective s P)
  letI : Epi (unitsStalkEval s P) := (AddCommGrpCat.epi_iff_surjective _).2 (unitsStalkEval_surjective s P)
  letI : IsIso (unitsStalkEval s P) := isIso_of_mono_of_epi _
  exact asIso (unitsStalkEval s P)
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleUnitStalk
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 60000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRingPushforward
variable {X Y : Scheme.{u}} (f : Y ⟶ X)
abbrev pullRing : X.Etaleᵒᵖ ⥤ CommRingCat.{u} :=
  (etaleBase f).op ⋙ structurePresheaf Y

def ringPullUnit : structurePresheaf X ⟶ pullRing f where
  app V := (pullback.fst V.unop.hom f).appTop
  naturality V W g := by
    change g.unop.left.appTop ≫ (pullback.fst W.unop.hom f).appTop =
      (pullback.fst V.unop.hom f).appTop ≫ ((etaleBase f).map g.unop).left.appTop
    rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop,etaleBase_map_fst]

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
abbrev pushedRingStalk := (Φ s).presheafFiber.obj (pullRing f)
abbrev germPullMap : germRing s ⟶ pushedRingStalk f s :=
  (Φ s).presheafFiber.map (ringPullUnit f)

section Affine
variable [IsAffine X] [IsAffine Y]
abbrev actualStage (P : (affinePointed s)ᵒᵖ) := (etaleBase f).obj (stageScheme s P)

def stageToSections (P : (affinePointed s)ᵒᵖ) :
    stageRing s f P ⟶ Γ((actualStage f s P).left,⊤) :=
  pushout.desc (pullback.fst (stageScheme s P).hom f).appTop
    (pullback.snd (stageScheme s P).hom f).appTop (by
      change (stageScheme s P).hom.appTop ≫ _ = _
      rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop,pullback.condition])

@[reassoc] theorem stageToSections_left (P : (affinePointed s)ᵒᵖ) :
    pushout.inl (stageBase s P.unop) f.appTop ≫ stageToSections f s P =
      (pullback.fst (stageScheme s P).hom f).appTop := pushout.inl_desc _ _ _
@[reassoc] theorem stageToSections_right (P : (affinePointed s)ᵒᵖ) :
    pushout.inr (stageBase s P.unop) f.appTop ≫ stageToSections f s P =
      (pullback.snd (stageScheme s P).hom f).appTop := pushout.inr_desc _ _ _

instance stageToSections_isIso (P : (affinePointed s)ᵒᵖ) :
    IsIso (stageToSections f s P) := by
  letI : IsAffine (stageScheme s P).left := stageAffine s P
  let h := stageIsPullback s f P
  let e := h.isoPullback
  let k : Γ((actualStage f s P).left,⊤) ⟶ stageRing s f P :=
    e.hom.appTop ≫ (Scheme.ΓSpecIso _).hom
  haveI : IsIso e.hom.appTop := by
    change IsIso (Scheme.Γ.map e.hom.op)
    infer_instance
  haveI : IsIso k := by dsimp [k]; infer_instance
  have hk : stageToSections f s P ≫ k = 𝟙 _ := by
    apply pushout.hom_ext
    · rw [stageToSections_left_assoc,Category.comp_id]
      dsimp [k]
      rw [← Scheme.Hom.comp_appTop_assoc]
      change (e.hom ≫ pullback.fst (stageScheme s P).hom f).appTop ≫ _ = _
      have he : e.hom ≫ pullback.fst (stageScheme s P).hom f = stageToEtale s f P :=
        h.isoPullback_hom_fst
      rw [he]
      exact affineRingMap_affineMap (Z:=(stageScheme s P).left) _
    · rw [stageToSections_right_assoc,Category.comp_id]
      dsimp [k]
      rw [← Scheme.Hom.comp_appTop_assoc]
      change (e.hom ≫ pullback.snd (stageScheme s P).hom f).appTop ≫ _ = _
      have he : e.hom ≫ pullback.snd (stageScheme s P).hom f = stageSchemeMap s f P :=
        h.isoPullback_hom_snd
      rw [he]
      exact affineRingMap_affineMap _
  have he : stageToSections f s P = inv k := (cancel_mono k).1 (hk.trans (IsIso.inv_hom_id k).symm)
  rw [he]
  infer_instance

abbrev affinePullDiagram :=
  (affineInclusion s).op ⋙ (Functor.Elements.π (Φ s).fiber).op ⋙ pullRing f

def affinePushDiagramIso : changedRingDiagram s f ≅ affinePullDiagram f s :=
  NatIso.ofComponents (fun P => asIso (stageToSections f s P)) (by
    intro P Q a
    let g := ((affineInclusion s).map a.unop).hom
    change (changedRingDiagram s f).map a ≫ stageToSections f s Q =
      stageToSections f s P ≫ ((etaleBase f).map g).left.appTop
    apply pushout.hom_ext
    · change pushout.inl (stageBase s P.unop) f.appTop ≫ (changedRingDiagram s f).map a ≫
        stageToSections f s Q = pushout.inl (stageBase s P.unop) f.appTop ≫
        stageToSections f s P ≫ ((etaleBase f).map g).left.appTop
      rw [stageToSections_left_assoc,← Category.assoc]
      change (pushout.inl _ _ ≫ pushout.desc _ _ _) ≫ stageToSections f s Q = _
      rw [pushout.inl_desc,Category.assoc]
      change g.left.appTop ≫ pushout.inl (stageBase s Q.unop) f.appTop ≫
        stageToSections f s Q = _
      rw [stageToSections_left f s Q]
      change g.left.appTop ≫ (pullback.fst (stageScheme s Q).hom f).appTop =
        (pullback.fst (stageScheme s P).hom f).appTop ≫ ((etaleBase f).map g).left.appTop
      rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop]
      exact congrArg (fun k : (actualStage f s Q).left ⟶ (stageScheme s P).left => k.appTop)
        (etaleBase_map_fst f g).symm
    · change pushout.inr (stageBase s P.unop) f.appTop ≫ (changedRingDiagram s f).map a ≫
        stageToSections f s Q = pushout.inr (stageBase s P.unop) f.appTop ≫
        stageToSections f s P ≫ ((etaleBase f).map g).left.appTop
      rw [stageToSections_right_assoc,← Category.assoc]
      change (_ ≫ pushout.desc _ _ _) ≫ stageToSections f s Q = _
      rw [pushout.inr_desc]
      change pushout.inr (stageBase s Q.unop) f.appTop ≫ stageToSections f s Q = _
      rw [stageToSections_right f s Q,← Scheme.Hom.comp_appTop]
      exact congrArg (fun k : (actualStage f s Q).left ⟶ Y => k.appTop)
        (etaleBase_map_snd f g).symm)

abbrev affinePullCocone : Cocone (affinePullDiagram f s) :=
  (Cocone.precompose (affinePushDiagramIso f s).inv).obj (changedRingCocone s f)

def affinePullCoconeIsColimit : IsColimit (affinePullCocone f s) :=
  (IsColimit.precomposeHomEquiv (affinePushDiagramIso f s).symm _).symm
    (changedRingCoconeIsColimit s f)

abbrev stalkCocone := (colimit.cocone
  ((Functor.Elements.π (Φ s).fiber).op ⋙ pullRing f)).whisker (affineInclusion s).op

def stalkCoconeIsColimit : IsColimit (stalkCocone f s) :=
  (Functor.Final.isColimitWhiskerEquiv (affineInclusion s).op _).symm (colimit.isColimit _)

def affinePushedRingStalkIso : pushedRingStalk f s ≅ limitRing s f :=
  (stalkCoconeIsColimit f s).coconePointUniqueUpToIso (affinePullCoconeIsColimit f s)

theorem affinePushedRingStalkIso_germ (P : (affinePointed s)ᵒᵖ) :
    stageToSections f s P ≫
      (Φ s).toPresheafFiber (stageScheme s P) P.unop.val (pullRing f) ≫
      (affinePushedRingStalkIso f s).hom = stageMapToLimit s f P := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (stalkCoconeIsColimit f s) (affinePullCoconeIsColimit f s) P
  change (Φ s).toPresheafFiber (stageScheme s P) P.unop.val (pullRing f) ≫
    (affinePushedRingStalkIso f s).hom =
      (affinePushDiagramIso f s).inv.app P ≫ stageMapToLimit s f P at h
  rw [h,← Category.assoc]
  change (affinePushDiagramIso f s).hom.app P ≫ (affinePushDiagramIso f s).inv.app P ≫
    stageMapToLimit s f P = _
  simp

theorem affinePushedRingStalkIso_base :
    germPullMap f s ≫ (affinePushedRingStalkIso f s).hom = baseToLimit s f := by
  apply (affineRingCoconeIsColimit s).hom_ext
  intro P
  change (Φ s).toPresheafFiber (stageScheme s P) P.unop.val (structurePresheaf X) ≫
    germPullMap f s ≫ (affinePushedRingStalkIso f s).hom =
      _ ≫ baseToLimit s f
  rw [← Category.assoc,Point.toPresheafFiber_naturality,Category.assoc]
  change (pullback.fst (stageScheme s P).hom f).appTop ≫ _ ≫ _ = _
  rw [← stageToSections_left,Category.assoc,affinePushedRingStalkIso_germ,stageMapToLimit_left]

end Affine
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRingPushforward
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRingPushforward
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 120000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.OpenRingPushforward
variable {X U Y : Scheme.{u}} (j : U ⟶ X) [Etale j] [Mono j]
variable (f : Y ⟶ U)
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ U)

abbrev restrictRingPresheaf (P : X.Etaleᵒᵖ ⥤ CommRingCat.{u}) :=
  (postcomposeEtale j).op ⋙ P

def restrictRingStalkIso (P : X.Etaleᵒᵖ ⥤ CommRingCat.{u}) :
    (Φ t).presheafFiber.obj (restrictRingPresheaf j P) ≅
      (Φ (t ≫ j)).presheafFiber.obj P :=
  Functor.Final.colimitIso (postPointed j t).op ((Functor.Elements.π (Φ (t ≫ j)).fiber).op ⋙ P)

@[reassoc] theorem restrictRingStalkIso_germ (P : X.Etaleᵒᵖ ⥤ CommRingCat.{u})
    (V : U.Etale) (v : (Φ t).fiber.obj V) :
    (Φ t).toPresheafFiber V v (restrictRingPresheaf j P) ≫ (restrictRingStalkIso j t P).hom =
      (Φ (t ≫ j)).toPresheafFiber ((postcomposeEtale j).obj V)
        ((postFiberIso j t).inv.app V v) P :=
  Functor.Final.ι_colimitIso_hom (postPointed j t).op
    ((Functor.Elements.π (Φ (t ≫ j)).fiber).op ⋙ P) (op ((Φ t).fiber.elementsMk V v))

def postPullbackIso (V : U.Etale) :
    pullback V.hom f ≅ pullback (V.hom ≫ j) (f ≫ j) where
  hom := pullback.lift (pullback.fst V.hom f) (pullback.snd V.hom f) (by
    rw [← Category.assoc,pullback.condition,Category.assoc])
  inv := pullback.lift (pullback.fst (V.hom ≫ j) (f ≫ j))
    (pullback.snd (V.hom ≫ j) (f ≫ j)) (by
      apply (cancel_mono j).1
      simpa [Category.assoc] using (pullback.condition
        (f:=V.hom ≫ j) (g:=f ≫ j)))
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

@[reassoc (attr:=simp)] theorem postPullbackIso_hom_fst (V : U.Etale) :
    (postPullbackIso j f V).hom ≫ pullback.fst (V.hom ≫ j) (f ≫ j) = pullback.fst V.hom f := by
  simp [postPullbackIso]

@[reassoc (attr:=simp)] theorem postPullbackIso_hom_snd (V : U.Etale) :
    (postPullbackIso j f V).hom ≫ pullback.snd (V.hom ≫ j) (f ≫ j) = pullback.snd V.hom f := by
  simp [postPullbackIso]

theorem postPullbackIso_natural {V W : U.Etale} (g : V ⟶ W) :
    ((etaleBase f).map g).left ≫ (postPullbackIso j f W).hom =
      (postPullbackIso j f V).hom ≫ ((etaleBase (f ≫ j)).map ((postcomposeEtale j).map g)).left := by
  apply pullback.hom_ext
  · rw [Category.assoc,postPullbackIso_hom_fst,etaleBase_map_fst]
    change _ = (postPullbackIso j f V).hom ≫ _ ≫ pullback.fst
      (((postcomposeEtale j).obj W).hom) (f ≫ j)
    rw [etaleBase_map_fst]
    change pullback.fst V.hom f ≫ g.left =
      (postPullbackIso j f V).hom ≫ pullback.fst (V.hom ≫ j) (f ≫ j) ≫ g.left
    rw [postPullbackIso_hom_fst_assoc j f V]
  · rw [Category.assoc,postPullbackIso_hom_snd,etaleBase_map_snd]
    change _ = (postPullbackIso j f V).hom ≫ _ ≫ pullback.snd
      (((postcomposeEtale j).obj W).hom) (f ≫ j)
    rw [etaleBase_map_snd]
    change pullback.snd V.hom f = (postPullbackIso j f V).hom ≫ pullback.snd (V.hom ≫ j) (f ≫ j)
    rw [postPullbackIso_hom_snd j f V]

def restrictPullRingIso :
    restrictRingPresheaf j (pullRing (f ≫ j)) ≅ pullRing f :=
  NatIso.ofComponents (fun V => {
    hom := (postPullbackIso j f V.unop).hom.appTop
    inv := (postPullbackIso j f V.unop).inv.appTop
    hom_inv_id := by rw [← Scheme.Hom.comp_appTop,Iso.inv_hom_id]; rfl
    inv_hom_id := by rw [← Scheme.Hom.comp_appTop,Iso.hom_inv_id]; rfl }) (by
      intro V W a
      change ((etaleBase (f ≫ j)).map ((postcomposeEtale j).map a.unop)).left.appTop ≫
        (postPullbackIso j f W.unop).hom.appTop =
        (postPullbackIso j f V.unop).hom.appTop ≫ ((etaleBase f).map a.unop).left.appTop
      rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop,postPullbackIso_natural])

def openGermComparison : germRing t ≅ germRing (t ≫ j) :=
  restrictRingStalkIso j t (structurePresheaf X)

def openPushComparison : pushedRingStalk f t ≅ pushedRingStalk (f ≫ j) (t ≫ j) :=
  ((Φ t).presheafFiber.mapIso (restrictPullRingIso j f)).symm ≪≫
    restrictRingStalkIso j t (pullRing (f ≫ j))

theorem restrictRingStalkIso_natural {P Q : X.Etaleᵒᵖ ⥤ CommRingCat.{u}} (α : P ⟶ Q) :
    (Φ t).presheafFiber.map (Functor.whiskerLeft (postcomposeEtale j).op α) ≫
      (restrictRingStalkIso j t Q).hom =
    (restrictRingStalkIso j t P).hom ≫ (Φ (t ≫ j)).presheafFiber.map α := by
  apply (Φ t).presheafFiber_hom_ext
  intro V v
  let W := (postcomposeEtale j).obj V
  let w := (postFiberIso j t).inv.app V v
  calc
    (Φ t).toPresheafFiber V v (restrictRingPresheaf j P) ≫
        (Φ t).presheafFiber.map (Functor.whiskerLeft (postcomposeEtale j).op α) ≫
        (restrictRingStalkIso j t Q).hom =
      α.app (op W) ≫ (Φ t).toPresheafFiber V v (restrictRingPresheaf j Q) ≫
        (restrictRingStalkIso j t Q).hom := by
          rw [← Category.assoc,Point.toPresheafFiber_naturality,Category.assoc]
          rfl
    _ = α.app (op W) ≫ (Φ (t ≫ j)).toPresheafFiber W w Q := by
      rw [restrictRingStalkIso_germ j t Q V v]
    _ = (Φ (t ≫ j)).toPresheafFiber W w P ≫ (Φ (t ≫ j)).presheafFiber.map α :=
      (Point.toPresheafFiber_naturality (Φ (t ≫ j)) α W w).symm
    _ = (Φ t).toPresheafFiber V v (restrictRingPresheaf j P) ≫
        (restrictRingStalkIso j t P).hom ≫ (Φ (t ≫ j)).presheafFiber.map α := by
      rw [← Category.assoc,restrictRingStalkIso_germ j t P V v]

theorem ringPullUnit_restrict :
    Functor.whiskerLeft (postcomposeEtale j).op (ringPullUnit (f ≫ j)) ≫
      (restrictPullRingIso j f).hom = ringPullUnit f := by
  apply NatTrans.ext
  funext V
  change (pullback.fst (V.unop.hom ≫ j) (f ≫ j)).appTop ≫
    (postPullbackIso j f V.unop).hom.appTop =
      (pullback.fst V.unop.hom f).appTop
  rw [← Scheme.Hom.comp_appTop,postPullbackIso_hom_fst j f V.unop]

theorem openPushComparison_base :
    germPullMap f t ≫ (openPushComparison j f t).hom =
      (openGermComparison j t).hom ≫ germPullMap (f ≫ j) (t ≫ j) := by
  have h : ringPullUnit f ≫ (restrictPullRingIso j f).inv =
    Functor.whiskerLeft (postcomposeEtale j).op (ringPullUnit (f ≫ j)) := by
    rw [← ringPullUnit_restrict j f,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  change (Φ t).presheafFiber.map (ringPullUnit f) ≫
      (Φ t).presheafFiber.map (restrictPullRingIso j f).inv ≫
      (restrictRingStalkIso j t (pullRing (f ≫ j))).hom =
    (restrictRingStalkIso j t (structurePresheaf X)).hom ≫
      (Φ (t ≫ j)).presheafFiber.map (ringPullUnit (f ≫ j))
  rw [← Functor.map_comp_assoc,h]
  exact restrictRingStalkIso_natural j t (ringPullUnit (f ≫ j))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.OpenRingPushforward
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology
open scoped nonZeroDivisors
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRingPushforward
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FractionRingPushforward
variable {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : Y ⟶ X)
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

theorem affinePushedRingFraction [IsDomain Γ(X,⊤)] [IsDomain (germRing s)]
    (hf : letI : Algebra Γ(X,⊤) Γ(Y,⊤) := f.appTop.hom.toAlgebra
      IsFractionRing Γ(X,⊤) Γ(Y,⊤))
    (hinj : Function.Injective (globalBase s))
    (hdiv : ∀ r : germRing s, r ≠ 0 → ∃ a : Γ(X,⊤), a ≠ 0 ∧ r ∣ globalBase s a) :
    letI : Algebra (germRing s) (pushedRingStalk f s) := (germPullMap f s).hom.toAlgebra
    IsFractionRing (germRing s) (pushedRingStalk f s) := by
  let A := Γ(X,⊤)
  let B := Γ(Y,⊤)
  let R := germRing s
  let L := limitRing s f
  letI : Algebra A B := f.appTop.hom.toAlgebra
  letI : Algebra A R := (globalBase s).hom.toAlgebra
  letI : Algebra R L := (baseToLimit s f).hom.toAlgebra
  letI : Algebra B L := (limitBase s f).hom.toAlgebra
  letI : Algebra A L := ((globalBase s ≫ baseToLimit s f).hom).toAlgebra
  letI : IsScalarTower A R L := by
    apply IsScalarTower.of_algebraMap_eq'
    rfl
  letI : IsScalarTower A B L := by
    apply IsScalarTower.of_algebraMap_eq'
    exact congrArg CommRingCat.Hom.hom (pushout.condition (f:=globalBase s) (g:=f.appTop))
  letI : IsFractionRing A B := hf
  have hp : Algebra.IsPushout A R B L := CommRingCat.isPushout_iff_isPushout.mp
    (IsPushout.of_hasPushout (globalBase s) f.appTop)
  let M : Submonoid R := Algebra.algebraMapSubmonoid R A⁰
  have hloc : IsLocalization M L := (Algebra.isLocalization_iff_isPushout A⁰ B).mpr hp
  have hle : M ≤ R⁰ := by
    rintro _ ⟨a,ha,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ hinj).2 (mem_nonZeroDivisors_iff_ne_zero.mp ha))
  letI : IsFractionRing R L := (IsLocalization.iff_of_le_of_exists_dvd (S:=L) M R⁰ hle
    (fun r hr => by
      obtain ⟨a,ha,hra⟩ := hdiv r (mem_nonZeroDivisors_iff_ne_zero.mp hr)
      exact ⟨globalBase s a,⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr ha,rfl⟩,hra⟩)).1 hloc
  letI : Algebra R (pushedRingStalk f s) := (germPullMap f s).hom.toAlgebra
  let e : pushedRingStalk f s ≃ₐ[R] L :=
    { (affinePushedRingStalkIso f s).commRingCatIsoToRingEquiv with
      commutes' r := congrArg (fun m : germRing s ⟶ limitRing s f => m r)
        (affinePushedRingStalkIso_base f s) }
  exact IsLocalization.isLocalization_of_algEquiv R⁰ e.symm
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FractionRingPushforward
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology IsLocalRing TopologicalSpace Order
open scoped nonZeroDivisors
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRingPushforward TruthMines.Core.AlgebraicGeometry.EtaleMotives.OpenRingPushforward TruthMines.Core.AlgebraicGeometry.EtaleMotives.FractionRingPushforward
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 120000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGenericStalk
variable (X : Scheme.{u}) [IsIntegral X]

variable {X}
variable (U : X.Opens) [Nonempty U]
abbrev ηU : ChowPush.genericSpec X ⟶ U :=
  U.fromSpecStalkOfMem (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U)))

theorem genericInclusion_fac : ηU U ≫ U.ι = ChowPush.genericMap X :=
  Scheme.Opens.fromSpecStalkOfMem_ι _ _ _

theorem genericInOpen_appTop :
    (ηU U).appTop ≫ (Scheme.ΓSpecIso (X.presheaf.stalk (genericPoint X))).hom =
      U.topIso.hom ≫ X.germToFunctionField U := by
  apply Spec.map_injective
  rw [Spec.map_comp,Spec.map_comp,SpecMap_ΓSpecIso_hom,← Scheme.toSpecΓ_naturality]
  have h := Scheme.Opens.fromSpecStalkOfMem_toSpecΓ U (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U)))
  change ηU U ≫ U.toScheme.toSpecΓ ≫ Spec.map U.topIso.inv = Spec.map (X.germToFunctionField U) at h
  apply (cancel_mono (Spec.map U.topIso.inv)).1
  rw [Category.assoc,h,Category.assoc,← Spec.map_comp,Iso.inv_hom_id,Spec.map_id,Category.comp_id]

theorem genericInOpen_fraction (hU : IsAffineOpen U) :
    letI : Algebra Γ(U.toScheme,⊤) Γ(ChowPush.genericSpec X,⊤) := (ηU U).appTop.hom.toAlgebra
    IsFractionRing Γ(U.toScheme,⊤) Γ(ChowPush.genericSpec X,⊤) := by
  let A := Γ(U.toScheme,⊤)
  let A₀ := Γ(X,U)
  let B := Γ(ChowPush.genericSpec X,⊤)
  let K := X.functionField
  let E : A ≃+* A₀ := U.topIso.commRingCatIsoToRingEquiv
  letI : Algebra A K := ((X.germToFunctionField U).hom.comp E.toRingHom).toAlgebra
  haveI : IsFractionRing A K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S:=K) E.symm).mp (functionField_isFractionRing_of_isAffineOpen X U hU)
  letI : Algebra A B := (ηU U).appTop.hom.toAlgebra
  let e : B ≃ₐ[A] K :=
    { (Scheme.ΓSpecIso (X.presheaf.stalk (genericPoint X))).commRingCatIsoToRingEquiv with
      commutes' a := congrArg (fun g : A ⟶ X.presheaf.stalk (genericPoint X) => g a) (genericInOpen_appTop U) }
  exact IsFractionRing.of_algEquiv e.symm

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
variable [_root_.AlgebraicGeometry.IsNoetherian X]
  (hd : krullDim X = 1) (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))

include hd hreg in
theorem curveStalkFieldOrDvr (x : X) :
    IsField (X.presheaf.stalk x) ∨ IsDiscreteValuationRing (X.presheaf.stalk x) := by
  by_cases hx : x = genericPoint X
  · subst x
    exact Or.inl (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.stalk_generic_field (X:=X))
  · exact Or.inr (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.stalk_dvr hd hreg hx)

include hd hreg in
theorem geometricGermDomain : IsDomain (germRing s) := by
  rcases curveStalkFieldOrDvr hd hreg (underlyingPoint s) with hf | hv
  · letI : Field (germRing s) := (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.geometricGermField s hf).toField
    infer_instance
  · exact (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.geometricGermDvr s hv).choose

include hd hreg in
theorem genericPushedRingFraction :
    letI : Algebra (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
      (germPullMap (ChowPush.genericMap X) s).hom.toAlgebra
    IsFractionRing (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) := by
  obtain ⟨U',hU,hx,-⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show underlyingPoint s ∈ (⊤ : X.Opens) by trivial)
  let U : X.Opens := U'
  letI : Nonempty U := ⟨⟨underlyingPoint s,hx⟩⟩
  letI : IsAffine U.toScheme := hU
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let t := IsOpenImmersion.lift U.ι s (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p,rfl⟩
    rw [show p = closedPoint Ω from Subsingleton.elim _ _]
    exact hx)
  have ht : t ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  have hx' : U.ι (underlyingPoint t) = underlyingPoint s :=
    congrArg (fun k : Spec (.of Ω) ⟶ X => k (closedPoint Ω)) ht
  let xU : U := underlyingPoint t
  let e := (U.stalkIso xU).commRingCatIsoToRingEquiv
  have hlocal : IsField (U.toScheme.presheaf.stalk (underlyingPoint t)) ∨
      IsDiscreteValuationRing (U.toScheme.presheaf.stalk (underlyingPoint t)) := by
    have h := curveStalkFieldOrDvr hd hreg xU.val
    rcases h with hf | hv
    · exact Or.inl (e.toMulEquiv.isField hf)
    · letI : IsDiscreteValuationRing (X.presheaf.stalk xU.val) := hv
      exact Or.inr (IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm)
  letI : IsDomain (germRing t) := by
    rcases hlocal with hf | hv
    · letI : Field (germRing t) := (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.geometricGermField t hf).toField
      infer_instance
    · exact (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.geometricGermDvr t hv).choose
  letI : Algebra (germRing t) (pushedRingStalk (ηU U) t) := (germPullMap (ηU U) t).hom.toAlgebra
  haveI : IsFractionRing (germRing t) (pushedRingStalk (ηU U) t) :=
    affinePushedRingFraction (ηU U) t (genericInOpen_fraction U hU)
      (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.affineGlobalBase_injective t)
      (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.affineGlobalBase_divisible t hlocal)
  clear hx'
  rw [← ht,← genericInclusion_fac U]
  let R := germRing (t ≫ U.ι)
  let P := pushedRingStalk (ηU U ≫ U.ι) (t ≫ U.ι)
  let er := (openGermComparison U.ι t).commRingCatIsoToRingEquiv
  let ep := (openPushComparison U.ι (ηU U) t).commRingCatIsoToRingEquiv
  letI : Algebra R (pushedRingStalk (ηU U) t) :=
    ((algebraMap (germRing t) (pushedRingStalk (ηU U) t)).comp er.symm.toRingHom).toAlgebra
  haveI : IsFractionRing R (pushedRingStalk (ηU U) t) :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S:=pushedRingStalk (ηU U) t) er).mp inferInstance
  letI : Algebra R P := (germPullMap (ηU U ≫ U.ι) (t ≫ U.ι)).hom.toAlgebra
  let eP : pushedRingStalk (ηU U) t ≃ₐ[R] P :=
    { ep with
      commutes' r := by
        have h := congrArg (fun q : germRing t ⟶ P => q (er.symm r))
          (openPushComparison_base U.ι (ηU U) t)
        change ep (germPullMap (ηU U) t (er.symm r)) =
          germPullMap (ηU U ≫ U.ι) (t ≫ U.ι) (er (er.symm r)) at h
        rw [er.apply_symm_apply] at h
        exact h }
  exact IsFractionRing.of_algEquiv eP
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGenericStalk
end

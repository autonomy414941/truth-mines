module

public import TruthMines.Core.CategoryTheory.LocalizationShriek
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Extension by zero on the small étale site

For every étale morphism j : U → X, the actual category of schemes
étale over U is identified with the localization of X's small étale
site at j. The induced coproduct extension of presheaves and its
sheafification give the genuine left adjoint j! of étale restriction.
It takes short exact sequences to short exact sequences and its stalk
at a geometric point of X is the coproduct of the original stalks
at every lift of that same point to U.

Reference: Stacks Project Definition 59.70.1(2) (tag 03S3), its
displayed presheaf formula in Section 59.70, and Proposition 59.70.3
(tag 03S5), with the native germ construction.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped ZeroObject
noncomputable section
universe u

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open _root_.AlgebraicGeometry
open TruthMines.Core.CategoryTheory.LocalizationShriek
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Etale

variable {X U : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- The existing Mathlib functor that regards an étale scheme over U as étale over X. -/
abbrev postcomposeEtale : U.Etale ⥤ X.Etale :=
  MorphismProperty.Over.map ⊤ (show Etale j from inferInstance)

/-- Regard an object over U as an arrow to U in the small étale site of X. -/
abbrev etaleToSlice : U.Etale ⥤ Over (Scheme.Etale.mk j) where
  obj V := Over.mk (MorphismProperty.Over.homMk V.hom rfl : (postcomposeEtale j).obj V ⟶ Scheme.Etale.mk j)
  map {V W} f := Over.homMk ((postcomposeEtale j).map f) (by
    apply MorphismProperty.Over.Hom.ext
    exact MorphismProperty.Over.w f)
  map_id V := by ext; rfl
  map_comp f g := by ext; rfl

/-- An arrow to U in the small étale site is itself étale over U. -/
abbrev sliceToEtale : Over (Scheme.Etale.mk j) ⥤ U.Etale where
  obj W := Scheme.Etale.mk W.hom.left
  map {V W} f := MorphismProperty.Over.homMk f.left.left (by
    exact congrArg (fun k => k.left) (Over.w f))
  map_id V := by apply MorphismProperty.Over.Hom.ext; rfl
  map_comp f g := by apply MorphismProperty.Over.Hom.ext; rfl

/-- The small étale category of U is the slice at the actual object U over X. -/
abbrev etaleSliceEquiv : U.Etale ≌ Over (Scheme.Etale.mk j) where
  functor := etaleToSlice j
  inverse := sliceToEtale j
  unitIso := NatIso.ofComponents (fun V =>
    MorphismProperty.Over.isoMk (Iso.refl _) (by simp [etaleToSlice, sliceToEtale]))
  counitIso := NatIso.ofComponents (fun W =>
    Over.isoMk (MorphismProperty.Over.isoMk (Iso.refl _) (by
      simpa using (MorphismProperty.Over.w W.hom).symm)) (by
      apply MorphismProperty.Over.Hom.ext
      change (𝟙 _) ≫ W.hom.left = W.hom.left
      simp))
  functor_unitIso_comp V := by
    apply Over.OverMorphism.ext
    apply MorphismProperty.Over.Hom.ext
    change (𝟙 V.left) ≫ 𝟙 V.left = 𝟙 V.left
    simp

instance : (sliceToEtale j).IsEquivalence := (etaleSliceEquiv j).isEquivalence_inverse
instance : (etaleToSlice j).IsEquivalence := (etaleSliceEquiv j).isEquivalence_functor

instance sliceDenseInverse :
    (sliceToEtale j).IsDenseSubsite (X.smallEtaleTopology.over (Scheme.Etale.mk j))
      U.smallEtaleTopology where
  functorPushforward_mem_iff {V S} := by
    obtain ⟨ι, W, f, rfl⟩ := S.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_apply, Sieve.functorPushforward_ofArrows,
      Scheme.ofArrows_mem_smallEtaleTopology_iff, Scheme.ofArrows_mem_smallEtaleTopology_iff]
    rfl

instance sliceDense :
    (etaleToSlice j).IsDenseSubsite U.smallEtaleTopology
      (X.smallEtaleTopology.over (Scheme.Etale.mk j)) where
  functorPushforward_mem_iff {V S} := by
    obtain ⟨ι, W, f, rfl⟩ := S.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_apply, Sieve.functorPushforward_ofArrows,
      Scheme.ofArrows_mem_smallEtaleTopology_iff, Scheme.ofArrows_mem_smallEtaleTopology_iff]
    rfl

/-- The sheaf-category equivalence induced by the étale site equivalence. -/
abbrev etaleSliceSheafEquiv :=
  (etaleSliceEquiv j).sheafCongr U.smallEtaleTopology
    (X.smallEtaleTopology.over (Scheme.Etale.mk j)) Ab.{u}

instance : (etaleToSlice j).IsContinuous U.smallEtaleTopology
    (X.smallEtaleTopology.over (Scheme.Etale.mk j)) := inferInstance

instance : (sliceToEtale j).IsContinuous (X.smallEtaleTopology.over (Scheme.Etale.mk j))
    U.smallEtaleTopology := inferInstance

def sliceCompIso : etaleToSlice j ⋙ Over.forget (Scheme.Etale.mk j) ≅ postcomposeEtale j :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp)

instance : (postcomposeEtale j).IsContinuous U.smallEtaleTopology X.smallEtaleTopology :=
  Functor.isContinuous_comp' (sliceCompIso j) U.smallEtaleTopology
    (X.smallEtaleTopology.over (Scheme.Etale.mk j)) X.smallEtaleTopology

/-- Extension by zero on the actual small étale sites for any étale scheme morphism. -/
abbrev etaleExtensionByZero : Sheaf U.smallEtaleTopology Ab.{u} ⥤ Sheaf X.smallEtaleTopology Ab.{u} :=
  (etaleSliceSheafEquiv j).functor ⋙ extensionByZero (Scheme.Etale.mk j) X.smallEtaleTopology

instance : (etaleToSlice j ⋙ Over.forget (Scheme.Etale.mk j)).IsContinuous
    U.smallEtaleTopology X.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ U.smallEtaleTopology
    (X.smallEtaleTopology.over (Scheme.Etale.mk j)) X.smallEtaleTopology

def sliceRestrictIso :
    (etaleSliceSheafEquiv j).inverse ≅ (etaleToSlice j).sheafPushforwardContinuous Ab.{u}
      U.smallEtaleTopology (X.smallEtaleTopology.over (Scheme.Etale.mk j)) :=
  NatIso.ofComponents (fun _ => ObjectProperty.isoMk _ (Iso.refl _)) (by
    intros; ext : 1; rfl)

/-- The presheaf of abelian groups before sheafification, with summands indexed by lifts over U. -/
abbrev etalePresheafExtension (F : U.Etaleᵒᵖ ⥤ Ab.{u}) : X.Etaleᵒᵖ ⥤ Ab.{u} :=
  presheafExtension (Scheme.Etale.mk j) ((sliceToEtale j).op ⋙ F)

/-- The explicit coproduct formula of Stacks Project, equation 59.70.1.1. -/
lemma etalePresheafExtension_obj (F : U.Etaleᵒᵖ ⥤ Ab.{u}) (V : X.Etale) :
    (etalePresheafExtension j F).obj (op V) =
      ∐ (fun f : V ⟶ Scheme.Etale.mk j => F.obj (op (Scheme.Etale.mk f.left))) := rfl

/-- The sheaf extension really is sheafification of the displayed coproduct presheaf. -/
lemma etaleExtensionByZero_obj (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    (etaleExtensionByZero j).obj F =
      (presheafToSheaf X.smallEtaleTopology Ab.{u}).obj (etalePresheafExtension j F.obj) := rfl

/-- The left adjunction with actual étale restriction (Stacks 59.70.1). -/
def etaleExtensionAdjunction : etaleExtensionByZero j ⊣
    (postcomposeEtale j).sheafPushforwardContinuous Ab.{u} U.smallEtaleTopology X.smallEtaleTopology :=
  ((etaleSliceSheafEquiv j).toAdjunction.comp (extensionByZeroAdjunction (Scheme.Etale.mk j) X.smallEtaleTopology)).ofNatIsoRight
    (Functor.isoWhiskerLeft _ (sliceRestrictIso j) ≪≫
      ((etaleToSlice j).sheafPushforwardContinuousComp Ab.{u} U.smallEtaleTopology
        (X.smallEtaleTopology.over (Scheme.Etale.mk j)) X.smallEtaleTopology
        (G := Over.forget (Scheme.Etale.mk j))) ≪≫
      Functor.sheafPushforwardContinuousIso (sliceCompIso j).symm _ _ _)

instance : PreservesFiniteLimits (etaleExtensionByZero j) := inferInstance
instance : (etaleExtensionByZero j).IsLeftAdjoint := (etaleExtensionAdjunction j).isLeftAdjoint
instance : PreservesFiniteColimits (etaleExtensionByZero j) := inferInstance

/-- Extension by zero preserves native short exact sequences for every étale morphism (Stacks 59.70.3). -/
theorem etaleExtension_shortExact (S : ShortComplex (Sheaf U.smallEtaleTopology Ab.{u}))
    (h : S.ShortExact) : (S.map (etaleExtensionByZero j)).ShortExact :=
  h.map_of_exact (etaleExtensionByZero j)

section GeometricPoint

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

/-- The genuine set of lifts of a geometric point to the étale scheme U. -/
abbrev geometricLift := (Scheme.pointSmallEtale s).fiber.obj (Scheme.Etale.mk j)

/-- The corresponding localization point on the slice site. -/
abbrev slicePoint (x : geometricLift j s) := (Scheme.pointSmallEtale s).over x

/-- The genuine geometric point on the small étale site of U. -/
abbrev upstairsPoint (x : geometricLift j s) : U.smallEtaleTopology.Point.{u} :=
  Scheme.pointSmallEtale (show Spec (.of Ω) ⟶ U from x.left)

/-- The localization point agrees with the actual geometric point upstairs: composition to U splits the underlying scheme morphisms over X. -/
def liftFiberIso (x : geometricLift j s) :
    etaleToSlice j ⋙ (slicePoint j s x).fiber ≅ (upstairsPoint j s x).fiber :=
  NatIso.ofComponents (fun V => Equiv.toIso
    { toFun := fun a => Over.homMk a.val.left (by
        have ha := (FunctorToTypes.mem_fromOverSubfunctor_iff
          (Scheme.pointSmallEtale s).fiber x a.val).1 a.prop
        exact congrArg (fun k : (Over.mk s : Over X) ⟶ Over.mk j => k.left) ha)
      invFun := fun b => ⟨Over.homMk b.left (by
        change b.left ≫ (V.hom ≫ j) = s
        have hb : b.left ≫ V.hom = x.left := Over.w b
        have hx : x.left ≫ j = s := Over.w x
        rw [← Category.assoc, hb, hx]), by
          rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
          apply Over.OverMorphism.ext
          exact Over.w b⟩
      left_inv := by
        intro a
        apply Subtype.ext
        apply Over.OverMorphism.ext
        rfl
      right_inv := by
        intro b
        apply Over.OverMorphism.ext
        rfl }) (by
    intro V W f
    apply ConcreteCategory.hom_ext
    intro a
    apply Over.OverMorphism.ext
    rfl)

/-- The geometric fiber identification gives the corresponding map of product-valued skyscraper presheaves. -/
def skyPresheafIso (x : geometricLift j s) (M : Ab.{u}) :
    (etaleToSlice j).op ⋙ (slicePoint j s x).skyscraperPresheaf M ≅
      (upstairsPoint j s x).skyscraperPresheaf M := by
  change (etaleToSlice j).op ⋙ ((slicePoint j s x).fiber.op ⋙ piConst.obj M) ≅
    (upstairsPoint j s x).fiber.op ⋙ piConst.obj M
  exact (Functor.associator (etaleToSlice j).op (slicePoint j s x).fiber.op (piConst.obj M)).symm ≪≫
    Functor.isoWhiskerRight (NatIso.op (liftFiberIso j s x).symm) (piConst.obj M)

/-- The skyscraper comparison as a natural isomorphism of sheaf-valued functors. -/
def skyIso (x : geometricLift j s) :
    (slicePoint j s x).skyscraperSheafFunctor (A := Ab.{u}) ⋙ (etaleSliceSheafEquiv j).inverse ≅
      (upstairsPoint j s x).skyscraperSheafFunctor :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (skyPresheafIso j s x M)) (by
    intro M N f
    ext : 1
    apply NatTrans.ext
    funext V
    apply Pi.hom_ext
    intro t
    simp [skyPresheafIso, piConst])

/-- Take left adjoint mates of the skyscraper comparison to identify the genuine stalk functors. -/
def sliceStalkIso (x : geometricLift j s) :
    (etaleSliceSheafEquiv j).functor ⋙ (slicePoint j s x).sheafFiber (A := Ab.{u}) ≅
      (upstairsPoint j s x).sheafFiber :=
  ((conjugateIsoEquiv
      ((etaleSliceSheafEquiv j).toAdjunction.comp (slicePoint j s x).skyscraperSheafAdjunction)
      (upstairsPoint j s x).skyscraperSheafAdjunction).symm
    (skyIso j s x)).symm

private lemma skyUnitAt {C : Type*} [Category.{u} C]
    {J : GrothendieckTopology C} (Φ : J.Point.{u})
    (F : Sheaf J Ab.{u}) (V : C) (y : Φ.fiber.obj V) :
    (Φ.skyscraperSheafAdjunction.unit.app F).hom.app (op V) ≫
      Pi.π (fun _ : Φ.fiber.obj V => Φ.sheafFiber.obj F) y =
      Φ.toPresheafFiber V y F.obj := by
  have h : Φ.skyscraperSheafAdjunction.homEquiv F (Φ.sheafFiber.obj F) (𝟙 _) =
      Φ.skyscraperSheafAdjunction.unit.app F := by simp [Adjunction.homEquiv_unit]
  rw [← h]
  erw [Φ.skyscraperSheafAdjunction_homEquiv_apply_hom,
    Φ.skyscraperPresheafHomEquiv_app_π]
  exact Category.comp_id _

private lemma skyIso_inv_projection (x : geometricLift j s) (M : Ab.{u})
    (V : U.Etale) (a : (slicePoint j s x).fiber.obj ((etaleToSlice j).obj V)) :
    ((skyIso j s x).inv.app M).hom.app (op V) ≫
        Pi.π (fun _ : (slicePoint j s x).fiber.obj ((etaleToSlice j).obj V) => M) a =
      Pi.π (fun _ : (upstairsPoint j s x).fiber.obj V => M)
        ((liftFiberIso j s x).hom.app V a) := by
  simp [skyIso, skyPresheafIso, piConst]

/-- The stalk comparison sends actual germs to the same germs upstairs.
The unit of the slice equivalence provides the canonical identification of
the neighborhood values. -/
lemma sliceStalkIso_germ (x : geometricLift j s) (F : Sheaf U.smallEtaleTopology Ab.{u})
    (V : U.Etale) (a : (slicePoint j s x).fiber.obj ((etaleToSlice j).obj V)) :
    ((etaleSliceSheafEquiv j).unitIso.hom.app F).hom.app (op V) ≫
      (slicePoint j s x).toPresheafFiber ((etaleToSlice j).obj V) a
        ((etaleSliceSheafEquiv j).functor.obj F).obj ≫ (sliceStalkIso j s x).hom.app F =
      (upstairsPoint j s x).toPresheafFiber V ((liftFiberIso j s x).hom.app V a) F.obj := by
  have h := unit_conjugateEquiv_symm (upstairsPoint j s x).skyscraperSheafAdjunction
    ((etaleSliceSheafEquiv j).toAdjunction.comp (slicePoint j s x).skyscraperSheafAdjunction)
    (skyIso j s x).inv F
  have q := congrArg (fun f => f.hom.app (op V)) h
  have q' :
      ((upstairsPoint j s x).skyscraperSheafAdjunction.unit.app F).hom.app (op V) ≫
        ((skyIso j s x).inv.app ((upstairsPoint j s x).sheafFiber.obj F)).hom.app (op V) =
      ((etaleSliceSheafEquiv j).unitIso.hom.app F).hom.app (op V) ≫
        ((slicePoint j s x).skyscraperSheafAdjunction.unit.app
          ((etaleSliceSheafEquiv j).functor.obj F)).hom.app (op ((etaleToSlice j).obj V)) ≫
        ((slicePoint j s x).skyscraperSheafFunctor.map ((sliceStalkIso j s x).hom.app F)).hom.app
          (op ((etaleToSlice j).obj V)) := by
    exact q
  have q'' := congrArg (fun z => z ≫ Pi.π
    (fun _ : (slicePoint j s x).fiber.obj ((etaleToSlice j).obj V) =>
      (upstairsPoint j s x).sheafFiber.obj F) a) q'
  simp only [Category.assoc] at q''
  rw [skyIso_inv_projection, skyUnitAt] at q''
  change _ = _ ≫ _ ≫ Limits.Pi.map (fun _ => (sliceStalkIso j s x).hom.app F) ≫ _ at q''
  erw [Limits.Pi.map_π, reassoc_of% skyUnitAt (slicePoint j s x) ((etaleSliceSheafEquiv j).functor.obj F) ((etaleToSlice j).obj V) a] at q''
  simpa only [Category.assoc] using q''.symm

/-- The formula for the stalk at a geometric point as the coproduct of the stalks at all its lifts (Stacks 59.70.3). -/
def etaleStalkIso (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((etaleExtensionByZero j).obj F) ≅
      ∐ (fun x : geometricLift j s => (upstairsPoint j s x).sheafFiber.obj F) :=
  sheafStalkIso (Scheme.Etale.mk j) (Scheme.pointSmallEtale s)
      ((etaleSliceSheafEquiv j).functor.obj F) ≪≫
    Sigma.mapIso (fun x => (sliceStalkIso j s x).app F)

/-- The geometric stalk formula is natural in the abelian sheaf. -/
lemma etaleStalkIso_natural {F G : Sheaf U.smallEtaleTopology Ab.{u}} (a : F ⟶ G) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((etaleExtensionByZero j).map a) ≫ (etaleStalkIso j s G).hom =
      (etaleStalkIso j s F).hom ≫ Limits.Sigma.map (fun x : geometricLift j s =>
        (upstairsPoint j s x).sheafFiber.map a) := by
  simp only [etaleStalkIso, Iso.trans_hom, Category.assoc]
  have h := sheafStalkIso_natural (Scheme.Etale.mk j) (Scheme.pointSmallEtale s)
    ((etaleSliceSheafEquiv j).functor.map a)
  erw [reassoc_of% h]
  congr 1
  apply Sigma.hom_ext
  intro x
  simp only [Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc, Sigma.ι_mapIso_hom_assoc, Sigma.ι_mapIso_hom]
  exact (reassoc_of% (sliceStalkIso j s x).hom.naturality a) _

/-- The indexing type is exactly scheme morphisms from the same geometric spectrum that compose to the specified point. -/
def geometricLiftEquiv :
    geometricLift j s ≃ {t : Spec (.of Ω) ⟶ U // t ≫ j = s} where
  toFun x := ⟨x.left, Over.w x⟩
  invFun t := Over.homMk t.val t.prop
  left_inv x := by apply Over.OverMorphism.ext; rfl
  right_inv t := by apply Subtype.ext; rfl

/-- Stalk formula with the lifts written as the actual subtype of scheme morphisms. -/
def etaleStalkFormula (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((etaleExtensionByZero j).obj F) ≅
      ∐ (fun t : {t : Spec (.of Ω) ⟶ U // t ≫ j = s} =>
        (Scheme.pointSmallEtale t.val).sheafFiber.obj F) :=
  etaleStalkIso j s F ≪≫ Sigma.reindex (geometricLiftEquiv j s)
    (fun t => (Scheme.pointSmallEtale t.val).sheafFiber.obj F)

lemma geometricLift_subsingleton [Mono j] : Subsingleton (geometricLift j s) where
  allEq a b := by
    apply Over.OverMorphism.ext
    apply (cancel_mono j).1
    exact (Over.w a).trans (Over.w b).symm

/-- For a monomorphic étale morphism, the stalk at a point with a lift equals the original stalk at that lift. -/
def etaleStalkAtLift [Mono j] (x : geometricLift j s) (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((etaleExtensionByZero j).obj F) ≅
      (upstairsPoint j s x).sheafFiber.obj F := by
  letI : Unique (geometricLift j s) :=
    ⟨⟨x⟩, fun y => (geometricLift_subsingleton j s).allEq y x⟩
  exact etaleStalkIso j s F ≪≫ coproductUniqueIso
    (fun t : geometricLift j s => (upstairsPoint j s t).sheafFiber.obj F)

lemma geometricLift_empty (h : s default ∉ Set.range j) : IsEmpty (geometricLift j s) :=
  ⟨fun x => h ⟨(show Spec (.of Ω) ⟶ U from x.left) default, by
    have hx : x.left ≫ j = s := Over.w x
    rw [← Scheme.Hom.comp_apply, hx]⟩⟩

/-- At any geometric point outside the image, extension by zero has zero stalk. -/
def etaleStalkOutside (F : Sheaf U.smallEtaleTopology Ab.{u})
    (h : s default ∉ Set.range j) :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((etaleExtensionByZero j).obj F) ≅ 0 := by
  letI : IsEmpty (geometricLift j s) := geometricLift_empty j s h
  have h0 : IsInitial (∐ (fun x : geometricLift j s => (upstairsPoint j s x).sheafFiber.obj F)) :=
    IsInitial.ofUniqueHom (fun _ => Sigma.desc fun x => isEmptyElim x)
      (fun _ _ => Sigma.hom_ext _ _ fun x => isEmptyElim x)
  exact etaleStalkIso j s F ≪≫ h0.uniqueUpToIso (HasZeroObject.zeroIsInitial (C := Ab.{u}))

end GeometricPoint
end Etale
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero

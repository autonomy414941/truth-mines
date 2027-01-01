module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedImmersionDirectImage
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
public import TruthMines.Core.CategoryTheory.PointInverseImage
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Open immersions and the adjunctions of étale restriction

Restriction at a genuine point of an open subscheme has the original
stalk at the composite point, with its specified germ map. The actual
unit for extension by zero and the counit for direct image identify the
restriction of those sheaves with the original sheaf. Extension by
zero is fully faithful and characterized by zero stalks off the open
image. These are the abelian-sheaf statements of Stacks, Lemma 59.70.4
(tag 0F70).
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open scoped ZeroObject
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
section PointedRestriction
variable {X U : Scheme.{u}} (j : U ⟶ X) [Etale j] [Mono j]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ U)

/-- Identify actual point fibers under postcomposition by a monomorphic étale morphism. -/
def postFiberIso :
    postcomposeEtale j ⋙ (Scheme.pointSmallEtale (t ≫ j)).fiber ≅ (Scheme.pointSmallEtale t).fiber :=
  NatIso.ofComponents (fun V => Equiv.toIso
    { toFun := fun a => Over.homMk a.left (by
        apply (cancel_mono j).1
        exact (Category.assoc _ _ _).trans (Over.w a))
      invFun := fun b => Over.homMk b.left (by
        change b.left ≫ (V.hom ≫ j) = t ≫ j
        have hb : b.left ≫ V.hom = t := Over.w b
        rw [← Category.assoc, hb])
      left_inv := by intro a; apply Over.OverMorphism.ext; rfl
      right_inv := by intro a; apply Over.OverMorphism.ext; rfl }) (by
    intro V W f
    apply ConcreteCategory.hom_ext
    intro a
    apply Over.OverMorphism.ext
    rfl)

def postPointed :
    (Scheme.pointSmallEtale t).fiber.Elements ⥤
     (Scheme.pointSmallEtale (t ≫ j)).fiber.Elements :=
  (postFiberIso j t).inv.mapElements ⋙ Functor.Elements.precomp
    (postcomposeEtale j) (Scheme.pointSmallEtale (t ≫ j)).fiber

private def baseCounit (V : (Scheme.pointSmallEtale (t ≫ j)).fiber.Elements) :
    CostructuredArrow (postPointed j t) V := by
  let W := (pointedBase j t).obj V
  let a : (postPointed j t).obj W ⟶ V := ⟨
    MorphismProperty.Over.homMk (pullback.fst V.obj.hom j) (by
      change pullback.fst V.obj.hom j ≫ V.obj.hom = pullback.snd V.obj.hom j ≫ j
      exact pullback.condition) (by simp), by
    apply Over.OverMorphism.ext
    change pullback.lift V.val.left t (Over.w V.val) ≫ pullback.fst V.obj.hom j = V.val.left
    simp⟩
  exact CostructuredArrow.mk a

private def toBaseCounit {V : (Scheme.pointSmallEtale (t ≫ j)).fiber.Elements}
    (Q : CostructuredArrow (postPointed j t) V) :
    Q ⟶ baseCounit j t V := by
  let a : Q.left.obj.left ⟶ V.obj.left := Q.hom.hom.left
  have ha : a ≫ V.obj.hom = Q.left.obj.hom ≫ j := MorphismProperty.Over.w Q.hom.hom
  let b := pullback.lift a Q.left.obj.hom ha
  let f : Q.left ⟶ (pointedBase j t).obj V := ⟨
    MorphismProperty.Over.homMk b (by change b ≫ pullback.snd V.obj.hom j = Q.left.obj.hom; simp [b]) (by simp), by
    apply Over.OverMorphism.ext
    change Q.left.val.left ≫ b = pullback.lift V.val.left t (Over.w V.val)
    apply pullback.hom_ext
    · have h : Q.left.val.left ≫ a = V.val.left := congrArg Over.Hom.left Q.hom.map_val
      simpa [b] using h
    · have h : Q.left.val.left ≫ Q.left.obj.hom = t := Over.w Q.left.val
      simpa [b] using h⟩
  refine CostructuredArrow.homMk f ?_
  apply Functor.Elements.hom_ext
  apply MorphismProperty.Over.Hom.ext
  change b ≫ pullback.fst V.obj.hom j = a
  simp [b]

/-- Pointed étale restriction is initial because every neighborhood has a universal base-change neighborhood above it. -/
instance : (postPointed j t).Initial where
  out V := by
    let C := baseCounit j t V
    let : Nonempty (CostructuredArrow (postPointed j t) V) := ⟨C⟩
    apply isConnected_of_zigzag
    intro A B
    refine ⟨[C,B], ?_, rfl⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨Zag.of_hom (toBaseCounit j t A), Zag.of_inv (toBaseCounit j t B)⟩

abbrev restriction := (postcomposeEtale j).sheafPushforwardContinuous Ab.{u}
  U.smallEtaleTopology X.smallEtaleTopology

def restrictStalkIso (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (Scheme.pointSmallEtale t).sheafFiber.obj ((restriction j).obj F) ≅
      (Scheme.pointSmallEtale (t ≫ j)).sheafFiber.obj F :=
  Functor.Final.colimitIso (postPointed j t).op
    ((Functor.Elements.π (Scheme.pointSmallEtale (t ≫ j)).fiber).op ⋙ F.obj)

lemma restrictStalkIso_germ (F : Sheaf X.smallEtaleTopology Ab.{u})
    (V : U.Etale) (x : (Scheme.pointSmallEtale t).fiber.obj V) :
    (Scheme.pointSmallEtale t).toPresheafFiber V x ((restriction j).obj F).obj ≫
      (restrictStalkIso j t F).hom =
    (Scheme.pointSmallEtale (t ≫ j)).toPresheafFiber ((postcomposeEtale j).obj V)
      ((postFiberIso j t).inv.app V x) F.obj :=
  Functor.Final.ι_colimitIso_hom (postPointed j t).op
    ((Functor.Elements.π (Scheme.pointSmallEtale (t ≫ j)).fiber).op ⋙ F.obj)
    (op ((Scheme.pointSmallEtale t).fiber.elementsMk V x))


lemma restrictStalkIso_natural {F G : Sheaf X.smallEtaleTopology Ab.{u}} (a : F ⟶ G) :
    (Scheme.pointSmallEtale t).sheafFiber.map ((restriction j).map a) ≫ (restrictStalkIso j t G).hom =
      (restrictStalkIso j t F).hom ≫ (Scheme.pointSmallEtale (t ≫ j)).sheafFiber.map a := by
  let Φ := Scheme.pointSmallEtale t
  let Ψ := Scheme.pointSmallEtale (t ≫ j)
  change Φ.presheafFiber.map ((restriction j).map a).hom ≫ (restrictStalkIso j t G).hom =
    (restrictStalkIso j t F).hom ≫ Ψ.presheafFiber.map a.hom
  apply Φ.presheafFiber_hom_ext
  intro V x
  let y := (postFiberIso j t).inv.app V x
  calc
    _ = a.hom.app (op ((postcomposeEtale j).obj V)) ≫
        Φ.toPresheafFiber V x ((restriction j).obj G).obj ≫ (restrictStalkIso j t G).hom := by
      rw [← Category.assoc, Φ.toPresheafFiber_naturality, Category.assoc]
      rfl
    _ = a.hom.app (op ((postcomposeEtale j).obj V)) ≫
        Ψ.toPresheafFiber ((postcomposeEtale j).obj V) y G.obj := by
      rw [restrictStalkIso_germ j t G V x]
    _ = Ψ.toPresheafFiber ((postcomposeEtale j).obj V) y F.obj ≫ Ψ.presheafFiber.map a.hom :=
      (Ψ.toPresheafFiber_naturality a.hom _ y).symm
    _ = _ := by rw [← restrictStalkIso_germ j t F V x, Category.assoc]

/-- The natural germ-defined restriction stalk formula. -/
def restrictStalkNatIso : restriction j ⋙ (Scheme.pointSmallEtale t).sheafFiber ≅
    (Scheme.pointSmallEtale (t ≫ j)).sheafFiber :=
  NatIso.ofComponents (restrictStalkIso j t) (fun a => restrictStalkIso_natural j t a)

lemma restrictStalkNatIso_germ (F : Sheaf X.smallEtaleTopology Ab.{u}) (V : U.Etale)
    (x : (Scheme.pointSmallEtale (t ≫ j)).fiber.obj ((postcomposeEtale j).obj V)) :
    (Scheme.pointSmallEtale t).toPresheafFiber V ((postFiberIso j t).hom.app V x)
      ((restriction j).obj F).obj ≫ (restrictStalkNatIso j t).hom.app F =
    (Scheme.pointSmallEtale (t ≫ j)).toPresheafFiber ((postcomposeEtale j).obj V) x F.obj := by
  have h := restrictStalkIso_germ j t F V ((postFiberIso j t).hom.app V x)
  have hx : (postFiberIso j t).inv.app V ((postFiberIso j t).hom.app V x) = x := by
    change (((postFiberIso j t).app V).hom ≫ ((postFiberIso j t).app V).inv) x = x
    rw [Iso.hom_inv_id]
    rfl
  rw [hx] at h
  exact h


end PointedRestriction
section DirectAdjunction
variable {X U : Scheme.{u}} (j : U ⟶ X) [Etale j] [Mono j]

def postcomposeFullyFaithful : (postcomposeEtale j).FullyFaithful where
  preimage {V W} f := MorphismProperty.Over.homMk f.left (by
    apply (cancel_mono j).1
    rw [Category.assoc]
    exact MorphismProperty.Over.w f) (by simp)
  map_preimage f := by apply MorphismProperty.Over.Hom.ext; rfl
  preimage_map f := by apply MorphismProperty.Over.Hom.ext; rfl

def postBaseAdjunction : postcomposeEtale j ⊣ etaleBase j :=
  MorphismProperty.Over.mapPullbackAdj (@Etale : MorphismProperty Scheme.{u}) ⊤ j
    (show Etale j from inferInstance) trivial


def restrictDirectAdjunction : restriction j ⊣ etaleDirectImage j :=
  (postBaseAdjunction j).sheafPushforwardContinuous U.smallEtaleTopology X.smallEtaleTopology

instance restrictDirectCounitIsIso (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    IsIso ((restrictDirectAdjunction j).counit.app F) := by
  let := (postcomposeFullyFaithful j).full
  let := (postcomposeFullyFaithful j).faithful
  rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf U.smallEtaleTopology Ab.{u})]
  have : ∀ V, IsIso (((sheafToPresheaf U.smallEtaleTopology Ab.{u}).map
    ((restrictDirectAdjunction j).counit.app F)).app V) := by
    intro V
    change IsIso (F.obj.map ((postBaseAdjunction j).unit.app V.unop).op)
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The restriction/direct-image counit is a natural isomorphism for an open immersion. -/
def restrictDirectIso : etaleDirectImage (C := Ab.{u}) j ⋙ restriction j ≅ 𝟭 _ := by
  have : IsIso (restrictDirectAdjunction j).counit := NatIso.isIso_of_isIso_app _
  exact asIso (restrictDirectAdjunction j).counit


end DirectAdjunction
section ExtensionAdjunction
variable {X U : Scheme.{u}} (j : U ⟶ X) [Etale j] [Mono j]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ U)

/-- Above the open image, the extension-by-zero stalk comparison is the adjoint mate of the actual point fiber comparison. -/
def shriekStalkIso :
    etaleExtensionByZero j ⋙ (Scheme.pointSmallEtale (t ≫ j)).sheafFiber ≅
    (Scheme.pointSmallEtale t).sheafFiber :=
  TruthMines.Core.CategoryTheory.PointInverseImage.invStalkIso (postcomposeEtale j) _ _ (postFiberIso j t) (etaleExtensionAdjunction j)

lemma shriekCounitStalk (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (shriekStalkIso j t).inv.app ((restriction j).obj F) ≫
      (Scheme.pointSmallEtale (t ≫ j)).sheafFiber.map ((etaleExtensionAdjunction j).counit.app F) =
      (restrictStalkNatIso j t).hom.app F :=
  TruthMines.Core.CategoryTheory.PointInverseImage.counitStalk (postcomposeEtale j) _ _ (postFiberIso j t) (etaleExtensionAdjunction j)
    (restrictStalkNatIso j t) (restrictStalkNatIso_germ j t) F

lemma shriekUnitStalk (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    (Scheme.pointSmallEtale t).sheafFiber.map ((etaleExtensionAdjunction j).unit.app F) ≫
      (restrictStalkNatIso j t).hom.app ((etaleExtensionByZero j).obj F) =
      (shriekStalkIso j t).inv.app F :=
  TruthMines.Core.CategoryTheory.PointInverseImage.unitStalk (postcomposeEtale j) _ _ (postFiberIso j t) (etaleExtensionAdjunction j)
    (restrictStalkNatIso j t) (restrictStalkNatIso_germ j t) F

instance shriekCounitStalkIsIso (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    IsIso ((Scheme.pointSmallEtale (t ≫ j)).sheafFiber.map ((etaleExtensionAdjunction j).counit.app F)) := by
  have h := shriekCounitStalk j t F
  have : IsIso ((shriekStalkIso j t).inv.app ((restriction j).obj F) ≫
    (Scheme.pointSmallEtale (t ≫ j)).sheafFiber.map ((etaleExtensionAdjunction j).counit.app F)) :=
    h ▸ inferInstance
  exact (isIso_comp_left_iff ((shriekStalkIso j t).inv.app ((restriction j).obj F))
    ((Scheme.pointSmallEtale (t ≫ j)).sheafFiber.map ((etaleExtensionAdjunction j).counit.app F))).1 inferInstance

instance shriekUnitStalkIsIso (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    IsIso ((Scheme.pointSmallEtale t).sheafFiber.map ((etaleExtensionAdjunction j).unit.app F)) := by
  have h := shriekUnitStalk j t F
  have : IsIso ((Scheme.pointSmallEtale t).sheafFiber.map ((etaleExtensionAdjunction j).unit.app F) ≫
    (restrictStalkNatIso j t).hom.app ((etaleExtensionByZero j).obj F)) := h ▸ inferInstance
  exact (isIso_comp_right_iff ((Scheme.pointSmallEtale t).sheafFiber.map ((etaleExtensionAdjunction j).unit.app F))
    ((restrictStalkNatIso j t).hom.app ((etaleExtensionByZero j).obj F))).1 inferInstance

instance shriekUnitIsIso (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    IsIso ((etaleExtensionAdjunction j).unit.app F) := by
  rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' U).jointlyReflectIsomorphisms Ab.{u}).isIso_iff]
  rintro ⟨Φ,⟨p⟩⟩
  exact shriekUnitStalkIsIso j _ F

/-- Extension by zero for the open immersion is fully faithful. -/
def shriekFullyFaithful : (etaleExtensionByZero j).FullyFaithful := by
  have : IsIso (etaleExtensionAdjunction j).unit := NatIso.isIso_of_isIso_app _
  exact (etaleExtensionAdjunction j).fullyFaithfulLOfIsIsoUnit


/-- The extension/restriction unit is a natural isomorphism. -/
def shriekRestrictIso : 𝟭 _ ≅ etaleExtensionByZero j ⋙ restriction j := by
  have : IsIso (etaleExtensionAdjunction j).unit := NatIso.isIso_of_isIso_app _
  exact asIso (etaleExtensionAdjunction j).unit

/-- Extension by zero is characterized by its vanishing geometric stalks off the open image. -/
theorem shriekEssImage_iff_outsideZero [IsOpenImmersion j] (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (etaleExtensionByZero j).essImage F ↔
      ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
        s default ∉ Set.range j → IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj F) := by
  let := (shriekFullyFaithful j).full
  let := (shriekFullyFaithful j).faithful
  rw [← (etaleExtensionAdjunction j).isIso_counit_app_iff_mem_essImage]
  constructor
  · intro h Ω _ _ s hs
    have : IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((etaleExtensionByZero j).obj ((restriction j).obj F))) :=
      (isZero_zero _).of_iso (etaleStalkOutside j s ((restriction j).obj F) hs)
    exact this.of_iso (asIso ((Scheme.pointSmallEtale s).sheafFiber.map
      ((etaleExtensionAdjunction j).counit.app F))).symm
  · intro h
    rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms Ab.{u}).isIso_iff]
    rintro ⟨Φ,⟨p⟩⟩
    let s := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField p)) X).symm
      ⟨p, CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩
    change IsIso ((Scheme.pointSmallEtale s).sheafFiber.map ((etaleExtensionAdjunction j).counit.app F))
    by_cases hs : s default ∈ Set.range j
    · have hr : Set.range s ⊆ Set.range j := by
        rintro _ ⟨x,rfl⟩
        rwa [Subsingleton.elim x default]
      let t := IsOpenImmersion.lift j s hr
      have ht : t ≫ j = s := IsOpenImmersion.lift_fac _ _ _
      rw [← ht]
      infer_instance
    · have hF := h s hs
      have hG : IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((etaleExtensionByZero j).obj ((restriction j).obj F))) :=
        (isZero_zero _).of_iso (etaleStalkOutside j s ((restriction j).obj F) hs)
      have he := hG.eq_of_src ((Scheme.pointSmallEtale s).sheafFiber.map
        ((etaleExtensionAdjunction j).counit.app F)) (hG.iso hF).hom
      rw [he]
      infer_instance


/-- The extension of a prescribed abelian sheaf is the unique sheaf with this restriction and the required vanishing stalks. -/
def shriekIsoOfRestriction [IsOpenImmersion j]
    {F : Sheaf X.smallEtaleTopology Ab.{u}} {G : Sheaf U.smallEtaleTopology Ab.{u}}
    (e : (restriction j).obj F ≅ G)
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      s default ∉ Set.range j → IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj F)) :
    (etaleExtensionByZero j).obj G ≅ F := by
  letI := (shriekFullyFaithful j).full
  letI := (shriekFullyFaithful j).faithful
  have : IsIso ((etaleExtensionAdjunction j).counit.app F) :=
    ((etaleExtensionAdjunction j).isIso_counit_app_iff_mem_essImage).2
      ((shriekEssImage_iff_outsideZero j F).2 h)
  exact (etaleExtensionByZero j).mapIso e.symm ≪≫ asIso ((etaleExtensionAdjunction j).counit.app F)


end ExtensionAdjunction
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion

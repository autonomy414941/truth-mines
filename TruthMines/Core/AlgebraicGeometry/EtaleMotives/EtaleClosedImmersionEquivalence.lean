module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The closed-subscheme essential image in the small étale topos

For every closed immersion of arbitrary schemes, the actual small étale
direct image is fully faithful and its left adjoint is a left inverse.
Its essential image consists of sheaves trivial on the open complement
(terminal for set sheaves, zero for abelian sheaves). The proof uses the
canonical stalk formula of the direct image, the genuine inverse image
and the unit and counit stalk equations. The sufficient geometric-point
family detects the resulting isomorphisms. Stacks, Proposition 59.46.4
(tag 04CA), both the set and abelian statements.
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
universe u w
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type w) [Category.{u} A]
  {FA : A → A → Type*} {CA : A → Type u}
  [instFL : ∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [instCC : ConcreteCategory.{u} A FA]
  [instPL : PreservesLimits (forget A)] [instColim : HasColimits A] [instLim : HasLimits A]
  [instRA : (forget A).IsRightAdjoint] [instRef : (forget A).ReflectsIsomorphisms] [instFC : PreservesFilteredColimitsOfSize.{u,u} (forget A)]

section Geometric
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z)

/-- Bundle the canonical direct image stalk formula as a natural isomorphism. -/
def directStalkIso [IsClosedImmersion i] :
    etaleDirectImage (C := A) i ⋙ (Scheme.pointSmallEtale (z ≫ i)).sheafFiber ≅
      (Scheme.pointSmallEtale z).sheafFiber :=
  NatIso.ofComponents (insideStalkIso i z) (fun f => insideStalkIso_natural i z f)

omit instLim in
lemma directStalkIso_germ [IsClosedImmersion i] (F : Sheaf Z.smallEtaleTopology A)
    (V : X.Etale) (x : (Scheme.pointSmallEtale z).fiber.obj ((etaleBase i).obj V)) :
    (Scheme.pointSmallEtale (z ≫ i)).toPresheafFiber V
        ((pointBaseFiberIso i z).hom.app V x) ((etaleDirectImage i).obj F).obj ≫
      (directStalkIso i A z).hom.app F =
      (Scheme.pointSmallEtale z).toPresheafFiber ((etaleBase i).obj V) x F.obj := by
  have h := insideStalkIso_germ i z F V ((pointBaseFiberIso i z).hom.app V x)
  have hx : (pointBaseFiberIso i z).inv.app V ((pointBaseFiberIso i z).hom.app V x) = x := by
    change (((pointBaseFiberIso i z).app V).hom ≫ ((pointBaseFiberIso i z).app V).inv) x = x
    rw [Iso.hom_inv_id]
    rfl
  rw [hx] at h
  exact h

omit instRA in
lemma counitStalkIso [IsClosedImmersion i] (F : Sheaf Z.smallEtaleTopology A) :
    (etaleInverseStalkIso i A z).inv.app ((etaleDirectImage i).obj F) ≫
      (Scheme.pointSmallEtale z).sheafFiber.map ((etaleInverseAdjunction i A).counit.app F) =
      (directStalkIso i A z).hom.app F :=
  TruthMines.Core.CategoryTheory.PointInverseImage.counitStalk (etaleBase i) _ _ (pointBaseFiberIso i z) (etaleInverseAdjunction i A)
    (directStalkIso i A z) (directStalkIso_germ i A z) F

omit instRA in
lemma unitStalkIso [IsClosedImmersion i] (F : Sheaf X.smallEtaleTopology A) :
    (Scheme.pointSmallEtale (z ≫ i)).sheafFiber.map ((etaleInverseAdjunction i A).unit.app F) ≫
      (directStalkIso i A z).hom.app ((etaleInverseImage i A).obj F) =
      (etaleInverseStalkIso i A z).inv.app F :=
  TruthMines.Core.CategoryTheory.PointInverseImage.unitStalk (etaleBase i) _ _ (pointBaseFiberIso i z) (etaleInverseAdjunction i A)
    (directStalkIso i A z) (directStalkIso_germ i A z) F
end Geometric

include instFL instCC instColim instRef instFC instRA in
omit instPL instLim in
private lemma isIso_of_geometricStalks {S : Scheme.{u}} {F G : Sheaf S.smallEtaleTopology A}
    (f : F ⟶ G) (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ S), IsIso ((Scheme.pointSmallEtale s).sheafFiber.map f)) :
    IsIso f := by
  have H := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectIsomorphisms (FC := FA) (CC := CA) A
  apply (H.isIso_iff f).2
  rintro ⟨Φ,⟨p⟩⟩
  exact h _

instance counitIsIso [IsClosedImmersion i] (F : Sheaf Z.smallEtaleTopology A) :
    IsIso ((etaleInverseAdjunction i A).counit.app F) := by
  apply isIso_of_geometricStalks A
  intro Ω _ _ z
  have h := counitStalkIso i A z F
  have : IsIso ((etaleInverseStalkIso i A z).inv.app ((etaleDirectImage i).obj F) ≫
    (Scheme.pointSmallEtale z).sheafFiber.map ((etaleInverseAdjunction i A).counit.app F)) := h ▸ inferInstance
  exact (isIso_comp_left_iff ((etaleInverseStalkIso i A z).inv.app ((etaleDirectImage i).obj F))
    ((Scheme.pointSmallEtale z).sheafFiber.map ((etaleInverseAdjunction i A).counit.app F))).1 inferInstance

instance counitNatIsIso [IsClosedImmersion i] : IsIso (etaleInverseAdjunction i A).counit :=
  NatIso.isIso_of_isIso_app _

/-- The inverse image is a left inverse to direct image by a closed immersion. -/
def invImageDirectImageIso [IsClosedImmersion i] :
    etaleDirectImage (C := A) i ⋙ etaleInverseImage i A ≅ 𝟭 _ :=
  asIso (etaleInverseAdjunction i A).counit

/-- The actual direct image of a closed immersion is fully faithful. -/
def directImageFullyFaithful [IsClosedImmersion i] :
    (etaleDirectImage (C := A) i).FullyFaithful :=
  (etaleInverseAdjunction i A).fullyFaithfulROfIsIsoCounit


/-- The adjunction unit is invertible exactly when all geometric stalks off the closed image are terminal. -/
theorem unitIsIso_iff_outsideTerminal [IsClosedImmersion i] (F : Sheaf X.smallEtaleTopology A) :
    IsIso ((etaleInverseAdjunction i A).unit.app F) ↔ ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ X), s default ∉ Set.range i →
        Nonempty (IsTerminal ((Scheme.pointSmallEtale s).sheafFiber.obj F)) := by
  constructor
  · intro h Ω _ _ s hs
    let := h
    exact ⟨(outsideStalkTerminal i s hs ((etaleInverseImage i A).obj F)).ofIso
      (asIso ((Scheme.pointSmallEtale s).sheafFiber.map ((etaleInverseAdjunction i A).unit.app F))).symm⟩
  · intro h
    apply isIso_of_geometricStalks A
    intro Ω _ _ s
    by_cases hs : s default ∈ Set.range i
    · obtain ⟨z,rfl,_⟩ := existsUnique_geometricLift i s hs
      have hu := unitStalkIso i A z F
      have : IsIso ((Scheme.pointSmallEtale (z ≫ i)).sheafFiber.map ((etaleInverseAdjunction i A).unit.app F) ≫
        (directStalkIso i A z).hom.app ((etaleInverseImage i A).obj F)) := hu ▸ inferInstance
      exact (isIso_comp_right_iff ((Scheme.pointSmallEtale (z ≫ i)).sheafFiber.map
        ((etaleInverseAdjunction i A).unit.app F)) ((directStalkIso i A z).hom.app ((etaleInverseImage i A).obj F))).1
        inferInstance
    · obtain ⟨hF⟩ := h s hs
      let hG := outsideStalkTerminal i s hs ((etaleInverseImage i A).obj F)
      have he := hG.hom_ext ((Scheme.pointSmallEtale s).sheafFiber.map ((etaleInverseAdjunction i A).unit.app F))
        (hF.uniqueUpToIso hG).hom
      rw [he]
      infer_instance

include instFL instCC instPL instColim instLim instRef instFC instRA in
/-- Stalk characterization of the essential image. -/
theorem essImage_iff_outsideTerminal [IsClosedImmersion i] (F : Sheaf X.smallEtaleTopology A) :
    (etaleDirectImage i).essImage F ↔ ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ X), s default ∉ Set.range i →
        Nonempty (IsTerminal ((Scheme.pointSmallEtale s).sheafFiber.obj F)) := by
  let := (directImageFullyFaithful i A).full
  let := (directImageFullyFaithful i A).faithful
  exact ((etaleInverseAdjunction i A).isIso_unit_app_iff_mem_essImage).symm.trans (unitIsIso_iff_outsideTerminal i A F)

section Terminal
variable [AB5OfSize.{u,u} A]

include instFL instCC instPL instColim instLim instRef instFC instRA in
omit instPL in
private lemma terminal_of_geometricStalks {S : Scheme.{u}} (F : Sheaf S.smallEtaleTopology A)
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      Nonempty (IsTerminal ((Scheme.pointSmallEtale s).sheafFiber.obj F))) :
    Nonempty (IsTerminal F) := by
  have : IsIso (terminal.from F) := by
    apply isIso_of_geometricStalks A
    intro Ω _ _ s
    let Φ := Scheme.pointSmallEtale s
    obtain ⟨hF⟩ := h s
    let hT := isLimitOfHasTerminalOfPreservesLimit (Φ.sheafFiber (A := A))
    have he := hT.hom_ext (Φ.sheafFiber.map (terminal.from F)) (hF.uniqueUpToIso hT).hom
    rw [he]
    infer_instance
  exact ⟨terminalIsTerminal.ofIso (asIso (terminal.from F)).symm⟩

/-- The actual open complement of the underlying closed image. -/
def openComplement [IsClosedImmersion i] : X.Opens :=
  ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem complementTerminal_iff_outsideTerminal [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology A) :
    Nonempty (IsTerminal ((etaleInverseImage (openComplement i).ι A).obj F)) ↔
    ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      s default ∉ Set.range i → Nonempty (IsTerminal ((Scheme.pointSmallEtale s).sheafFiber.obj F)) := by
  let U := openComplement i
  constructor
  · rintro ⟨h⟩ Ω _ _ s hs
    have hr : Set.range s ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t,rfl⟩
      rw [Subsingleton.elim t default]
      exact hs
    let t := IsOpenImmersion.lift U.ι s hr
    have ht : t ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
    rw [← ht]
    exact ⟨(h.isTerminalObj (Scheme.pointSmallEtale t).sheafFiber _).ofIso
      ((etaleInverseStalkIso U.ι A t).app F)⟩
  · intro h
    apply terminal_of_geometricStalks A
    intro Ω _ _ t
    have ht : (t ≫ U.ι) default ∉ Set.range i := by
      have hp : (t ≫ U.ι) default ∈ Set.range U.ι := ⟨t default,rfl⟩
      rw [Scheme.Opens.range_ι] at hp
      exact hp
    obtain ⟨hF⟩ := h (t ≫ U.ι) ht
    exact ⟨hF.ofIso ((etaleInverseStalkIso U.ι A t).app F).symm⟩

include instRA in
theorem essImage_iff_complementTerminal [IsClosedImmersion i] (F : Sheaf X.smallEtaleTopology A) :
    (etaleDirectImage i).essImage F ↔
      Nonempty (IsTerminal ((etaleInverseImage (openComplement i).ι A).obj F)) :=
  (essImage_iff_outsideTerminal i A F).trans (complementTerminal_iff_outsideTerminal i A F).symm

end Terminal


section ClassicalSpecializations
variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem closedImageSets (F : Sheaf X.smallEtaleTopology (Type u)) :
    (etaleDirectImage i).essImage F ↔
      Nonempty (IsTerminal ((etaleInverseImage (openComplement i).ι (Type u)).obj F)) :=
  essImage_iff_complementTerminal i (Type u) F

theorem closedImageAbelian (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (etaleDirectImage i).essImage F ↔ IsZero ((etaleInverseImage (openComplement i).ι Ab.{u}).obj F) := by
  rw [essImage_iff_complementTerminal i Ab.{u} F]
  constructor
  · rintro ⟨h⟩
    exact (isZero_zero _).of_iso (h.uniqueUpToIso HasZeroObject.zeroIsTerminal)
  · intro h
    exact ⟨h.isTerminal⟩


/-- Stacks 59.46.4(1): the essential image of set sheaves, expressed using genuine site restriction. -/
theorem closedImageSetsRestriction (F : Sheaf X.smallEtaleTopology (Type u)) :
    (etaleDirectImage i).essImage F ↔ Nonempty (IsTerminal
      (((postcomposeEtale (openComplement i).ι).sheafPushforwardContinuous (Type u) (openComplement i).toScheme.smallEtaleTopology X.smallEtaleTopology).obj F)) := by
  rw [closedImageSets i F]
  exact ⟨fun ⟨h⟩ => ⟨h.ofIso ((etaleInverseRestrictionIso (openComplement i).ι (Type u)).app F)⟩,
    fun ⟨h⟩ => ⟨h.ofIso ((etaleInverseRestrictionIso (openComplement i).ι (Type u)).app F).symm⟩⟩

theorem closedImageAbelianRestriction (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (etaleDirectImage i).essImage F ↔ IsZero
      (((postcomposeEtale (openComplement i).ι).sheafPushforwardContinuous Ab.{u} (openComplement i).toScheme.smallEtaleTopology X.smallEtaleTopology).obj F) := by
  rw [closedImageAbelian i F]
  exact ⟨fun h => h.of_iso ((etaleInverseRestrictionIso (openComplement i).ι Ab.{u}).app F).symm,
    fun h => h.of_iso ((etaleInverseRestrictionIso (openComplement i).ι Ab.{u}).app F)⟩

/-- Stacks 59.46.4(2): the essential image of abelian sheaves is exactly support in the closed image. -/
theorem closedImageAbelianSupport (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (etaleDirectImage i).essImage F ↔ ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ X), s default ∉ Set.range i →
      IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj F) := by
  rw [essImage_iff_outsideTerminal i Ab.{u} F]
  constructor
  · intro h Ω _ _ s hs
    obtain ⟨ht⟩ := h s hs
    exact (isZero_zero _).of_iso (ht.uniqueUpToIso HasZeroObject.zeroIsTerminal)
  · intro h Ω _ _ s hs
    exact ⟨(h s hs).isTerminal⟩

example : (etaleDirectImage (C := Type u) i).FullyFaithful :=
  directImageFullyFaithful i (Type u)
example : (etaleDirectImage (C := Ab.{u}) i).FullyFaithful :=
  directImageFullyFaithful i Ab.{u}
end ClassicalSpecializations

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage

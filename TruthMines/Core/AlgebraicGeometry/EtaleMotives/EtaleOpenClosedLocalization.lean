module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStalkExactness
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedImmersionEquivalence

/-!
# Open-closed localization for étale abelian sheaves

For a closed immersion of arbitrary schemes and its actual open
complement, the two adjunction maps form the canonical short exact
sequence of Stacks, Lemma 59.70.8 (095L). Both stalk cases are proved
for the actual geometric field-spectrum maps, and sufficient
geometric points recover exactness. The sequence is natural in the
sheaf. Applying the native sheaf-cohomology long sequence yields the
natural exact cohomology sequence with the stated extension and
direct-image sheaves on the ambient scheme.
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open scoped ZeroObject
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStalkExactness
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenClosedLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (F : Sheaf X.smallEtaleTopology Ab.{u})

abbrev openPart : Sheaf X.smallEtaleTopology Ab.{u} :=
  (etaleExtensionByZero (openComplement i).ι).obj ((restriction (openComplement i).ι).obj F)

abbrev closedPart : Sheaf X.smallEtaleTopology Ab.{u} :=
  (etaleDirectImage i).obj ((etaleInverseImage i Ab.{u}).obj F)

/-- The actual extension-by-zero adjunction counit. -/
abbrev fromOpen : openPart i F ⟶ F :=
  (etaleExtensionAdjunction (openComplement i).ι).counit.app F

/-- The actual closed inverse-image adjunction unit. -/
abbrev toClosed : F ⟶ closedPart i F :=
  (etaleInverseAdjunction i Ab.{u}).unit.app F

/-- At each geometric point exactly the appropriate open or closed term remains. -/
theorem openClosedStalkSplit {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    (IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (fromOpen i F)) ∧
      IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (closedPart i F))) ∨
    (IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (openPart i F)) ∧
      IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (toClosed i F))) := by
  let j := (openComplement i).ι
  by_cases hs : s default ∈ Set.range i
  · right
    constructor
    · have hsj : s default ∉ Set.range j := by
        rw [Scheme.Opens.range_ι]
        exact fun hj => hj hs
      exact (isZero_zero _).of_iso (etaleStalkOutside j s ((restriction j).obj F) hsj)
    · obtain ⟨z,rfl,_⟩ := existsUnique_geometricLift i s hs
      have h := unitStalkIso i Ab.{u} z F
      have : IsIso ((Scheme.pointSmallEtale (z ≫ i)).sheafFiber.map (toClosed i F) ≫
        (directStalkIso i Ab.{u} z).hom.app ((etaleInverseImage i Ab.{u}).obj F)) := h ▸ inferInstance
      exact (isIso_comp_right_iff ((Scheme.pointSmallEtale (z ≫ i)).sheafFiber.map (toClosed i F))
        ((directStalkIso i Ab.{u} z).hom.app ((etaleInverseImage i Ab.{u}).obj F))).1 inferInstance
  · left
    constructor
    · have hr : Set.range s ⊆ Set.range j := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨p,rfl⟩
        rw [Subsingleton.elim p default]
        exact hs
      let t := IsOpenImmersion.lift j s hr
      have ht : t ≫ j = s := IsOpenImmersion.lift_fac _ _ _
      rw [← ht]
      exact shriekCounitStalkIsIso j t F
    · exact outsideStalkZero i s hs ((etaleInverseImage i Ab.{u}).obj F)

/-- The canonical localization short complex with the genuine adjunction maps. -/
def openClosedShortComplex : ShortComplex (Sheaf X.smallEtaleTopology Ab.{u}) :=
  ShortComplex.mk (fromOpen i F) (toClosed i F)
    (stalkSplit_comp_zero (fromOpen i F) (toClosed i F) (openClosedStalkSplit i F))

/-- The canonical open-closed short exact sequence, Stacks 59.70.8. -/
theorem openClosedShortExact : (openClosedShortComplex i F).ShortExact :=
  stalkSplit_shortExact (fromOpen i F) (toClosed i F) (openClosedStalkSplit i F)

/-- Naturality of the canonical short complex in the sheaf. -/
def openClosedLocalization : Sheaf X.smallEtaleTopology Ab.{u} ⥤
    ShortComplex (Sheaf X.smallEtaleTopology Ab.{u}) where
  obj := openClosedShortComplex i
  map {F G} a :=
    { τ₁ := (etaleExtensionByZero (openComplement i).ι).map
        ((restriction (openComplement i).ι).map a)
      τ₂ := a
      τ₃ := (etaleDirectImage i).map ((etaleInverseImage i Ab.{u}).map a)
      comm₁₂ := (etaleExtensionAdjunction (openComplement i).ι).counit.naturality a
      comm₂₃ := (etaleInverseAdjunction i Ab.{u}).unit.naturality a }
  map_id F := by
    apply ShortComplex.Hom.ext
    · exact (restriction (openComplement i).ι ⋙ etaleExtensionByZero (openComplement i).ι).map_id F
    · rfl
    · exact (etaleInverseImage i Ab.{u} ⋙ etaleDirectImage i).map_id F
  map_comp f g := by
    apply ShortComplex.Hom.ext
    · exact (restriction (openComplement i).ι ⋙ etaleExtensionByZero (openComplement i).ι).map_comp f g
    · rfl
    · exact (etaleInverseImage i Ab.{u} ⋙ etaleDirectImage i).map_comp f g


def openClosedLocalizationExact : Sheaf X.smallEtaleTopology Ab.{u} ⥤
    ShortExactSequence (Sheaf X.smallEtaleTopology Ab.{u}) :=
  ObjectProperty.lift _ (openClosedLocalization i) (openClosedShortExact i)

/-- Apply the standard long exact sheaf-cohomology sequence to localization. -/
def openClosedCohomologySequence (n : ℕ) :
    Sheaf X.smallEtaleTopology Ab.{u} ⥤ ComposableArrows Ab.{u} 5 :=
  openClosedLocalizationExact i ⋙ Sheaf.H.longSequenceFunctor n (n + 1) rfl

theorem openClosedCohomologySequence_exact (n : ℕ) :
    ((openClosedCohomologySequence i n).obj F).Exact :=
  Sheaf.H.longSequence_exact (openClosedShortExact i F) n (n + 1) rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenClosedLocalization

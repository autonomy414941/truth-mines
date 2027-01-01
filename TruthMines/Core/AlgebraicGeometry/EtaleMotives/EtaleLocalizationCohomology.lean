module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedImmersionCohomology
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenClosedLocalization
/-!
# Open-closed cohomology sequence on the actual closed scheme

Apply the canonical closed direct-image cohomology comparison to the
open-closed localization sequence. The restriction arrow and the
connecting map now land in, and originate from, étale cohomology on
the closed scheme itself. The entire five-arrow segment is isomorphic
to the already established ambient long exact sequence.
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenClosedLocalization
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenClosedLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (F : Sheaf X.smallEtaleTopology Ab.{u})

abbrev closedCohomologyTermIso (n : ℕ) :
    AddCommGrpCat.of (Sheaf.H (closedPart i F) n) ≅
    AddCommGrpCat.of (Sheaf.H ((etaleInverseImage i Ab.{u}).obj F) n) :=
  (closedCohomologyIso i n).app ((etaleInverseImage i Ab.{u}).obj F)

/-- The restriction arrow in localization has target cohomology on the actual closed scheme. -/
def localizationRestrict (n : ℕ) :
    AddCommGrpCat.of (Sheaf.H F n) ⟶
      AddCommGrpCat.of (Sheaf.H ((etaleInverseImage i Ab.{u}).obj F) n) :=
  AddCommGrpCat.ofHom (Sheaf.H.map (toClosed i F) n) ≫
    (closedCohomologyTermIso i F n).hom

/-- The boundary from cohomology on the actual closed scheme to the next open term. -/
def localizationBoundary (n : ℕ) :
    AddCommGrpCat.of (Sheaf.H ((etaleInverseImage i Ab.{u}).obj F) n) ⟶
      AddCommGrpCat.of (Sheaf.H (openPart i F) (n+1)) :=
  (closedCohomologyTermIso i F n).inv ≫
    AddCommGrpCat.ofHom (Sheaf.H.δ (openClosedShortExact i F) n (n+1) rfl)

/-- Localization sequence with actual closed-scheme cohomology, not ambient supported notation. -/
def localizationOnClosedSequence (n : ℕ) : ComposableArrows Ab.{u} 5 :=
  ComposableArrows.mk₅ (AddCommGrpCat.ofHom (Sheaf.H.map (fromOpen i F) n))
    (localizationRestrict i F n) (localizationBoundary i F n)
    (AddCommGrpCat.ofHom (Sheaf.H.map (fromOpen i F) (n+1)))
    (localizationRestrict i F (n+1))

def localizationOnClosedSequenceIso (n : ℕ) :
    (openClosedCohomologySequence i n).obj F ≅ localizationOnClosedSequence i F n := by
  change Sheaf.H.longSequence (openClosedShortExact i F) n (n+1) rfl ≅ localizationOnClosedSequence i F n
  refine ComposableArrows.isoMk₅
    (f := Sheaf.H.longSequence (openClosedShortExact i F) n (n+1) rfl)
    (g := localizationOnClosedSequence i F n)
    (Iso.refl _) (Iso.refl _) (closedCohomologyTermIso i F n)
    (Iso.refl _) (Iso.refl _) (closedCohomologyTermIso i F (n+1)) ?_ ?_ ?_ ?_ ?_
  · change AddCommGrpCat.ofHom (Sheaf.H.map (fromOpen i F) n) ≫ 𝟙 _ =
      𝟙 _ ≫ AddCommGrpCat.ofHom (Sheaf.H.map (fromOpen i F) n)
    simp
  · change AddCommGrpCat.ofHom (Sheaf.H.map (toClosed i F) n) ≫ (closedCohomologyTermIso i F n).hom =
      𝟙 _ ≫ localizationRestrict i F n
    simp [localizationRestrict]
  · change AddCommGrpCat.ofHom (Sheaf.H.δ (openClosedShortExact i F) n (n+1) rfl) ≫ 𝟙 _ =
      (closedCohomologyTermIso i F n).hom ≫ localizationBoundary i F n
    simp [localizationBoundary]
  · change AddCommGrpCat.ofHom (Sheaf.H.map (fromOpen i F) (n+1)) ≫ 𝟙 _ =
      𝟙 _ ≫ AddCommGrpCat.ofHom (Sheaf.H.map (fromOpen i F) (n+1))
    simp
  · change AddCommGrpCat.ofHom (Sheaf.H.map (toClosed i F) (n+1)) ≫ (closedCohomologyTermIso i F (n+1)).hom =
      𝟙 _ ≫ localizationRestrict i F (n+1)
    simp [localizationRestrict]


/-- All adjacent triples are exact in the genuine closed-scheme localization sequence. -/
theorem localizationOnClosedSequence_exact (n : ℕ) :
    (localizationOnClosedSequence i F n).Exact :=
  ComposableArrows.exact_of_iso (localizationOnClosedSequenceIso i F n)
    (openClosedCohomologySequence_exact i F n)

/-- The genuine closed-scheme long sequence is functorial in the ambient sheaf. -/
def localizationOnClosedFunctor (n : ℕ) :
    Sheaf X.smallEtaleTopology Ab.{u} ⥤ ComposableArrows Ab.{u} 5 where
  obj F := localizationOnClosedSequence i F n
  map {F G} f := (localizationOnClosedSequenceIso i F n).inv ≫
    (openClosedCohomologySequence i n).map f ≫ (localizationOnClosedSequenceIso i G n).hom
  map_id F := by simp
  map_comp f g := by simp [Category.assoc]

/-- The entire localization comparison is natural in the coefficient sheaf. -/
def localizationOnClosedNatIso (n : ℕ) :
    openClosedCohomologySequence i n ≅ localizationOnClosedFunctor i n :=
  NatIso.ofComponents (fun F => localizationOnClosedSequenceIso i F n) (by
    intro F G f
    simp [localizationOnClosedFunctor, Category.assoc])

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenClosedLocalization

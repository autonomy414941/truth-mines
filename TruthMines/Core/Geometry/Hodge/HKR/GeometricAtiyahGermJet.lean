module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahJetDiagram
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahExtension
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricDiagonalChangeOfRings

/-! # Ambient germs act on the actual geometric diagonal jets
This is the sheaf of rings of the nonreduced first neighborhood on its
reduced topological support. Its action by ambient germs is adjoint to
the closed immersion map, not to diagonal reduction.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev sourceJetRing : (X : TopCat).Sheaf CommRingCat.{u} :=
  (TopCat.Sheaf.pushforward CommRingCat (firstJetRight f).base).obj (geometricFirstNeighborhood f).sheaf

/-- Pushforward of the jet ring on its support recovers the *actual* ambient
first-neighborhood ring, naturally on all opens of the geometric square. -/
def sourceJetRingPushIso :
    (TopCat.Sheaf.pushforward CommRingCat (pullback.diagonal f).base).obj (sourceJetRing f) ≅
      (TopCat.Sheaf.pushforward CommRingCat (firstNeighborhoodι f).base).obj (geometricFirstNeighborhood f).sheaf :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun U => sourceToAmbientJets f U.unop)
    (fun {U V} g => sourceToAmbientJets_natural f (leOfHom g.unop))

/-- The actual ambient structure homomorphism to jets, as a sheaf morphism
to their extension by zero on the diagonal. -/
def ambientToSourceJetRing : (pullback f f).sheaf ⟶
    (TopCat.Sheaf.pushforward CommRingCat (pullback.diagonal f).base).obj (sourceJetRing f) :=
  (show (pullback f f).sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat (firstNeighborhoodι f).base).obj (geometricFirstNeighborhood f).sheaf from ⟨(firstNeighborhoodι f).c⟩) ≫ (sourceJetRingPushIso f).inv

/-- Its adjoint gives the full two-endpoint ambient action. -/
def germToSourceJetRing : inverseImageStructureRing (pullback.diagonal f) ⟶ sourceJetRing f :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (pullback.diagonal f).base).homEquiv _ _).symm
    (ambientToSourceJetRing f)

/-- Ambient scalars act by the real square-zero thickening quotient, not
through the reduction to the diagonal. -/
theorem germToSourceJetRing_triangle :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (pullback.diagonal f).base).unit.app (pullback f f).sheaf ≫
      (TopCat.Sheaf.pushforward CommRingCat (pullback.diagonal f).base).map (germToSourceJetRing f) =
        ambientToSourceJetRing f := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (pullback.diagonal f).base
  exact (a.homEquiv_unit (f := germToSourceJetRing f)).symm.trans (Equiv.apply_symm_apply _ _)

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah

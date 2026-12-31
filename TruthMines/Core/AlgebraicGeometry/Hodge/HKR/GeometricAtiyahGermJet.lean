module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahJetDiagram
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahExtension
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDiagonalChangeOfRings

/-! # Ambient germs act on the actual geometric diagonal jets
This is the sheaf of rings of the nonreduced first neighborhood on its
reduced topological support. Its action by ambient germs is adjoint to
the closed immersion map, not to diagonal reduction.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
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

/-- The jet as an honest module over the inverse-image ring of the ambient square. -/
def geometricGermJetModule : ringModules (inverseImageStructureRing (pullback.diagonal f)) :=
  (SheafOfModules.restrictScalars.{u} ((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ _ RingCat)).map (germToSourceJetRing f))).obj
      (SheafOfModules.unit ((sheafCompose (Opens.grothendieckTopology X)
        (forget₂ _ RingCat)).obj (sourceJetRing f)))

/-- On the product itself, direct image of this germ module is the original
closed-immersion pushforward of the structure sheaf of the thickening. -/
def geometricGermJetPushIso :
    (coefficientPushforward (pullback.diagonal f).base
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (pullback.diagonal f).base).unit.app (pullback f f).sheaf)).obj
        (geometricGermJetModule f) ≅ geometricPrincipalParts f :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
    (fun U => ModuleCat.isoMk (((forget₂ CommRingCat RingCat) ⋙ (forget₂ RingCat Ab)).mapIso (sourceToAmbientJets f U.unop)) (fun r => by
      ext z
      let i := sourceToAmbientJets f U.unop
      have hh := congrArg (fun j : (pullback f f).sheaf ⟶
        (TopCat.Sheaf.pushforward CommRingCat (pullback.diagonal f).base).obj (sourceJetRing f) =>
          j.hom.app U) (germToSourceJetRing_triangle f)
      have h := ConcreteCategory.congr_hom hh (show Γ(pullback f f, U.unop) from r)
      let z' : jetsOver f (pullback.diagonal f ⁻¹ᵁ U.unop) := z
      symm
      change i.hom.hom (_ * z') = (firstNeighborhoodι f).app U.unop r * i.hom.hom z'
      rw [map_mul]
      apply congrArg (· * i.hom.hom z')
      change i.hom.hom _ = (firstNeighborhoodι f).app U.unop r
      refine (congrArg i.hom.hom h).trans ?_
      exact ConcreteCategory.congr_hom i.inv_hom_id ((firstNeighborhoodι f).app U.unop r)))
    (fun {U V} g => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact ConcreteCategory.congr_hom (sourceToAmbientJets_natural f (leOfHom g.unop))
        (show jetsOver f (pullback.diagonal f ⁻¹ᵁ U.unop) from z))

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

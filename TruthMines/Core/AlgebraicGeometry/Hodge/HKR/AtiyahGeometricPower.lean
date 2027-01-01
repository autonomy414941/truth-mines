module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahExactGeometry
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahExteriorEndpoint

/-! # The normalized exterior powers on the geometric square
The class is constructed from exact sequences of genuine right-tensored
first jets, followed by exact sheafification, flat germ localization and
closed pushforward. Neither the geometric HKR isomorphism nor an exterior
projection in a derived category is used to define it.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]
  [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The genuine tensor product of right-jet extensions, folded to
the exterior coefficient and sheafified over the two-endpoint ring. -/
def envelopeNormalizedPower (n : ℕ) :
    Ext.{u} ((envelopeRestriction f).obj (SheafOfModules.unit X.ringCatSheaf))
      ((envelopeRestriction f).obj (ordinaryForms f n)) n :=
  (Ext.mk₀ (sheafifiedDiagonalAugmentationIso f).inv).comp
    (((siteNormalizedPower f n).mapExactFunctor (geometricEnvelopeSheafification f)).comp
      (Ext.mk₀ (envelopeExteriorEndpointIso f n).hom) (add_zero n)) (zero_add n)

/-- The global normalized jet class on the actual fiber square. -/
def geometricNormalizedPower [IsSeparated f] (n : ℕ) :
    diagonalHochschildExt f (ordinaryForms f n) n :=
  realizeDiagonalExtension f (envelopeNormalizedPower f n)

theorem geometricNormalizedPower_overEnvelope [IsSeparated f] (R : CommRingCat.{u})
    (eS : Spec R ≅ S) (n : ℕ) :
    geometricDiagonalExtOverEnvelope R eS f (SheafOfModules.unit X.ringCatSheaf) (ordinaryForms f n) n
      (geometricNormalizedPower f n) = envelopeNormalizedPower f n :=
  geometricDiagonalExtOverEnvelope_realize f R eS _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

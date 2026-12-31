module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahDenseScalarChange
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahEndpoints

/-! # Sheafifying coefficient modules on the actual first neighborhood
The affine jet rings agree with restrictions of the genuine neighborhood.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR ZariskiHKR.DenseModuleSite
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev ordinaryJetModuleRing :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj (sourceJetRing f)

abbrev basisJetModuleRing := smallRing (J := Scheme.AffineZariskiSite.grothendieckTopology X)
  (Scheme.AffineZariskiSite.toOpensFunctor X) (ordinaryJetModuleRing f)

abbrev basisJetModuleMap : siteJetRings f ⋙ forget₂ CommRingCat RingCat ⟶ (basisJetModuleRing f).obj :=
  whiskerRight (siteGeometricJetsIso f).inv (forget₂ CommRingCat RingCat)

instance : IsIso (basisJetModuleMap f) := by unfold basisJetModuleMap; infer_instance

abbrev jetModuleSheafification :=
  PresheafOfModules.sheafification.{u} (R := basisJetModuleRing f) (basisJetModuleMap f) ⋙
    (denseModuleSheafEquiv (J := Scheme.AffineZariskiSite.grothendieckTopology X)
      (Scheme.AffineZariskiSite.toOpensFunctor X) (ordinaryJetModuleRing f)).functor

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

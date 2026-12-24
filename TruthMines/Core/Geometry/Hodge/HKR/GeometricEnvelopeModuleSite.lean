module

public import TruthMines.Core.Geometry.Hodge.HKR.EnvelopeCoefficientSquare
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! # Exact passage from affine-envelope module diagrams to actual geometric sheaves

The ring comparison is locally bijective, rather than an isomorphism of
section rings. Hence the native sheafification for a *change of ring
presheaf* is required. Its right adjoint is literally restriction of
ordinary sheaves to the affine basis with the tensor-envelope action.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace Opposite

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

abbrev ordinaryEnvelopeModuleRing :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj (diagonalEnvelopeSheaf f)

abbrev basisEnvelopeModuleRing :=
  DenseModuleSite.smallRing (J := Scheme.AffineZariskiSite.grothendieckTopology X)
    (Scheme.AffineZariskiSite.toOpensFunctor X) (ordinaryEnvelopeModuleRing f)

abbrev basisEnvelopeModuleMap : siteTensorEnvelope f ⋙ forget₂ _ RingCat ⟶
    (basisEnvelopeModuleRing f).obj := whiskerRight (siteEnvelopeUnit f) (forget₂ _ RingCat)

instance basisEnvelopeModuleMap_locallyInjective :
    Presheaf.IsLocallyInjective (Scheme.AffineZariskiSite.grothendieckTopology X)
      (basisEnvelopeModuleMap f) where
  equalizerSieve_mem x y h := by
    have := (siteEnvelopeUnit_local f).isLocallyInjective
    exact Presheaf.equalizerSieve_mem (Scheme.AffineZariskiSite.grothendieckTopology X) (siteEnvelopeUnit f) x y h

instance basisEnvelopeModuleMap_locallySurjective :
    Presheaf.IsLocallySurjective (Scheme.AffineZariskiSite.grothendieckTopology X)
      (basisEnvelopeModuleMap f) where
  imageSieve_mem x := by
    have := (siteEnvelopeUnit_local f).isLocallySurjective
    exact Presheaf.imageSieve_mem (Scheme.AffineZariskiSite.grothendieckTopology X) (siteEnvelopeUnit f) x

abbrev envelopeModuleEquivalence := DenseModuleSite.denseModuleSheafEquiv
  (J := Scheme.AffineZariskiSite.grothendieckTopology X)
    (Scheme.AffineZariskiSite.toOpensFunctor X) (ordinaryEnvelopeModuleRing f)

/-- Sheafification of modules for the native tensor-envelope diagram,
transported to the ordinary site of the scheme. -/
abbrev geometricEnvelopeSheafification :
    PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f) ⥤ ringModules (diagonalEnvelopeSheaf f) :=
  PresheafOfModules.sheafification (R := basisEnvelopeModuleRing f) (basisEnvelopeModuleMap f) ⋙
    (envelopeModuleEquivalence f).functor

/-- Restriction of a geometric module to its genuine chart sections,
with the tensor product of the two affine algebras acting there. -/
abbrev geometricEnvelopeSections : ringModules (diagonalEnvelopeSheaf f) ⥤
    PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f) :=
  (envelopeModuleEquivalence f).inverse ⋙ SheafOfModules.forget _ ⋙
    PresheafOfModules.restrictScalars (basisEnvelopeModuleMap f)

def geometricEnvelopeSheafificationAdj :
    geometricEnvelopeSheafification f ⊣ geometricEnvelopeSections f :=
  (PresheafOfModules.sheafificationAdjunction (R := basisEnvelopeModuleRing f)
    (basisEnvelopeModuleMap f)).comp (envelopeModuleEquivalence f).toAdjunction

instance : PreservesFiniteLimits (geometricEnvelopeSheafification f) :=
  comp_preservesFiniteLimits _ _

instance : (geometricEnvelopeSheafification f).IsLeftAdjoint :=
  (geometricEnvelopeSheafificationAdj f).isLeftAdjoint

instance : (geometricEnvelopeSheafification f).Additive :=
  (geometricEnvelopeSheafification f).additive_of_preserves_binary_products

instance : (geometricEnvelopeSections f).Additive :=
  (geometricEnvelopeSheafificationAdj f).right_adjoint_additive

/-- Ordinary sheaf-injective coefficients become injective affine-envelope
presheaves. This does not assert exactness of the section functor. -/
instance : (geometricEnvelopeSections f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (geometricEnvelopeSheafificationAdj f)

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

module

public import TruthMines.Core.Geometry.Hodge.HKR.ZariskiSignedBar
public import TruthMines.Core.Geometry.Hodge.HKR.OrdinaryZariskiHKR
public import Mathlib.Algebra.Field.IsField
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# The ordinary sheafified signed Hochschild complex

Sheafify the genuine affine-basis bar as modules over the restricted
structure sheaf, and transfer it along the existing equivalence to
ordinary scheme modules. This is the chain-sheaf construction of
Weibel–Geller, *Étale descent for Hochschild and cyclic homology*, §4,
not the complex obtained by taking homology before sheafification.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomologicalComplex Opposite

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR

open SignedBar

universe u

open Limits
open DenseModuleSite (underlyingRing moduleSheafifyAdj)

section IdentitySheafification

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

abbrev identitySheafification :
    PresheafOfModules.{u} (underlyingRing R).obj ⥤ SheafOfModules.{u} (underlyingRing R) :=
  PresheafOfModules.sheafification (R := underlyingRing R) (𝟙 (underlyingRing R).obj)

instance identitySheafification_limits :
    PreservesFiniteLimits (identitySheafification R) :=
  inferInstanceAs (PreservesFiniteLimits
    (PresheafOfModules.sheafification (R := underlyingRing R) (𝟙 (underlyingRing R).obj)))

instance identitySheafification_leftAdjoint :
    (identitySheafification R).IsLeftAdjoint :=
  (moduleSheafifyAdj R).isLeftAdjoint

end IdentitySheafification

abbrev barSiteSheafification (X : Scheme.{u}) :
    PresheafOfModulesOfCommRing.{u} (siteRings X) ⥤ SheafOfModules.{u} (siteRingSheaf X) :=
  identitySheafification (siteCommRingSheaf X)

/-- Exact module sheafification on the affine basis followed by the canonical
comparison with ordinary open sets. -/
def ordinaryModuleSheafification (X : Scheme.{u}) :
    PresheafOfModulesOfCommRing (siteRings X) ⥤ X.Modules :=
  barSiteSheafification X ⋙ (ordinaryModuleEquiv X).functor

instance ordinaryModuleSheafification_additive (X : Scheme.{u}) :
    (ordinaryModuleSheafification X).Additive := by
  let : (barSiteSheafification X).Additive :=
    (moduleSheafifyAdj (siteCommRingSheaf X)).left_adjoint_additive
  let : (ordinaryModuleEquiv X).functor.Additive :=
    (ordinaryModuleEquiv X).functor.additive_of_preserves_binary_products
  unfold ordinaryModuleSheafification
  infer_instance

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The genuine signed Hochschild chain complex in ordinary structure-sheaf modules. -/
def ordinarySignedBar : ChainComplex X.Modules ℕ :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (siteSignedBar f)

/-- The existing exterior Kähler forms with zero differential, not de Rham's differential. -/
def siteExteriorComplex :
    ChainComplex (PresheafOfModulesOfCommRing (siteRings X)) ℕ where
  X := siteFormsPresheaf f
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- Early-feedback target, not a theorem: the literal affine-factorial map
should glue before sheafification, and its ordinary sheafification should
be a quasi-isomorphism in every degree. -/
def OrdinarySignedBarHKRTarget (hK : IsField (baseGlobalSections S))
    [CharZero (baseGlobalSections S)] : Prop :=
  letI : Field (baseGlobalSections S) := hK.toField
  ∃ t : siteSignedBar f ⟶ siteExteriorComplex f,
    (∀ (n : ℕ) (U : X.AffineZariskiSite),
      (t.f n).app (op U) = (explicitHKRChainMap (barChartAlgebra f U)).f n) ∧
    QuasiIso (((ordinaryModuleSheafification X).mapHomologicalComplex (ComplexShape.down ℕ)).map t)

end TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR

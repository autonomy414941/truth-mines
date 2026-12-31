module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahGeometricPower
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahGeometricJetIteration
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! # The normalized geometric class is a projection of the iterated genuine jets -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

private def transportExtension {C : Type*} [Category C] [CategoryTheory.Abelian C] [HasExt.{u} C]
    {A B A' B' : C} {n : ℕ} (a : A ≅ A') (b : B ≅ B') (x : Ext.{u} A B n) : Ext.{u} A' B' n :=
  (Ext.mk₀ a.inv).comp (x.comp (Ext.mk₀ b.hom) (add_zero n)) (zero_add n)

private theorem transportExtension_trans {C : Type*} [Category C] [CategoryTheory.Abelian C] [HasExt.{u} C]
    {A B A' B' A'' B'' : C} {n : ℕ} (a : A ≅ A') (b : B ≅ B')
    (c : A' ≅ A'') (d : B' ≅ B'') (x : Ext.{u} A B n) :
    transportExtension c d (transportExtension a b x) = transportExtension (a ≪≫ c) (b ≪≫ d) x := by
  apply Ext.ext
  simp only [transportExtension, ← Ext.singleFunctor_map_comp_hom,
    ← Ext.hom_comp_singleFunctor_map_shift, Iso.trans_hom, Iso.trans_inv, Functor.map_comp, Category.assoc]

private theorem transportExtension_postcomp {C : Type*} [Category C] [CategoryTheory.Abelian C] [HasExt.{u} C]
    {A A' B B' D D' : C} {n : ℕ} (a : A ≅ A') (b : B ≅ B') (d : D ≅ D')
    (x : Ext.{u} A B n) (k : B ⟶ D) :
    (transportExtension a b x).comp (Ext.mk₀ (b.inv ≫ k ≫ d.hom)) (add_zero n) =
      transportExtension a d (x.comp (Ext.mk₀ k) (add_zero n)) := by
  simp only [transportExtension, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Category.assoc, Iso.hom_inv_id_assoc]

private theorem transportExtension_map {C D : Type*} [Category C] [Category D]
    [CategoryTheory.Abelian C] [CategoryTheory.Abelian D] [HasExt.{u} C] [HasExt.{u} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A B A' B' : C} {n : ℕ} (a : A ≅ A') (b : B ≅ B') (x : Ext.{u} A B n) :
    (transportExtension a b x).mapExactFunctor F =
      transportExtension (F.mapIso a) (F.mapIso b) (x.mapExactFunctor F) := by
  simp only [transportExtension, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Functor.mapIso_hom,
    Functor.mapIso_inv]

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
attribute [local instance] localize_additive localize_left_exact germ_push_additive pushGerms_right_exact

def realizedEnvelopeEndpoint (M : X.Modules) :
    (localizeEnvelope f ⋙ pushAmbientGerms f).obj ((envelopeRestriction f).obj M) ≅
      (diagonalPushforward f).obj M :=
  (pushAmbientGerms f).mapIso (localizeGermIso f ((germRestriction (pullback.diagonal f)).obj M)) ≪≫
    (schemeGermPushIso (pullback.diagonal f)).app M

private theorem realizeDiagonalExtension_transport {M N : X.Modules} {n : ℕ}
    (x : Ext.{u} ((envelopeRestriction f).obj M) ((envelopeRestriction f).obj N) n) :
    realizeDiagonalExtension f x =
      transportExtension (realizedEnvelopeEndpoint f M) (realizedEnvelopeEndpoint f N)
        (x.mapExactFunctor (localizeEnvelope f ⋙ pushAmbientGerms f)) := by
  let G := germRestriction (pullback.diagonal f)
  let p := schemeGermPushIso (pullback.diagonal f)
  change transportExtension (p.app M) (p.app N)
    ((transportExtension (localizeGermIso f (G.obj M)) (localizeGermIso f (G.obj N))
      (x.mapExactFunctor (localizeEnvelope f))).mapExactFunctor (pushAmbientGerms f)) = _
  rw [transportExtension_map, transportExtension_trans, Ext.comp_mapExactFunctor]
  rfl

variable [Smooth f] [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]

def realizedExteriorEndpoint (n : ℕ) :=
  (localizeEnvelope f ⋙ pushAmbientGerms f).mapIso (envelopeExteriorEndpointIso f n) ≪≫
    realizedEnvelopeEndpoint f (ordinaryForms f n)

/-- Actual exterior normalization between the product-supported ordinary
tensor and exterior coefficients. -/
def squareJetExteriorNormalization (n : ℕ) :=
  (realizedDiagonalCoefficientIso f (siteOrderedForms f n)).inv ≫
    (realizeEnvelope f).map ((restrictSiteFold f).map (siteExteriorProjection f n ≫ siteInverseFactorial f n)) ≫
    (realizedExteriorEndpoint f n).hom

theorem squareOrderedJetPower_normalization (n : ℕ) :
    (squareOrderedJetPower f n).comp (Ext.mk₀ (squareJetExteriorNormalization f n)) (add_zero n) =
      geometricNormalizedPower f n := by
  unfold geometricNormalizedPower
  rw [realizeDiagonalExtension_transport]
  change _ = transportExtension _ _ ((transportExtension (sheafifiedDiagonalAugmentationIso f)
    (envelopeExteriorEndpointIso f n) ((siteNormalizedPower f n).mapExactFunctor
      (geometricEnvelopeSheafification f))).mapExactFunctor _)
  rw [transportExtension_map, transportExtension_trans, ← Ext.comp_mapExactFunctor]
  change (transportExtension (realizedAugmentationIso f) (realizedDiagonalCoefficientIso f (siteOrderedForms f n))
    ((siteUncontractedPower f n).mapExactFunctor (realizeEnvelope f))).comp
      (Ext.mk₀ (squareJetExteriorNormalization f n)) (add_zero n) =
    transportExtension (realizedAugmentationIso f) (realizedExteriorEndpoint f n)
      ((siteNormalizedPower f n).mapExactFunctor (realizeEnvelope f))
  rw [siteNormalizedPower, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  exact transportExtension_postcomp _ _ _ _ _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

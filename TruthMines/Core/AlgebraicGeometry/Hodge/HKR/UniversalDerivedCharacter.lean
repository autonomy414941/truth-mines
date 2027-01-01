module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedCoefficientDescent

/-! # The geometric Hochschild characteristic on the entire derived category

The two-ended bar roof defines a natural transformation of genuine
endofunctors of the ordinary, unbounded scheme derived category. HKR
is a separate natural isomorphism to the exterior-form action. Thus
the comparison commutes with arbitrary derived maps, not just maps
between chosen complexes. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

theorem geometricBarInverts :
    (HomologicalComplex.quasiIso X.Modules upZ).IsInvertedBy (schemeReducedAction f ⋙ Q) := by
  intro M N g hg
  have : QuasiIso g := hg
  have := schemeReducedAction_quasiIso g f
  change IsIso (Q.map ((schemeReducedAction f).map g))
  infer_instance

omit [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] in
theorem geometricExteriorInverts :
    (HomologicalComplex.quasiIso X.Modules upZ).IsInvertedBy (schemeExteriorAction f ⋙ Q) := by
  intro M N g hg
  have : QuasiIso g := hg
  have := schemeExteriorAction_quasiIso g f
  change IsIso (Q.map ((schemeExteriorAction f).map g))
  infer_instance

abbrev derivedBarAction : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  Localization.lift _ (geometricBarInverts f) Q

abbrev derivedFormsAction : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  Localization.lift _ (geometricExteriorInverts f) Q

def derivedBarActionFactor : Q ⋙ derivedBarAction f ≅ schemeReducedAction f ⋙ Q :=
  Localization.fac _ (geometricBarInverts f) Q

def coefficientCharacteristicNat : Q ⟶ schemeReducedAction f ⋙ Q where
  app := complexSchemeCharacteristic f
  naturality _ _ g := complexSchemeCharacteristic_naturality f g

/-- The true characteristic of the diagonal adjunction kernel. -/
def derivedCharacteristicNat : 𝟭 (DerivedCategory X.Modules) ⟶ derivedBarAction f :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso X.Modules upZ) Q (schemeReducedAction f ⋙ Q)
    (𝟭 _) (derivedBarAction f) (coefficientCharacteristicNat f)

/-- On every representative it agrees with the actual independently
defined roof, under the canonical comparison for the localization. -/
theorem derivedCharacteristicNat_onComplex (M : CochainComplex X.Modules ℤ) :
    (derivedCharacteristicNat f).app (Q.obj M) ≫ (derivedBarActionFactor f).hom.app M =
      complexSchemeCharacteristic f M := by
  unfold derivedCharacteristicNat
  rw [Localization.liftNatTrans_app]
  change (𝟙 _ ≫ complexSchemeCharacteristic f M ≫ (derivedBarActionFactor f).inv.app M) ≫
      (derivedBarActionFactor f).hom.app M = _
  simp
  exact Category.comp_id _

def derivedActionHKRIso : derivedBarAction f ≅ derivedFormsAction f := by
  let t := whiskerRight (schemeUnboundedHKRNat f) Q
  have (M : CochainComplex X.Modules ℤ) : IsIso (t.app M) :=
    inferInstanceAs (IsIso (Q.map ((schemeUnboundedHKRNat f).app M)))
  have := NatIso.isIso_of_isIso_app t
  exact Localization.liftNatIso Q (HomologicalComplex.quasiIso X.Modules upZ) _ _ _ _ (asIso t)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

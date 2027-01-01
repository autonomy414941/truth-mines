module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CompactAtiyahCharacter
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.UniversalDerivedCharacter

/-! # The Atiyah exponential of the geometric characteristic in the derived category

The statement is independent of any resolution or global vector-bundle
presentation of the coefficient. Its left side is the value of a natural
transformation on the localized category. The explicit right side can be
computed on **any** representative, including unbounded nonflat ones. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]
  [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]

abbrev derivedFormsActionFactor : Q ⋙ derivedFormsAction f ≅ schemeExteriorAction f ⋙ Q :=
  Localization.fac _ (geometricExteriorInverts f) Q

/-- The two-ended Hochschild unit followed by the independent HKR isomorphism. -/
abbrev geometricDerivedCharacter : 𝟭 (DerivedCategory X.Modules) ⟶ derivedFormsAction f :=
  derivedCharacteristicNat f ≫ (derivedActionHKRIso f).hom

theorem geometricDerivedCharacter_onComplex (M : CochainComplex X.Modules ℤ) :
    (geometricDerivedCharacter f).app (Q.obj M) = complexHodgeCharacteristic f M ≫
      (derivedFormsActionFactor f).inv.app M := by
  have hk : (derivedActionHKRIso f).hom.app (Q.obj M) = (derivedBarActionFactor f).hom.app M ≫
      (complexSchemeHKRIso f M).hom ≫ (derivedFormsActionFactor f).inv.app M := by
    unfold derivedActionHKRIso
    rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
    rfl
  change (derivedCharacteristicNat f).app (Q.obj M) ≫ (derivedActionHKRIso f).hom.app (Q.obj M) = _
  rw [hk, ← Category.assoc, derivedCharacteristicNat_onComplex, ← Category.assoc]
  rfl

variable [CompactSpace X]

/-- For every object of the ordinary derived category the actual
Hochschild characteristic maps to its complete normalized Atiyah
exponential. Any cochain representative computes the same arrow. -/
theorem derivedHKRCharacter_eq_exponential (Y : DerivedCategory X.Modules)
    (M : CochainComplex X.Modules ℤ) (e : Q.obj M ≅ Y) :
    (geometricDerivedCharacter f).app Y = e.inv ≫
      (∑ n ∈ Finset.range (exteriorBound f + 1),
        (((-1 : ℤ)^n) • originalExteriorAtiyahPower f M n) ≫ returnedHodgeInclusion f M n) ≫
      (derivedFormsActionFactor f).inv.app M ≫ (derivedFormsAction f).map e.hom := by
  let a := geometricDerivedCharacter f
  have h : e.hom ≫ a.app Y = a.app (Q.obj M) ≫ (derivedFormsAction f).map e.hom :=
    a.naturality e.hom
  calc _ = e.inv ≫ a.app (Q.obj M) ≫ (derivedFormsAction f).map e.hom := by
             rw [← h, Iso.inv_hom_id_assoc]
       _ = _ := by
             change e.inv ≫ (geometricDerivedCharacter f).app (Q.obj M) ≫ _ = _
             rw [geometricDerivedCharacter_onComplex, geometricHKR_eq_AtiyahExponential, Category.assoc]

/-- A one-call formula evaluated at the localization's canonical
choice; the preceding theorem allows replacement by any other model. -/
theorem derivedHKRCharacter_at (Y : DerivedCategory X.Modules) :
    let P := (Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules)
    let M := P.objPreimage Y
    let e := P.objObjPreimageIso Y
    (geometricDerivedCharacter f).app Y = e.inv ≫
      (∑ n ∈ Finset.range (exteriorBound f + 1),
        (((-1 : ℤ)^n) • originalExteriorAtiyahPower f M n) ≫ returnedHodgeInclusion f M n) ≫
      (derivedFormsActionFactor f).inv.app M ≫ (derivedFormsAction f).map e.hom :=
  derivedHKRCharacter_eq_exponential f Y _ _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

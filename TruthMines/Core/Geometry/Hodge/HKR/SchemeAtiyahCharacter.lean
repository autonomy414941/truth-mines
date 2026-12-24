module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricBundleCharacter

/-! # The bundle case of the exponential Atiyah character formula

The characteristic arrow starts in the derived category of all ordinary
module sheaves. The projection sheafifies the reduced HKR cochain alone;
it does not use the characteristic, a trace, or principal parts. The
single inverse factorial is on the exterior component. In the
output-minus-coefficient convention this yields the degree-n term of
exp(−At). No assertion about arbitrary perfect complexes is made here. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry MonoidalCategory
open HomologicalComplex DerivedCategory CochainComplex CochainComplex.HomComplex
open scoped MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]
variable [IsAffine S] [Smooth f] (M : X.Modules)
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev basisHKRProjection (n : ℕ) :=
  ShiftedHom.map (Cocycle.equivHomShift.symm (barSingleCocycle (coefficientHochschildComplex f (chartM M))
    n ((reducedHKRChain f (chartM M)).f n) (reducedHKRChain_closed f (chartM M) n))) Q

abbrev sheafificationExterior (n : ℕ) :=
  ((ordinaryModuleSheafification X).mapDerivedCategorySingleFunctor 0).app (siteFormsPresheaf f n ⊗ chartM M) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (coefficientExteriorTarget f M n)

/-- The geometric HKR coordinate on the reduced diagonal kernel. -/
def geometricHKRProjection (n : ℕ) : ShiftedHom
    (Q.obj ((geometricCoefficientHochschild f M).extend ComplexShape.embeddingDownNat))
    ((DerivedCategory.singleFunctor X.Modules 0).obj (ordinaryTensor X M (ordinaryForms f n))) (n : ℤ) :=
  (derivedImageExtendedIso (ordinaryModuleSheafification X) (coefficientHochschildComplex f (chartM M))).inv ≫
    (basisHKRProjection f M n).map (ordinaryModuleSheafification X).mapDerivedCategory ≫
      ((sheafificationExterior f M n).hom)⟦(n : ℤ)⟧'

/-- A native scheme Ext class, defined by the unit on the scheme and
the projection of the resulting Hochschild object. -/
def geometricCharacterComponent (n : ℕ) : Ext.{u} M (ordinaryTensor X M (ordinaryForms f n)) n :=
  Ext.homEquiv.symm (geometricCharacteristic f M ≫ geometricHKRProjection f M n)

theorem sheafify_intrinsicComponent (n : ℕ) :
    sheafifyCoefficientComponent f M n (intrinsicHKRClass f (chartM M) n) = geometricCharacterComponent f M n := by
  let V := ordinaryModuleSheafification X
  let D := V.mapDerivedCategory
  let a := basisCharacteristic f (chartM M)
  let z := basisHKRProjection f M n
  let b := derivedImageExtendedIso V (coefficientHochschildComplex f (chartM M))
  let j := sheafificationOrigin M
  let k := sheafificationExterior f M n
  have hz : (intrinsicHKRClass f (chartM M) n).hom = a ≫ z := Ext.homEquiv.apply_symm_apply _
  have hz' : ShiftedHom.map (a ≫ z) D = D.map a ≫ z.map D := by
    change D.map (a ≫ z) ≫ _ = D.map a ≫ D.map z ≫ _
    rw [D.map_comp, Category.assoc]
  have h : D.map a ≫ b.hom = j.hom ≫ geometricCharacteristic f M := geometricCharacteristic_comparison f M
  have hb : j.inv ≫ D.map a = geometricCharacteristic f M ≫ b.inv := by
    rw [← cancel_mono b.hom, Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  apply Ext.ext
  rw [show (geometricCharacterComponent f M n).hom = _ from Ext.homEquiv.apply_symm_apply _]
  unfold sheafifyCoefficientComponent
  rw [← Ext.hom_comp_singleFunctor_map_shift, ← Ext.singleFunctor_map_comp_hom, Ext.mapExactFunctor_hom, hz, hz']
  change (_ ≫ _ ≫ (D.map a ≫ z.map D) ≫ _) ≫ _ =
    geometricCharacteristic f M ≫ b.inv ≫ z.map D ≫ k.hom⟦(n : ℤ)⟧'
  simp only [Category.assoc, sheafificationExterior, k, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp]
  change _ ≫ _ ≫ D.map a ≫ z.map D ≫ _ ≫ _ = _
  rw [← Category.assoc _ _ (D.map a ≫ _)]
  change j.inv ≫ D.map a ≫ _ = _
  rw [← Category.assoc, hb, Category.assoc]
  rfl

/-- The actual scheme Hochschild character has the prescribed traced
Atiyah-power component in Hⁿ(X,Ωⁿ). No trivialization of P is chosen. -/
theorem schemeBundleCharacter_eq_expAtiyah (P : basisModuleSheaf X)
    (hP : ∀ ⦃U V : X.AffineZariskiSiteᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison (basisSections P) e))
    [∀ U, Module.Finite ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]
    [∀ U, Module.Projective ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)] (n : ℕ) :
    ordinaryBundleTraceToCohomology P hP (geometricCharacterComponent f ((ordinaryModuleEquiv X).functor.obj P) n) =
      ((-1 : ℤ)^n) • componentTrace f P hP n (normalizedTensorAtiyahPower f (bundleSections P) n) := by
  rw [← sheafify_intrinsicComponent]
  exact bundleHochschild_eq_Atiyah f P hP n

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction

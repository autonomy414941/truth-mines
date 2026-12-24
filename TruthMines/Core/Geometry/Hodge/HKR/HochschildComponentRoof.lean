module

public import TruthMines.Core.Geometry.Hodge.HKR.CoefficientBarComponentRoof
public import TruthMines.Core.Geometry.Hodge.HKR.BundleHochschildComponents

/-! # The resolution-free Hochschild component

The intrinsic class is defined by first forming the adjunction-unit
characteristic morphism and then projecting the HKR chain map. No
projective comparison, Atiyah class or Hodge splitting is inverted. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
open DerivedCategory CochainComplex CochainComplex.HomComplex MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]
variable (M : PresheafOfModulesOfCommRing.{u} (siteRings X))
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev coefficientExteriorComplex :=
  ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj (siteExteriorComplex f)

/-- The HKR chain map on the reduced kernel, before applying the
characteristic unit. -/
abbrev reducedHKRChain : coefficientHochschildComplex f M ⟶ coefficientExteriorComplex f M :=
  ((tensorRight M).mapHomologicalComplex (.down ℕ)).map
    ((siteScalarBarChainIso f).hom ≫ siteSignedComparison f)

theorem reducedHKRChain_closed (n : ℕ) :
    (coefficientHochschildComplex f M).d (n+1) n ≫ (reducedHKRChain f M).f n = 0 := by
  have h := (reducedHKRChain f M).comm (n+1) n
  rw [show (coefficientExteriorComplex f M).d (n+1) n = 0 from (tensorRight M).map_zero _ _, comp_zero] at h
  exact h.symm

theorem barHKRChain_closed (n : ℕ) :
    (coefficientBarComplex f M).d (n+1) n ≫ coefficientHKRComponent f M n = 0 := by
  have h := (coefficientHKRChain f M).comm (n+1) n
  rw [show (coefficientExteriorComplex f M).d (n+1) n = 0 from (tensorRight M).map_zero _ _, comp_zero] at h
  exact h.symm

/-- The independent characteristic on the chart site, with its original
coefficient as source and the actual reduced-kernel complex as target. -/
def basisCharacteristic : (DerivedCategory.singleFunctor _ 0).obj M ⟶
    Q.obj ((coefficientHochschildComplex f M).extend ComplexShape.embeddingDownNat) :=
  inv (Q.map (extendedAugmentation _ (coefficientBarToSingle f M))) ≫
    Q.map (extendMap (coefficientBarToHochschild f M) ComplexShape.embeddingDownNat)

/-- The HKR component after the characteristic, passing from the
actual derived morphism to native Ext. Only the bar augmentation is
inverted; the direction of the HKR map is the usual one. -/
def intrinsicHKRClass (n : ℕ) : Ext.{u} M (siteFormsPresheaf f n ⊗ M) n :=
  Ext.homEquiv.symm (basisCharacteristic f M ≫ ShiftedHom.map
    (Cocycle.equivHomShift.symm (barSingleCocycle (coefficientHochschildComplex f M) n
      ((reducedHKRChain f M).f n) (reducedHKRChain_closed f M n))) Q)

theorem intrinsicHKRClass_comparison (P : ProjectiveResolution M)
    (c : P.complex ⟶ coefficientBarComplex f M) (h : Homotopy (c ≫ coefficientBarToSingle f M) P.π)
    (n : ℕ) : intrinsicHKRClass f M n = coefficientHKRClass f M P c n := by
  apply Ext.ext
  rw [show (intrinsicHKRClass f M n).hom = _ from Ext.homEquiv.apply_symm_apply _]
  change _ = (P.extMk _ _ _ _).hom
  rw [projectedBarRoof _ _ P c h n (coefficientHKRComponent f M n) (barHKRChain_closed f M n)]
  let z := barSingleCocycle (coefficientHochschildComplex f M) n
    ((reducedHKRChain f M).f n) (reducedHKRChain_closed f M n)
  let g := extendMap (coefficientBarToHochschild f M) ComplexShape.embeddingDownNat
  change (_ ≫ Q.map g) ≫ (Q.map (Cocycle.equivHomShift.symm z) ≫ _) = _
  rw [Category.assoc, ← Q.map_comp_assoc, ← Cocycle.equivHomShift_symm_precomp]
  have hc : z.precomp g = barSingleCocycle _ n (coefficientHKRComponent f M n) (barHKRChain_closed f M n) :=
    barSingleCocycle_precomp _ (coefficientBarToHochschild f M) n _ _ _
  rw [hc]
  rfl

/-- The resolution-free identity for arbitrary coefficient diagrams,
before applying any trace. -/
theorem normalizedPower_eq_intrinsicHKR (n : ℕ) :
    coefficientNormalizedPower f M n = (jetSign n : ℤ) • intrinsicHKRClass f M n := by
  have := modulePresheaf_enoughProjectives (siteRings X ⋙ forget₂ CommRingCat RingCat)
  let A := ProjectiveResolution.of M
  obtain ⟨c, _, ⟨hc⟩⟩ := exists_coefficientComparison f M A
  rw [intrinsicHKRClass_comparison f M A c hc]
  exact jetPower_eq_signedHKR f M A c hc n

/-- No comparison, projective resolution or cover occurs in the final
bundle formula in ordinary sheaf cohomology. -/
theorem intrinsicBundleTrace [IsAffine S] [Smooth f] (P : basisModuleSheaf X)
    (hP : ∀ ⦃U V : X.AffineZariskiSiteᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison (basisSections P) e))
    [∀ U, Module.Finite ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]
    [∀ U, Module.Projective ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)] (n : ℕ) :
    componentTrace f P hP n (coefficientNormalizedPower f (bundleSections P) n) =
      (jetSign n : ℤ) • componentTrace f P hP n (intrinsicHKRClass f (bundleSections P) n) := by
  rw [normalizedPower_eq_intrinsicHKR, map_zsmul]

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction

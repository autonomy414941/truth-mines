module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahDecalage
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.HochschildComponentRoof

/-! # Ordinary tensor powers in the Hochschild characteristic formula

Transport the genuine coefficient principal-parts sequences to ordinary
cotangent powers, with both boundary arrows retained. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry MonoidalCategory
open scoped MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (M : PresheafOfModulesOfCommRing.{u} (siteRings X))
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Reassociate the same ordered factors; no permutation or sign. -/
def orderToObject : (n : ℕ) → siteOrderedForms f n ⊗ M ≅ jetCoefficientObject f M n
  | 0 => leftUnitor M
  | n+1 => (α_ (siteDifferentials f) (siteOrderedForms f n) M) ≪≫
      (cotangentTensorFunctor f).mapIso (orderToObject n)

def targetToObject (n : ℕ) : coefficientPowerTarget f M n ≅ jetCoefficientObject f M n :=
  diagonalCoefficient f M (siteOrderedForms f n) ≪≫ orderToObject f M n

/-- The chart-diagram sequences are isomorphic as short complexes,
not merely at the level of their outer terms. -/
def ordinaryJetIso (n : ℕ) : actJets f (siteOrderedForms f n) M ≅
    standardJets f (jetCoefficientObject f M n) :=
  (coefficientJetSequenceIso f (siteOrderedForms f n) M).symm ≪≫
    standardJetsIso f _ ≪≫ (standardJetsFunctor f).mapIso (orderToObject f M n)

theorem ordinaryJetIso_left (n : ℕ) :
    (ordinaryJetIso f M n).hom.τ₁ = (targetToObject f M (n+1)).hom := by
  change ((diagonalCoefficient f M _).hom ≫
    (α_ (siteDifferentials f) (siteOrderedForms f n) M).hom ≫ (foldLeftBasisIso f _).inv) ≫
    (foldLeftBasisIso f _).hom ≫ (cotangentTensorFunctor f).map (orderToObject f M n).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem ordinaryJetIso_right (n : ℕ) :
    (ordinaryJetIso f M n).hom.τ₃ = (targetToObject f M n).hom := by
  change ((diagonalCoefficient f M _).hom ≫ (foldLeftBasisIso f _).inv) ≫
    (foldLeftBasisIso f _).hom ≫ (orderToObject f M n).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

variable [IsAffine S] [Smooth f]

omit [IsAffine S] [Smooth f] in
theorem orderedPower_eq_ordinaryTower (n : ℕ) :
    (coefficientOrderedPower f M n).comp (Ext.mk₀ (targetToObject f M n).hom) (add_zero _) =
      coefficientJetTower f M n := by
  induction n with
  | zero =>
    change (Ext.mk₀ (coefficientPowerStart f M)).comp (Ext.mk₀ (targetToObject f M 0).hom) _ = Ext.mk₀ (𝟙 M)
    rw [Ext.mk₀_comp_mk₀]
    apply congrArg Ext.mk₀
    change ((coefficientAugmentedUnit f M).inv ≫ _) ≫ _ = _
    rw [Category.assoc]
    exact (coefficientAugmentedUnit f M).inv_hom_id
  | succ n ih =>
    have h := ShortComplex.ShortExact.extClass_naturality
      (actJets_shortExact f (siteOrderedForms f n) M)
      (standardJets_shortExact f (jetCoefficientObject f M n)) (ordinaryJetIso f M n).hom
    rw [ordinaryJetIso_left, ordinaryJetIso_right] at h
    change ((coefficientOrderedPower f M n).comp _ rfl).comp _ (add_zero _) =
      (coefficientJetTower f M n).comp _ rfl
    rw [Ext.comp_assoc_of_third_deg_zero, h, ← Ext.comp_assoc_of_second_deg_zero, ih]

/-- Apply the exterior quotient and one inverse factorial to the true
power formed from tensor translates of the coefficient's own At. -/
def normalizedTensorAtiyahPower [CharZero (baseGlobalSections S)] [Fact (IsField (baseGlobalSections S))]
    (n : ℕ) :=
  (tensorAtiyahPower f M n).comp (Ext.mk₀ ((orderToObject f M n).inv ≫
    (tensorRight M).map (siteExteriorProjection f n ≫ siteInverseFactorial f n))) (add_zero _)

variable [CharZero (baseGlobalSections S)] [Fact (IsField (baseGlobalSections S))]

/-- Reassociation and folding commute with the exterior projection and
the scalar normalization. This uses naturality of the diagonal kernel. -/
theorem normalizedPower_eq_decalage (n : ℕ) :
    coefficientNormalizedPower f M n = ((-1 : ℤ)^n.choose 2) • normalizedTensorAtiyahPower f M n := by
  let z := siteExteriorProjection f n ≫ siteInverseFactorial f n
  let p := (orderToObject f M n).inv ≫ (tensorRight M).map z
  have hn := (diagramDiagonalKernelNatIso _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) M).hom.naturality z
  have he : (siteUnreduced f M).map ((restrictSiteFold f).map z) ≫
      (diagonalCoefficient f M (siteFormsPresheaf f n)).hom = (targetToObject f M n).hom ≫ p := by
    change _ = ((diagonalCoefficient f M _).hom ≫ (orderToObject f M n).hom) ≫
      (orderToObject f M n).inv ≫ (tensorRight M).map z
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    simpa only [diagramDiagonalKernelNatIso, Functor.comp_map, Iso.symm_hom,
      NatIso.ofComponents_inv_app, Iso.symm_inv] using hn
  change (coefficientOrderedPower f M n).comp (Ext.mk₀ _) (add_zero _) = _
  rw [he, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, orderedPower_eq_ordinaryTower,
    coefficientJetTower_eq_decalage]
  exact (Ext.postcomp (Ext.mk₀ p) M (add_zero n)).map_zsmul _ _

/-- The sign of the bar-cone normalization times one minus per degree
is the sign from reversing the order of the shifted boundaries. -/
theorem diagonalSign_times_linear (n : ℕ) :
    (jetSign n : ℤ) * (-1)^n = (-1)^n.choose 2 := by
  have ht : n*(n+1)/2 = n+n.choose 2 := by
    calc n*(n+1)/2 = (n+1).choose 2 := by simp [Nat.choose_two_right, Nat.mul_comm]
         _ = n+n.choose 2 := by rw [Nat.choose_succ_succ, Nat.choose_one_right]
  rw [jetSign_closed, ht, Units.val_pow_eq_pow_val, pow_add]
  change ((-1 : ℤ)^n * (-1)^n.choose 2) * (-1)^n = _
  calc _ = ((-1 : ℤ)*(-1))^n * (-1)^n.choose 2 := by rw [mul_pow]; ring
       _ = _ := by simp

/-- Buchweitz–Flenner's exp(−At) sign: after the native shift sign and
décalage are both accounted for, exactly one minus per power remains. -/
theorem intrinsicHKRClass_eq_Atiyah (n : ℕ) :
    intrinsicHKRClass f M n = ((-1 : ℤ)^n) • normalizedTensorAtiyahPower f M n := by
  have h := (normalizedPower_eq_intrinsicHKR f M n).symm.trans (normalizedPower_eq_decalage f M n)
  rw [← diagonalSign_times_linear, mul_smul] at h
  have e := congrArg (fun x : Ext.{u} M (siteFormsPresheaf f n ⊗ M) n => (↑(jetSign n)⁻¹ : ℤ) • x) h
  simpa only [← mul_smul, ← mul_assoc, Units.inv_mul, one_mul, one_smul] using e

/-- All degrees in ordinary sheaf cohomology, for the actual
Hochschild characteristic and the coefficient's own Atiyah class. -/
theorem bundleHochschild_eq_Atiyah (P : basisModuleSheaf X)
    (hP : ∀ ⦃U V : X.AffineZariskiSiteᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison (basisSections P) e))
    [∀ U, Module.Finite ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]
    [∀ U, Module.Projective ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)] (n : ℕ) :
    componentTrace f P hP n (intrinsicHKRClass f (bundleSections P) n) =
      ((-1 : ℤ)^n) • componentTrace f P hP n (normalizedTensorAtiyahPower f (bundleSections P) n) := by
  rw [intrinsicHKRClass_eq_Atiyah, map_zsmul]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

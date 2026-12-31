module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoefficientJetSequence
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoefficientHKRAction

/-! # Native Yoneda jet powers on arbitrary coefficient sheaves

The definition uses the exact first principal-parts sequence, not HKR.
The action need not preserve all short exact sequences; only the actual
jet sequences are used. Thus no flatness of the coefficient is needed.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry HomologicalComplex
open scoped MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (M : PresheafOfModulesOfCommRing.{u} (siteRings X))
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev coefficientPowerTarget (n : ℕ) :=
  (siteUnreduced f M).obj ((restrictSiteFold f).obj (siteOrderedForms f n))

/-- The zero-th identity in the coefficient action is induced by the
diagonal and ordinary unit constraints, not by HKR. -/
def coefficientPowerStart : M ⟶ coefficientPowerTarget f M 0 :=
  (coefficientAugmentedUnit f M).inv ≫ (siteUnreduced f M).map (siteDiagonalUnit f).hom

/-- Composing actual principal-parts sequences, as classes on the whole
diagram. The isomorphism `coefficientJetSequenceIso` identifies each
with jets of the ordinary (not enveloping) tensor coefficient. -/
def coefficientOrderedPower : (n : ℕ) → Ext.{u} M (coefficientPowerTarget f M n) n
  | 0 => Ext.mk₀ (coefficientPowerStart f M)
  | n+1 => (coefficientOrderedPower n).comp (actJets_shortExact f (siteOrderedForms f n) M).extClass rfl

abbrev coefficientTensorCochain (n : ℕ) :
    (coefficientBarComplex f M).X n ⟶ coefficientPowerTarget f M n :=
  (siteUnreduced f M).map (siteBarTensorCochain f n)

private theorem coefficientTensorCochain_closed (n : ℕ) :
    (coefficientBarComplex f M).d (n+1) n ≫ coefficientTensorCochain f M n = 0 := by
  change (siteUnreduced f M).map _ ≫ (siteUnreduced f M).map _ = _
  rw [← Functor.map_comp, siteBarTensorCochain_closed, Functor.map_zero]

variable [Fact (IsField (baseGlobalSections S))]

theorem coefficientBarToSingle_zero :
    (coefficientBarToSingle f M).f 0 ≫ coefficientPowerStart f M = coefficientTensorCochain f M 0 := by
  let K := siteUnreduced f M
  let e := coefficientAugmentedUnit f M
  change ((K.map ((diagramBarEpsilon (siteChartDiagram f)).f 0) ≫ 𝟙 _) ≫ e.hom) ≫
    e.inv ≫ K.map (siteDiagonalUnit f).hom = _
  simp only [Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  exact congrArg K.map (siteTensorZero_is_augmentation f)

theorem coefficientPower_onResolution (P : ProjectiveResolution M)
    (c : P.complex ⟶ coefficientBarComplex f M)
    (h : Homotopy (c ≫ coefficientBarToSingle f M) P.π) (n : ℕ) :
    ∃ hclosed : P.complex.d (n+1) n ≫ (jetSign n • (c.f n ≫ coefficientTensorCochain f M n)) = 0,
      coefficientOrderedPower f M n =
        P.extMk (jetSign n • (c.f n ≫ coefficientTensorCochain f M n)) (n+1) rfl hclosed := by
  have hc (i : ℕ) : P.complex.d (i+1) i ≫ (jetSign i • (c.f i ≫ coefficientTensorCochain f M i)) = 0 := by
    rw [Linear.comp_units_smul, ← Category.assoc, ← c.comm, Category.assoc,
      coefficientTensorCochain_closed, Limits.comp_zero, smul_zero]
  refine ⟨hc n, ?_⟩
  induction n with
  | zero =>
    have hz := h.comm 0
    rw [dNext_eq_zero _ 0 (by change ¬ (_+1=0); omega),
      prevD_eq _ (j := 0) (by rfl : (ComplexShape.down ℕ).Rel 1 0),
      HomologicalComplex.single_obj_d, Limits.comp_zero, zero_add, zero_add] at hz
    have h0 : P.π.f 0 ≫ coefficientPowerStart f M = c.f 0 ≫ coefficientTensorCochain f M 0 := by
      rw [← hz]
      exact (Category.assoc ..).trans (congrArg (c.f 0 ≫ ·) (coefficientBarToSingle_zero f M))
    exact (extMk_augmentation P _ _ _ (by simpa only [jetSign, one_smul] using h0)).symm
  | succ n ih =>
    let K := siteUnreduced f M
    let J := actJets f (siteOrderedForms f n) M
    let b := jetSign n • (c.f n ≫ K.map (siteBarJetLift f n))
    let a := jetSign (n+1) • (c.f (n+1) ≫ coefficientTensorCochain f M (n+1))
    have hb : b ≫ J.g = jetSign n • (c.f n ≫ coefficientTensorCochain f M n) := by
      change (jetSign n • (c.f n ≫ K.map _)) ≫ K.map _ = _
      rw [Linear.units_smul_comp, Category.assoc, ← Functor.map_comp]
      rfl
    have hd : (((n : ℤ)+1).negOnePow : ℤˣ) • (P.complex.d (n+1) n ≫ b) = a ≫ J.f := by
      change (((n : ℤ)+1).negOnePow : ℤˣ) • (P.complex.d (n+1) n ≫ (jetSign n •
        (c.f n ≫ K.map (siteBarJetLift f n)))) = (jetSign (n+1) •
          (c.f (n+1) ≫ K.map (siteBarTensorCochain f (n+1)))) ≫ K.map _
      rw [Linear.comp_units_smul, ← mul_smul, ← Category.assoc, ← c.comm, Category.assoc,
        Linear.units_smul_comp, Category.assoc]
      change _ • (c.f (n+1) ≫ K.map _ ≫ K.map _) = _ • (c.f (n+1) ≫ K.map _ ≫ K.map _)
      rw [← Functor.map_comp, ← Functor.map_comp, siteBarJetLift_d]
      rfl
    change (coefficientOrderedPower f M n).comp (actJets_shortExact f (siteOrderedForms f n) M).extClass rfl = _
    rw [ih]
    exact extMk_postcomp_shortExact P (actJets_shortExact f (siteOrderedForms f n) M)
      _ (hc n) a (hc (n+1)) b hb hd

omit [Fact (IsField (baseGlobalSections S))] in
/-- A global resolution comparison for every coefficient, without any
claim that the bar terms are projective sheaves or presheaves. -/
theorem exists_coefficientComparison (P : ProjectiveResolution M) :
    ∃ c : P.complex ⟶ coefficientBarComplex f M, QuasiIso c ∧
      Nonempty (Homotopy (c ≫ coefficientBarToSingle f M) P.π) :=
  existsProjectiveResolutionComparison P.π (coefficientBarToSingle f M)

variable [CharZero (baseGlobalSections S)]

/-- The actual component of the independently defined Hochschild unit:
compose first with reduction, then apply the signed HKR comparison. -/
abbrev coefficientHKRComponent (n : ℕ) :=
  (coefficientBarToHochschild f M).f n ≫
    (MonoidalCategory.tensorRight M).map ((siteScalarBarDegreeIso f n).hom ≫ siteSignedComparisonLevel f n)

/-- Exterior projection and the single inverse factorial on the native
Yoneda powers. No cochain or Hochschild character is used in this definition. -/
def coefficientNormalizedPower (n : ℕ) :=
  (coefficientOrderedPower f M n).comp (Ext.mk₀
    ((siteUnreduced f M).map ((restrictSiteFold f).map (siteExteriorProjection f n ≫ siteInverseFactorial f n)) ≫
      (diagonalCoefficient f M (siteFormsPresheaf f n)).hom)) (Nat.add_zero n)

/-- All signed HKR components of the Hochschild unit are represented
by the normalized exterior images of the first-jet Yoneda powers in
native Ext, on any one global resolution. -/
theorem coefficientNormalizedPower_onResolution (P : ProjectiveResolution M)
    (c : P.complex ⟶ coefficientBarComplex f M)
    (h : Homotopy (c ≫ coefficientBarToSingle f M) P.π) (n : ℕ) :
    ∃ hclosed : P.complex.d (n+1) n ≫ (jetSign n • (c.f n ≫ coefficientHKRComponent f M n)) = 0,
      coefficientNormalizedPower f M n =
        P.extMk (jetSign n • (c.f n ≫ coefficientHKRComponent f M n)) (n+1) rfl hclosed := by
  obtain ⟨hc, hp⟩ := coefficientPower_onResolution f M P c h n
  let p := (restrictSiteFold f).map (siteExteriorProjection f n ≫ siteInverseFactorial f n)
  let k := (siteUnreduced f M).map p ≫ (diagonalCoefficient f M (siteFormsPresheaf f n)).hom
  have he : (jetSign n • (c.f n ≫ coefficientTensorCochain f M n)) ≫ k =
      jetSign n • (c.f n ≫ coefficientHKRComponent f M n) := by
    rw [Linear.units_smul_comp, Category.assoc]
    apply congrArg (fun z => jetSign n • (c.f n ≫ z))
    change (siteUnreduced f M).map _ ≫ (siteUnreduced f M).map p ≫ _ = _
    rw [← Functor.map_comp_assoc]
    exact (coefficientHochschild_jet_component f M n).symm
  have hz : P.complex.d (n+1) n ≫ (jetSign n • (c.f n ≫ coefficientHKRComponent f M n)) = 0 := by
    rw [← he, ← Category.assoc, hc, Limits.zero_comp]
  refine ⟨hz, ?_⟩
  unfold coefficientNormalizedPower
  rw [hp, ProjectiveResolution.extMk_comp_mk₀]
  congr 1

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

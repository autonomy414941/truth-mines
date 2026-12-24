module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahSiteBarCocycle
public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahBarYoneda
public import TruthMines.Core.Geometry.Hodge.HKR.EnvelopeCoefficientDescent

/-! # Yoneda powers and one global projective resolution -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite
open scoped TensorProduct MonoidalCategory ChangeOfRings Simplicial
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR SignedBar DiagonalDegreeOne ExplicitHKRDetail.KoszulWords
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual geometric scalar map in degree zero, using the existing
ordinary-chart augmentation comparison. -/
def siteDiagonalUnit : (diagramBimoduleAugmented (siteChartDiagram f)).right ≅
    (GlobalHKR.restrictSiteFold f).obj (siteOrderedForms f 0) :=
  GlobalHKR.diagramAugmentationCoefficientIso f ≪≫ (GlobalHKR.restrictSiteFold f).mapIso
    (PresheafOfModules.isoMk (fun _ => Iso.refl _) (fun {_ _} _ => by ext x; rfl))

/-- Tensor powers of the global universal first-jet extension, in native
Ext of affine-site enveloping modules. The degree-zero element is the
actual multiplication coefficient, not an augmentation chosen per chart. -/
def siteUncontractedPower : (n : ℕ) →
    CategoryTheory.Abelian.Ext.{u} (diagramBimoduleAugmented (siteChartDiagram f)).right
      ((GlobalHKR.restrictSiteFold f).obj (siteOrderedForms f n)) n
  | 0 => CategoryTheory.Abelian.Ext.mk₀ (siteDiagonalUnit f).hom
  | n+1 => (siteUncontractedPower n).comp
      (siteCoefficientSequence_shortExact f (siteOrderedForms f n)).extClass rfl

local instance groundField [h : Fact (IsField (baseGlobalSections S))] :
    Field (baseGlobalSections S) := h.out.toField

variable [Fact (IsField (baseGlobalSections S))]

/-- Degree zero is the genuine global augmentation, even before taking Ext. -/
theorem siteTensorZero_is_augmentation :
    (diagramBarEpsilon (siteChartDiagram f)).f 0 ≫ (siteDiagonalUnit f).hom =
      siteBarTensorCochain f 0 := by
  ext U : 1
  let A := barChartAlgebra f U.unop
  apply bar_bordered_ext A 0
  intro y
  have hy : y = Fin.elim0 := funext (fun i => i.elim0)
  subst y
  have hw := siteBarTensorCochain_unit f U.unop 0 (Fin.elim0 : Fin 0 → A)
  change (show A from ((diagramBarEpsilon (siteChartDiagram f)).f 0).app U
    (bordered A 0 1 1 Fin.elim0)) = _
  have hπ : ((diagramBarEpsilon (siteChartDiagram f)).f 0).app U
      (bordered A 0 1 1 Fin.elim0) = (1 : A) := by
    rw [diagramBarEpsilon, AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero]
    change (SignedBar.augmentationApp A (op ⦋0⦌)).hom
      (ExplicitHKRDetail.Augmentation.barUnit A) = (1 : A)
    exact (ExplicitHKRDetail.Augmentation.bar_augmentation_value A _).symm.trans
      (ExplicitHKRDetail.Augmentation.bar_augmentation_unit A)
  exact hπ.trans hw.symm



/-- Any comparison lifting the augmentation up to homotopy lifts it
*strictly* in degree zero, since the target complex is concentrated in zero. -/
private theorem comparison_zero {C : Type*} [Category C] [CategoryTheory.Abelian C] {T : C}
    {D : ChainComplex C ℕ} (P : ProjectiveResolution T)
    (ε : D ⟶ (ChainComplex.single₀ C).obj T) (c : P.complex ⟶ D)
    (h : Homotopy (c ≫ ε) P.π) : c.f 0 ≫ ε.f 0 = P.π.f 0 := by
  have hz := h.comm 0
  rw [dNext_eq_zero _ 0 (by change ¬ (_ + 1 = 0); omega),
    prevD_eq _ (j := 0) (by rfl : (ComplexShape.down ℕ).Rel 1 0),
    HomologicalComplex.single_obj_d, Limits.comp_zero, zero_add, zero_add] at hz
  exact hz

/-- One global projective resolution computes every native Yoneda power,
via the same map to the bar in all degrees. No local Ext-descent is used. -/
theorem siteUncontractedPower_onResolution (P : GlobalHKR.siteEnvelopeResolution f)
    (c : P.complex ⟶ diagramBarComplex (siteChartDiagram f))
    (h : Homotopy (c ≫ diagramBarEpsilon (siteChartDiagram f)) P.π) (n : ℕ) :
    ∃ hclosed : P.complex.d (n+1) n ≫ (jetSign n • (c.f n ≫ siteBarTensorCochain f n)) = 0,
      siteUncontractedPower f n =
        P.extMk (jetSign n • (c.f n ≫ siteBarTensorCochain f n)) (n+1) rfl hclosed := by
  let D := diagramBarComplex (siteChartDiagram f)
  have hc (i : ℕ) : P.complex.d (i+1) i ≫ (jetSign i • (c.f i ≫ siteBarTensorCochain f i)) = 0 := by
    rw [Linear.comp_units_smul, ← Category.assoc, ← c.comm, Category.assoc,
      siteBarTensorCochain_closed, Limits.comp_zero, smul_zero]
  refine ⟨hc n, ?_⟩
  induction n with
  | zero =>
    have h0 : P.π.f 0 ≫ (siteDiagonalUnit f).hom = c.f 0 ≫ siteBarTensorCochain f 0 := by
      rw [← comparison_zero P _ c h, Category.assoc, siteTensorZero_is_augmentation]
    exact (extMk_augmentation P _ _ _ (by simpa only [jetSign, one_smul] using h0)).symm
  | succ n ih =>
    let J := siteCoefficientSequence f (siteOrderedForms f n)
    let b := jetSign n • (c.f n ≫ siteBarJetLift f n)
    let a := jetSign (n+1) • (c.f (n+1) ≫ siteBarTensorCochain f (n+1))
    have hb : b ≫ J.g = jetSign n • (c.f n ≫ siteBarTensorCochain f n) := by
      change (jetSign n • (c.f n ≫ siteBarJetLift f n)) ≫ J.g = _
      rw [Linear.units_smul_comp, Category.assoc]
      rfl
    have hd : (((n : ℤ)+1).negOnePow : ℤˣ) • (P.complex.d (n+1) n ≫ b) = a ≫ J.f := by
      change (((n : ℤ)+1).negOnePow : ℤˣ) • (P.complex.d (n+1) n ≫ (jetSign n •
        (c.f n ≫ siteBarJetLift f n))) = (jetSign (n+1) •
          (c.f (n+1) ≫ siteBarTensorCochain f (n+1))) ≫ J.f
      rw [Linear.comp_units_smul, ← mul_smul, ← Category.assoc, ← c.comm, Category.assoc,
        siteBarJetLift_d, Linear.units_smul_comp, Category.assoc]
      rfl
    change (siteUncontractedPower f n).comp (siteCoefficientSequence_shortExact f
      (siteOrderedForms f n)).extClass rfl = _
    rw [ih]
    exact extMk_postcomp_shortExact P (siteCoefficientSequence_shortExact f (siteOrderedForms f n))
      _ (hc n) a (hc (n+1)) b hb hd

-- The first two shifted mapping-cone signs use the native cochain convention.
example : jetSign 1 = -1 ∧ jetSign 2 = -1 := by decide

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
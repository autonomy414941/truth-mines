module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KernelUnitRow

/-! # The zeroth jet is the identity on the original ordinary coefficient -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
open CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) (M : CochainComplex X.Modules ℤ)

def actualJetZeroTarget : (actedJetSequence f M 0).X₃ ≅ M :=
  (actedEnvelopeKernel f M).mapIso (siteDiagonalUnit f).symm ≪≫
    ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).mapIso
      ((NatIso.mapHomologicalComplex (pointKernelCoeffUnit f) upZ).app (complexChartCoefficient M)) ≪≫
    complexChartCounit M

variable [IsAffine S] [Smooth f] [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]

theorem globalAugmentation_on_summand (p q i : ℤ)
    (h : ComplexShape.π upZ upZ upZ (p,q) = i) :
    (ordinaryUnreducedDouble f M).ιTotal upZ p q i h ≫ (globalJetAugmentation f M).f i =
      (ordinaryModuleSheafification X).map ((rawKernelDouble f (complexChartCoefficient M)).ιTotal
        upZ p q i h ≫ (rawSourceAugmentation f (complexChartCoefficient M)).f i) ≫
        (complexChartCounit M).hom.f i := by
  let A := ordinaryModuleSheafification X
  let N := complexChartCoefficient M
  let V := A.mapHomologicalComplex upZ
  let K := rawKernelDouble f N
  change _ ≫ (HomologicalComplex₂.total.map (barDoubleImageIso f M).hom upZ).f i ≫
    (totalImageMap A K).f i ≫ A.map ((siteTotalAugmentation f N).f i) ≫
    A.map ((pointKernelTotalIso f N).hom.f i) ≫ (complexChartCounit M).hom.f i = _
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  change (𝟙 _ ≫ (doubleImage A K).ιTotal upZ p q i h ≫ totalImageDegree A K i ≫ _) = _
  rw [Category.id_comp, ι_totalImageDegree_assoc]
  simp only [rawSourceAugmentation, HomologicalComplex.comp_f, Functor.map_comp, Category.assoc]
  rfl

theorem globalAugmentation_zero (i : ℤ) :
    (ordinaryUnreducedDouble f M).ιTotal upZ 0 i i (zeroPlusDegree i) ≫ (globalJetAugmentation f M).f i =
      (diagonalZeroMap f M).f i ≫ (actualJetZeroTarget f M).hom.f i := by
  rw [globalAugmentation_on_summand, rawAugmentation_zero]
  let A := ordinaryModuleSheafification X
  let V := siteUnreduced f ((complexChartCoefficient M).X i)
  let b := (barRowIso f 0).hom ≫ (diagramBarEpsilon (siteChartDiagram f)).f 0
  let t := (siteDiagonalUnit f)
  let z := coefficientAugmentedUnit f ((complexChartCoefficient M).X i)
  change A.map (V.map b ≫ z.hom) ≫ _ =
    A.map (V.map ((barRowIso f 0).hom ≫ (diagramBarEpsilon (siteChartDiagram f)).f 0 ≫ t.hom)) ≫
      A.map (V.map t.inv) ≫ A.map z.hom ≫ _
  have ht : A.map (V.map t.hom) ≫ A.map (V.map t.inv) = 𝟙 _ := by
    rw [← A.map_comp, ← V.map_comp, Iso.hom_inv_id, V.map_id, A.map_id]
  simp only [b, A.map_comp, V.map_comp, Category.assoc]
  rw [reassoc_of% ht]

theorem globalAugmentation_other (p q i : ℤ) (hp : p ≠ 0)
    (h : ComplexShape.π upZ upZ upZ (p,q) = i) :
    (ordinaryUnreducedDouble f M).ιTotal upZ p q i h ≫ (globalJetAugmentation f M).f i = 0 := by
  rw [globalAugmentation_on_summand, rawAugmentation_other f _ p q i hp h, Functor.map_zero, zero_comp]

/-- No automorphism of the coefficient is left undetermined in degree
zero: inserting the actual augmentation gives the identity. -/
theorem zeroJet_is_augmentation :
    ShiftedHom.comp (complexOrderedJetPower f M 0)
      (ShiftedHom.mk₀ (0 : ℤ) rfl (Q.map (actualJetZeroTarget f M).hom)) (zero_add _) =
    ShiftedHom.mk₀ (0 : ℤ) rfl (Q.map (globalJetAugmentation f M)) := by
  let w := rowCocycle 0 (diagonalZeroMap f M)
    (by rw [diagonalZeroMap_eq]; exact actedWord_closed f M 0)
  let t := (actualJetZeroTarget f M).hom
  have hs : (Cocycle.equivHomShift.symm w) ≫ t⟦(0 : ℤ)⟧' =
      ShiftedHom.mk₀ (0 : ℤ) rfl (globalJetAugmentation f M) := by
    ext i : 1
    change (Cocycle.equivHomShift.symm w).f i ≫ t.f (i+0) =
      (globalJetAugmentation f M).f i ≫ ((CategoryTheory.shiftFunctorZero _ ℤ).inv.app M).f i
    rw [ResolvedYoneda.cocycleToShift_f, CochainComplex.shiftFunctorZero_inv_app_f]
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    rw [← Category.assoc, ← Category.assoc]
    by_cases hp : p = 0
    · subst p
      obtain rfl : i=q := by change 0+q=i at hpq; omega
      change ((ordinaryUnreducedDouble f M).ιTotal upZ 0 i i _ ≫ (rowCochain 0 (diagonalZeroMap f M)).v i (i+0) rfl) ≫ _ = _
      have hrow : (ordinaryUnreducedDouble f M).ιTotal upZ 0 i i hpq ≫
          (rowCochain 0 (diagonalZeroMap f M)).v i (i+0) rfl = (diagonalZeroMap f M).f i ≫
          ((actedJetSequence f M 0).X₃.XIsoOfEq (show i=i+0 by omega)).hom :=
        ι_rowCochain_same 0 (diagonalZeroMap f M) i i (i+0) hpq rfl
      rw [hrow, globalAugmentation_zero f M i]
      simp only [Category.assoc]
      exact congrArg ((diagonalZeroMap f M).f i ≫ ·) (HomologicalComplex.XIsoOfEq_hom_naturality t _).symm
    · change ((ordinaryUnreducedDouble f M).ιTotal upZ p q i _ ≫ (rowCochain 0 (diagonalZeroMap f M)).v i (i+0) rfl) ≫ _ = _
      rw [ι_rowCochain_other 0 _ (by simpa using hp), globalAugmentation_other f M p q i hp hpq,
        zero_comp, zero_comp]
  change (ShiftedHom.map (Cocycle.equivHomShift.symm w) Q).comp _ _ = _
  rw [← ShiftedHom.map_mk₀, ← ShiftedHom.map_comp, ShiftedHom.comp_mk₀, hs]
  exact ShiftedHom.map_mk₀ (0 : ℤ) rfl (globalJetAugmentation f M) Q

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

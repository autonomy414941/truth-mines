module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.OrderedJetSheafDescent
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedBoundaryShift

/-! # The first principal-parts boundary of a shifted complex

The middle jet module is retained. The passage through the affine site
is made before taking the derived connecting morphism. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S)

instance : (standardJetsFunctor f).Additive where
  map_add {A B} g k := by
    apply ShortComplex.Hom.ext
    · exact (cotangentTensorFunctor f).map_add
    · let F := PresheafOfModulesOfCommRing.restrictScalars (siteEnvelopeLeft f)
      let J := siteJetCoefficient f
      have : J.Additive := by
        dsimp [J,siteJetCoefficient]
        infer_instance
      change 𝟙 _ ≫ F.map (J.map (g+k)) ≫ 𝟙 _ =
        (𝟙 _ ≫ F.map (J.map g) ≫ 𝟙 _) + (𝟙 _ ≫ F.map (J.map k) ≫ 𝟙 _)
      simp only [Functor.map_add, Category.comp_id, Category.id_comp]
    · rfl

abbrev jetRowFunctor (p : ShortComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ⥤
    PresheafOfModulesOfCommRing.{u} (siteRings X)) :=
  ordinaryChartSections X ⋙ standardJetsFunctor f ⋙ p ⋙ ordinaryModuleSheafification X

variable (M : CochainComplex X.Modules ℤ) (n : ℤ)

/-- Comparison of the entire short exact row before and after shifting. -/
def complexJetShiftIso :
    complexJetSequence f (M⟦n⟧) ≅ (complexJetSequence f M).map (shiftFunctor _ n) := by
  let B := PresheafOfModulesOfCommRing.{u} (siteRings X)
  have : (ShortComplex.π₁ : ShortComplex B ⥤ B).Additive := ⟨fun {_ _} _ _ => rfl⟩
  have : (ShortComplex.π₂ : ShortComplex B ⥤ B).Additive := ⟨fun {_ _} _ _ => rfl⟩
  have : (ShortComplex.π₃ : ShortComplex B ⥤ B).Additive := ⟨fun {_ _} _ _ => rfl⟩
  let e₁ := ((jetRowFunctor f ShortComplex.π₁).mapCochainComplexShiftIso n).app M
  let e₂ := ((jetRowFunctor f ShortComplex.π₂).mapCochainComplexShiftIso n).app M
  let e₃ := ((jetRowFunctor f ShortComplex.π₃).mapCochainComplexShiftIso n).app M
  refine ShortComplex.isoMk e₁ e₂ e₃ ?_ ?_
  · ext i : 1
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl
  · ext i : 1
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

theorem shiftedIntrinsicJet_numericSign :
    triangleOfSESδ (complexJetSequence_shortExact f (M⟦n⟧)) ≫
      (Q.map (complexJetShiftIso f M n).hom.τ₁)⟦(1 : ℤ)⟧' ≫
        ((Q.commShiftIso n).hom.app (complexJetSequence f M).X₁)⟦(1 : ℤ)⟧' =
    n.negOnePow • (Q.map (complexJetShiftIso f M n).hom.τ₃ ≫
      (Q.commShiftIso n).hom.app (complexJetSequence f M).X₃ ≫
        (triangleOfSESδ (complexJetSequence_shortExact f M))⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory X.Modules) 1 n).hom.app (Q.obj (complexJetSequence f M).X₁)) := by
  let h := complexJetSequence_shortExact f M
  rw [← Category.assoc, triangleOfSESδ_naturality _ (h.map_of_exact (shiftFunctor _ n)) (complexJetShiftIso f M n).hom,
    Category.assoc, signedDerivedBoundaryShift, Linear.comp_units_smul]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

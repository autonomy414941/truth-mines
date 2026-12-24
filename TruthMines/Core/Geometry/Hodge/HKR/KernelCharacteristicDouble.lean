module

public import TruthMines.Core.Geometry.Hodge.HKR.DerivedCoefficientDescent
public import TruthMines.Core.Geometry.Hodge.HKR.SchemeJetTransgression

/-! # The two-ended characteristic before direct-sum totalization

Retain both horizontal maps: first the scalar-extension adjunction
unit, then the separately proved normalized HKR comparison. This
permits identification of each exterior component inside the genuine
global derived-category roof. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev rawKernelDouble := kernelDouble (siteEnvelopeLeft f) (siteEnvelopeRight f) (siteBarKernel f) N
abbrev foldedKernelDouble := ((((reducedActionBifunctor (siteFoldRings f)).flip).mapBifunctorHomologicalComplex
  upZ upZ).obj (siteBarKernel f)).obj N

def kernelDoubleUnit : rawKernelDouble f N ⟶ foldedKernelDouble f N :=
  HomologicalComplex₂.homMk
    (fun i => (coefficientDiagonalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) (N.X i.2)).app
      ((siteBarKernel f).X i.1))
    (fun i j q _ => ((coefficientDiagonalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f)
      (N.X q)).naturality ((siteBarKernel f).d i j)).symm)
    (fun p i j _ => (coefficientDiagonalUnit_natural_coefficient _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f)
      (N.d i j) ((siteBarKernel f).X p)).symm)

variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

def foldedKernelHKRDouble : foldedKernelDouble f N ⟶ siteExteriorTensorDouble f N := by
  let T := (curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).mapBifunctorHomologicalComplex upZ upZ
  let F := diagramExtension (siteFoldRings f)
  let I := ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat (diagramBarComplex (siteChartDiagram f))
  exact (foldedDoubleIso _ (siteBarKernel f) N).hom ≫ (T.map I.hom).app N ≫
    (T.map (extendMap (siteFoldedBarHKR f) ComplexShape.embeddingDownNat)).app N

abbrev characteristicDouble := kernelDoubleUnit f N ≫ foldedKernelHKRDouble f N

theorem tensorTotalFirstMap {P Q : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ}
    (t : P ⟶ Q) : mapBifunctorMap t (𝟙 N) (curriedTensor _) upZ =
      HomologicalComplex₂.total.map (((((curriedTensor _).mapBifunctorHomologicalComplex upZ upZ).map t)).app N) upZ := by
  let G := (curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).mapBifunctorHomologicalComplex upZ upZ
  change HomologicalComplex₂.total.map ((G.map t).app N ≫ (G.obj Q).map (𝟙 N)) upZ = _
  rw [(G.obj Q).map_id, Category.comp_id]

theorem characteristicDouble_total :
    HomologicalComplex₂.total.map (characteristicDouble f N) upZ =
      coefficientTotalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) upZ (siteBarKernel f) N ≫
        siteUnboundedHKR f N := by
  let T := (curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).mapBifunctorHomologicalComplex upZ upZ
  let E := (siteExteriorComplex f).extend ComplexShape.embeddingDownNat
  let B := ((diagramExtension (siteFoldRings f)).mapHomologicalComplex (.down ℕ)).obj (diagramBarComplex (siteChartDiagram f))
  unfold characteristicDouble foldedKernelHKRDouble siteUnboundedHKR
  rw [HomologicalComplex₂.total.map_comp, HomologicalComplex₂.total.map_comp, HomologicalComplex₂.total.map_comp]
  congr 1
  change _ = _ ≫ mapBifunctorMap _ (𝟙 N) (curriedTensor _) _ ≫ mapBifunctorMap _ (𝟙 N) (curriedTensor _) _
  rw [tensorTotalFirstMap, tensorTotalFirstMap]
  rfl

abbrev exteriorRowIso (n : ℕ) : ((siteExteriorComplex f).extend ComplexShape.embeddingDownNat).X (-(n : ℤ)) ≅
    siteFormsPresheaf f n := (siteExteriorComplex f).extendXIso ComplexShape.embeddingDownNat rfl

abbrev normalizedExtendedHKR :=
  (ResolvedCap.mapExtendIso (diagramExtension (siteFoldRings f)) ComplexShape.embeddingDownNat
    (diagramBarComplex (siteChartDiagram f))).hom ≫ extendMap (siteFoldedBarHKR f) ComplexShape.embeddingDownNat

theorem normalizedExtendedHKR_degree (n : ℕ) :
    (normalizedExtendedHKR f).f (-(n : ℤ)) ≫ (exteriorRowIso f n).hom =
      (diagramExtension (siteFoldRings f)).map (barRowIso f n).hom ≫
        (siteScalarBarDegreeIso f n).hom ≫ siteSignedComparisonLevel f n := by
  let e := ComplexShape.embeddingDownNat
  have hh : e.f n = -(n : ℤ) := rfl
  unfold normalizedExtendedHKR exteriorRowIso
  rw [HomologicalComplex.comp_f, ResolvedCap.mapExtendIso_at _ _ _ hh,
    extendMap_f _ e hh]
  dsimp only [e] at *
  simp only [Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rfl

theorem characteristicDouble_degree (n : ℕ) (j : ℤ) :
    ((characteristicDouble f N).f (-(n : ℤ))).f j ≫
        (tensorRight (N.X j)).map (exteriorRowIso f n).hom =
      (siteUnreduced f (N.X j)).map ((barRowIso f n).hom ≫ siteNormalizedBarForm f n) ≫
        (diagonalCoefficient f (N.X j) (siteFormsPresheaf f n)).hom := by
  let R := tensorRight (N.X j)
  let P := (siteBarKernel f).X (-(n : ℤ))
  let V := diagramExtension (siteFoldRings f)
  let c := (coefficientDiagonalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) (N.X j)).app P
  let I := ResolvedCap.mapExtendIso V ComplexShape.embeddingDownNat (diagramBarComplex (siteChartDiagram f))
  let g := extendMap (siteFoldedBarHKR f) ComplexShape.embeddingDownNat
  change (c ≫ 𝟙 _ ≫ R.map (I.hom.f _) ≫ R.map (g.f _)) ≫ R.map _ = _
  simp only [Category.id_comp, Category.assoc, ← R.map_comp]
  have h := normalizedExtendedHKR_degree f n
  change (I.hom.f _ ≫ g.f _) ≫ _ = _ at h
  rw [Category.assoc] at h
  rw [h, coefficientDiagonalUnit_component, (diagramExtensionAdjunction (siteFoldRings f)).homEquiv_naturality_left]
  rfl

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction

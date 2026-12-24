module

public import TruthMines.Core.Geometry.Hodge.HKR.SingleCoefficientUnit
public import TruthMines.Core.Geometry.Hodge.HKR.SchemeAtiyahCharacter
public import TruthMines.Core.Geometry.Hodge.HKR.KernelUnitRow

/-! # The geometric characteristic restricts to the ordinary sheaf characteristic

The comparisons are built from the unique surviving column of the same
bar bicomplex. Both legs are compared before passing to the derived
category; the coefficient is identified by the ordinary sheaf counit. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S) (P : X.Modules)

abbrev oldBarToTotal := singleSheafKernelIso f P (unreducedKernelF f) (diagramBarComplex (siteChartDiagram f))
abbrev oldHochschildToTotal := singleSheafKernelIso f P (reducedKernelF f) (diagramBarComplex (siteChartDiagram f))
abbrev oldSheafDiagonalUnit := extendMap (((ordinaryModuleSheafification X).mapHomologicalComplex (.down ℕ)).map
    (coefficientBarToHochschild f (chartM P))) ComplexShape.embeddingDownNat
abbrev newSheafDiagonalUnit := ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map
    (coefficientTotalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) upZ (siteBarKernel f) (singleSite P))

theorem singleSheaf_diagonalSquare :
    (oldBarToTotal f P).hom ≫ newSheafDiagonalUnit f P =
      oldSheafDiagonalUnit f P ≫ (oldHochschildToTotal f P).hom := by
  let V := ordinaryModuleSheafification X
  let H := V.mapHomologicalComplex upZ
  let T := diagramBarComplex (siteChartDiagram f)
  let e := ComplexShape.embeddingDownNat
  let a := ResolvedCap.mapExtendIso ((unreducedKernelF f).obj (chartM P) ⋙ V) e T
  let b := ResolvedCap.mapExtendIso ((reducedKernelF f).obj (chartM P) ⋙ V) e T
  let k := (kernelAtSingleIso f P (unreducedKernelF f) (siteBarKernel f)).hom
  let l := (kernelAtSingleIso f P (reducedKernelF f) (siteBarKernel f)).hom
  let z := ((fixedDiagonalUnit f P).mapHomologicalComplex upZ).app (siteBarKernel f)
  let u := coefficientTotalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) upZ (siteBarKernel f) (singleSite P)
  have he : H.map z ≫ b.hom = a.hom ≫ oldSheafDiagonalUnit f P :=
    pointedExtendNat (whiskerRight (fixedDiagonalUnit f P) V) T
  have hb : H.map z = a.hom ≫ oldSheafDiagonalUnit f P ≫ b.inv := by
    rw [← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hu : H.map k ≫ H.map u = H.map z ≫ H.map l := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (singleCoefficient_diagonalUnit f P (siteBarKernel f))
  change (a.inv ≫ H.map k) ≫ H.map u = oldSheafDiagonalUnit f P ≫ b.inv ≫ H.map l
  rw [Category.assoc, hu, hb]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

abbrev oldSchemeAugmentation := extendedAugmentation (geometricCoefficientBar f P)
  (mappedAugmentation (ordinaryModuleSheafification X) (coefficientBarToSingle f (chartM P)) ≫
    (ChainComplex.single₀ _).map (ordinarySectionCounit P).hom)

private abbrev epsilonZeroWord := (barRowIso f 0).hom ≫ (diagramBarEpsilon (siteChartDiagram f)).f 0

private theorem singleRawAugmentation :
    (kernelAtSingleIso f P (unreducedKernelF f) (siteBarKernel f)).hom.f 0 ≫
        (rawSourceAugmentation f (singleSite P)).f 0 =
      (siteUnreduced f (chartM P)).map (epsilonZeroWord f) ≫
        (coefficientAugmentedUnit f (chartM P)).hom ≫ (atZeroCoeffIso P).inv := by
  let h := (atZeroCoeffIso P).inv
  let U := unreducedKernelF f
  let E := (diagramBimoduleAugmented (siteChartDiagram f)).right
  have hn := (U.map h).naturality (epsilonZeroWord f)
  have hu : (U.map h).app E ≫ (coefficientAugmentedUnit f ((singleSite P).X 0)).hom =
      (coefficientAugmentedUnit f (chartM P)).hom ≫ h := (pointKernelCoeffUnit f).hom.naturality h
  rw [kernelAtSingleIso_hom_f, Category.assoc, rawAugmentation_zero]
  change (U.map h).app _ ≫ (U.obj _).map (epsilonZeroWord f) ≫ _ = _
  rw [← Category.assoc, ← hn, Category.assoc, hu]

private theorem sheafCounit_atSingle :
    (ordinaryModuleSheafification X).map (atZeroCoeffIso P).inv ≫
      (complexChartCounit (sheafInZero P)).hom.f 0 ≫ (singleObjXSelf upZ 0 P).hom =
        (ordinarySectionCounit P).hom := by
  let j := singleObjXSelf upZ 0 P
  let V := ordinaryModuleSheafification X
  let E := ordinaryModuleEquiv X
  let h := j.inv
  have a := ordinaryAlreadySheafIso_naturality (E.inverse.map h)
  have b := E.counitIso.hom.naturality h
  simp only [Functor.comp_map, Functor.id_map] at b
  change V.map (E.inverse.map h).val ≫ ((ordinaryAlreadySheafIso _).hom ≫ E.counitIso.hom.app _) ≫ j.hom = _
  rw [← Category.assoc (V.map _) _ _, ← Category.assoc _ (ordinaryAlreadySheafIso _).hom, a,
    Category.assoc, b, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private abbrev rawFixedExtendIso := ResolvedCap.mapExtendIso
  ((unreducedKernelF f).obj (chartM P) ⋙ ordinaryModuleSheafification X)
    ComplexShape.embeddingDownNat (diagramBarComplex (siteChartDiagram f))

private theorem oldSchemeAugmentation_zero :
    ((rawFixedExtendIso f P).hom ≫ oldSchemeAugmentation f P).f 0 ≫ (singleObjXSelf upZ 0 P).hom =
      (ordinaryModuleSheafification X).map ((siteUnreduced f (chartM P)).map (epsilonZeroWord f) ≫
        (coefficientAugmentedUnit f (chartM P)).hom) ≫ (ordinarySectionCounit P).hom := by
  let e := ComplexShape.embeddingDownNat
  let he : e.f (0 : ℕ) = (0 : ℤ) := rfl
  simp only [oldSchemeAugmentation, rawFixedExtendIso, extendedAugmentation, mappedAugmentation,
    coefficientBarToSingle, HomologicalComplex.comp_f, extendSingleIso_hom_f,
    ResolvedCap.mapExtendIso_at _ _ _ he, extendMap_f _ e he, singleMapHomologicalComplex_hom_app_self,
    Functor.mapHomologicalComplex_map_f, single_map_f_self, Functor.comp_map, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_map_assoc, epsilonZeroWord]
  rfl

theorem singleSheaf_augmentationSquare :
    (oldBarToTotal f P).hom ≫ complexSchemeAugmentation f (sheafInZero P) = oldSchemeAugmentation f P := by
  let a := rawFixedExtendIso f P
  let V := ordinaryModuleSheafification X
  let H := V.mapHomologicalComplex upZ
  let k := (kernelAtSingleIso f P (unreducedKernelF f) (siteBarKernel f)).hom
  let d := rawSourceAugmentation f (singleSite P)
  have ha : complexSchemeAugmentation f (sheafInZero P) = H.map d ≫ (complexChartCounit _).hom := by
    simp only [complexSchemeAugmentation, d, rawSourceAugmentation, H, Functor.map_comp, Category.assoc]
  apply (cancel_epi a.hom).mp
  change a.hom ≫ (a.inv ≫ H.map k) ≫ _ = _
  rw [← Category.assoc a.hom, Iso.hom_inv_id_assoc, ha]
  apply HomologicalComplex.to_single_hom_ext
  apply (cancel_mono (singleObjXSelf upZ 0 P).hom).mp
  rw [oldSchemeAugmentation_zero]
  change (V.map (k.f 0) ≫ V.map (d.f 0) ≫ (complexChartCounit _).hom.f 0) ≫ _ = _
  rw [← Category.assoc (V.map _), ← V.map_comp, singleRawAugmentation]
  simp only [V.map_comp, Category.assoc, sheafCounit_atSingle]

/-- Before taking any HKR component or trace, restriction to a sheaf in
degree zero is exactly the previously constructed geometric characteristic,
under the canonical inclusion of the unique surviving column. -/
theorem complexSchemeCharacteristic_atSingle :
    complexSchemeCharacteristic f (sheafInZero P) =
      geometricCharacteristic f P ≫ Q.map (oldHochschildToTotal f P).hom := by
  let a := Q.map (complexSchemeAugmentation f (sheafInZero P))
  let x := Q.map (oldBarToTotal f P).hom
  let b := geometricCoefficientBarIso f P
  have hb : x ≫ a = b.hom := by
    change Q.map _ ≫ Q.map _ = _
    rw [← Q.map_comp, singleSheaf_augmentationSquare]
    change Q.map (extendMap _ _ ≫ _) = (Q.map _ ≫ Q.map _) ≫ 𝟙 _
    rw [Q.map_comp, Category.comp_id]
  have hu : x ≫ Q.map (newSheafDiagonalUnit f P) =
      Q.map (oldSheafDiagonalUnit f P) ≫ Q.map (oldHochschildToTotal f P).hom := by
    rw [← Q.map_comp, singleSheaf_diagonalSquare, Q.map_comp]
  apply (cancel_epi b.hom).mp
  change b.hom ≫ inv a ≫ _ = b.hom ≫ (b.inv ≫ _) ≫ _
  rw [← hb, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [hb, ← Category.assoc b.hom, Iso.hom_inv_id_assoc]
  exact hu

variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

/-- Under the old HKR coordinates (which include the symmetry placing the
coefficient on the left), the unbounded unit recovers the native sheaf
Ext component used by the bundle trace in every degree. -/
theorem singleCharacteristic_inBundleCoordinates (n : ℕ) :
    complexSchemeCharacteristic f (sheafInZero P) ≫ (Q.mapIso (oldHochschildToTotal f P)).inv ≫
      geometricHKRProjection f P n = (geometricCharacterComponent f P n).hom := by
  rw [complexSchemeCharacteristic_atSingle, Category.assoc, ← Q.map_comp_assoc,
    Iso.hom_inv_id, Q.map_id, Category.id_comp]
  exact (CategoryTheory.Abelian.Ext.homEquiv.apply_symm_apply _).symm

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction

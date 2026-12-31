module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.OrdinaryJetShift
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GradedBoundaryInterchange

/-! # Intrinsic source and cotangent coordinates for signed jet shifts -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]
variable (M : CochainComplex X.Modules ℤ) (n : ℤ)

def intrinsicCotangentIso : (complexJetSequence f M).X₁ ≅
    ((ordinaryExteriorAction f 1).mapHomologicalComplex upZ).obj M :=
  (NatIso.mapHomologicalComplex (ordinaryCotangentIdentification f) upZ).app M

theorem jetShift_sourceCoordinate :
    (complexJetShiftIso f M n).hom.τ₃ ≫ (complexChartCounit M).hom⟦n⟧' =
      (complexChartCounit (M⟦n⟧)).hom := by
  ext i : 1
  change 𝟙 _ ≫ (ordinarySectionCounit (M.X (i+n))).hom = (ordinarySectionCounit (M.X (i+n))).hom
  exact Category.id_comp _

theorem jetShift_targetCoordinate :
    (complexJetShiftIso f M n).hom.τ₁ ≫ (intrinsicCotangentIso f M).hom⟦n⟧' =
      (intrinsicCotangentIso f (M⟦n⟧)).hom ≫
        ((ordinaryExteriorAction f 1).mapCochainComplexShiftIso n).hom.app M := by
  ext i : 1
  change 𝟙 _ ≫ (ordinaryCotangentIdentification f).hom.app (M.X (i+n)) =
    (ordinaryCotangentIdentification f).hom.app (M.X (i+n)) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

theorem cochainAtiyah_coordinates :
    (cochainAtiyahWithForms f).app M = Q.map (complexChartCounit M).inv ≫
      triangleOfSESδ (complexJetSequence_shortExact f M) ≫ (Q.map (intrinsicCotangentIso f M).hom)⟦(1 : ℤ)⟧' := by
  change (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
  exact Category.assoc _ _ _

theorem derivedAtiyah_coordinates :
    (derivedJetAtiyah f).app (Q.obj M) ≫
      ((ordinaryExteriorAction f 1).mapDerivedCategoryFactors.hom.app M)⟦(1 : ℤ)⟧' =
    (cochainAtiyahWithForms f).app M := by
  unfold derivedJetAtiyah
  rw [Localization.liftNatTrans_app]
  let e := (ordinaryExteriorAction f 1).mapDerivedCategoryFactors
  change (𝟙 _ ≫ (cochainAtiyahWithForms f).app M ≫ (e.inv.app M)⟦(1 : ℤ)⟧') ≫ (e.hom.app M)⟦(1 : ℤ)⟧' = _
  rw [Category.id_comp, Category.assoc, ← (shiftFunctor _ (1 : ℤ)).map_comp,
    e.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

private theorem sourceShift_transport :
    Q.map (complexChartCounit (M⟦n⟧)).inv ≫ Q.map (complexJetShiftIso f M n).hom.τ₃ ≫
      (Q.commShiftIso n).hom.app (complexJetSequence f M).X₃ =
    (Q.commShiftIso n).hom.app M ≫ (Q.map (complexChartCounit M).inv)⟦n⟧' := by
  have h : (complexChartCounit (M⟦n⟧)).inv ≫ (complexJetShiftIso f M n).hom.τ₃ =
      (complexChartCounit M).inv⟦n⟧' := by
    apply (cancel_mono ((complexChartCounit M).hom⟦n⟧')).mp
    rw [Category.assoc, jetShift_sourceCoordinate, Iso.inv_hom_id, ← (shiftFunctor _ n).map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [← Q.map_comp_assoc, h]
  exact Q.commShiftIso_hom_naturality (complexChartCounit M).inv n

private theorem targetShift_transport :
    Q.map (intrinsicCotangentIso f (M⟦n⟧)).hom ≫
      ((((ordinaryExteriorAction f 1).mapHomologicalComplex upZ) ⋙ Q).commShiftIso n).hom.app M =
    Q.map (complexJetShiftIso f M n).hom.τ₁ ≫ (Q.commShiftIso n).hom.app (complexJetSequence f M).X₁ ≫
      (Q.map (intrinsicCotangentIso f M).hom)⟦n⟧' := by
  rw [Functor.commShiftIso_comp_hom_app, ← Q.map_comp_assoc]
  change Q.map ((intrinsicCotangentIso f (M⟦n⟧)).hom ≫ ((ordinaryExteriorAction f 1).mapCochainComplexShiftIso n).hom.app M) ≫ _ = _
  rw [← jetShift_targetCoordinate, Q.map_comp, Category.assoc, Q.commShiftIso_hom_naturality]

theorem intrinsicCochainAtiyah_shift :
    (cochainAtiyahWithForms f).app (M⟦n⟧) ≫
      (((((ordinaryExteriorAction f 1).mapHomologicalComplex upZ) ⋙ Q).commShiftIso n).hom.app M)⟦(1 : ℤ)⟧' =
    n.negOnePow • ((Q.commShiftIso n).hom.app M ≫ ((cochainAtiyahWithForms f).app M)⟦n⟧' ≫
      (shiftFunctorComm (DerivedCategory X.Modules) 1 n).hom.app
        (Q.obj (((ordinaryExteriorAction f 1).mapHomologicalComplex upZ).obj M))) := by
  let D := DerivedCategory X.Modules
  let H := (ordinaryExteriorAction f 1).mapHomologicalComplex upZ ⋙ Q
  let t := Q.map (intrinsicCotangentIso f M).hom
  have hc : (shiftFunctorComm D 1 n).hom.app _ ≫ t⟦n⟧'⟦(1 : ℤ)⟧' =
      t⟦(1 : ℤ)⟧'⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app _ :=
    ((shiftFunctorComm D 1 n).hom.naturality t).symm
  simp only [cochainAtiyah_coordinates, Category.assoc]
  rw [← (shiftFunctor D (1 : ℤ)).map_comp (Q.map (intrinsicCotangentIso f (M⟦n⟧)).hom) ((H.commShiftIso n).hom.app M),
    targetShift_transport]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% (shiftedIntrinsicJet_numericSign f M n), Linear.units_smul_comp,
    Linear.comp_units_smul]
  simp only [Category.assoc]
  rw [hc, reassoc_of% (sourceShift_transport f M n)]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

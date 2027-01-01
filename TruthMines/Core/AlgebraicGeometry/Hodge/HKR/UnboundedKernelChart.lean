module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KernelTotalEvaluation
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.RightEndpointProjection
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits

/-! # Genuine chart tensor for the two-ended action on complexes

Forget only the left scalar action on a chart. The projection replacing
the unreduced kernel action by tensor over its right endpoint commutes
with both differentials, including that of the coefficient complex. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped MonoidalCategory TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR
universe u
variable {C : Type u} [Category.{u} C] {R E : Cᵒᵖ ⥤ CommRingCat.{u}} (l r : R ⟶ E) (U : Cᵒᵖ)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev chartEval (A : Cᵒᵖ ⥤ CommRingCat.{u}) (U : Cᵒᵖ) :=
  PresheafOfModules.evaluation.{u} (A ⋙ forget₂ CommRingCat RingCat) U
abbrev coeffForget := chartEval R U ⋙ forget₂ (ModuleCat.{u} (R.obj U)) Ab.{u}
abbrev rightKernelSections := chartEval E U ⋙ ModuleCat.restrictScalars (r.app U).hom

theorem rightProjection_coefficient {M M' : PresheafOfModulesOfCommRing.{u} R} (g : M ⟶ M')
    (P : PresheafOfModulesOfCommRing.{u} E) :
    (forget₂ (ModuleCat.{u} (R.obj U)) Ab.{u}).map (((rightKernelSections r U).obj P) ◁ g.app U) ≫
        (forgetKernelIso (l.app U).hom (r.app U).hom (M'.obj U) (P.obj U)).inv =
      (forgetKernelIso (l.app U).hom (r.app U).hom (M.obj U) (P.obj U)).inv ≫
        (coeffForget U).map (((coefficientActionBifunctor l r).map g).app P) := by
  apply AddCommGrpCat.hom_ext
  ext z
  let R₀ := R.obj U
  let Y := (rightKernelSections r U).obj P
  change ↑(Y ⊗ M.obj U) at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul y m =>
    exact (forgetKernelIso_inv_tmul (l.app U).hom (r.app U).hom (M'.obj U) (P.obj U) y (g.app U m)).trans
      (congrArg (fun a => ((coeffForget U).map (((coefficientActionBifunctor l r).map g).app P)) a)
        (forgetKernelIso_inv_tmul (l.app U).hom (r.app U).hom (M.obj U) (P.obj U) y m).symm)

variable (P : CochainComplex (PresheafOfModulesOfCommRing.{u} E) ℤ)
variable (M : CochainComplex (PresheafOfModulesOfCommRing.{u} R) ℤ)
abbrev kernelDouble : HomologicalComplex₂ (PresheafOfModulesOfCommRing.{u} R) upZ upZ :=
  (((coefficientActionBifunctor l r).flip.mapBifunctorHomologicalComplex upZ upZ).obj P).obj M
abbrev rightChartDouble : HomologicalComplex₂ (ModuleCat.{u} (R.obj U)) upZ upZ :=
  (((curriedTensor (ModuleCat.{u} (R.obj U))).mapBifunctorHomologicalComplex upZ upZ).obj
    (((rightKernelSections r U).mapHomologicalComplex upZ).obj P)).obj
      (((chartEval R U).mapHomologicalComplex upZ).obj M)

def rightChartDoubleMap : doubleImage (forget₂ (ModuleCat.{u} (R.obj U)) Ab.{u}) (rightChartDouble r U P M) ⟶
    doubleImage (coeffForget U) (kernelDouble l r P M) :=
  HomologicalComplex₂.homMk (fun i =>
    (forgetKernelIso (l.app U).hom (r.app U).hom ((M.X i.2).obj U) ((P.X i.1).obj U)).inv)
    (fun i i' j _ => ((forgetKernelNatIso (l.app U).hom (r.app U).hom ((M.X j).obj U)).inv.naturality
      ((P.d i i').app U)).symm)
    (fun i j j' _ => (rightProjection_coefficient l r U (M.d j j') (P.X i)).symm)

instance : IsIso (rightChartDoubleMap l r U P M) := by
  have (i : ℤ) (j : ℤ) : IsIso (((rightChartDoubleMap l r U P M).f i).f j) :=
    inferInstanceAs (IsIso (forgetKernelIso (l.app U).hom (r.app U).hom ((M.X j).obj U) ((P.X i).obj U)).inv)
  have (i : ℤ) : IsIso ((rightChartDoubleMap l r U P M).f i) := HomologicalComplex.Hom.isIso_of_components _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- After forgetting the left action only, actual unbounded total
action and actual tensor of the restricted complex agree. -/
def rightChartTotalIso :
    ((forget₂ (ModuleCat.{u} (R.obj U)) Ab.{u}).mapHomologicalComplex upZ).obj ((rightChartDouble r U P M).total upZ) ≅
      ((coeffForget U).mapHomologicalComplex upZ).obj ((kernelDouble l r P M).total upZ) :=
  (totalImageIso _ _).symm ≪≫ HomologicalComplex₂.total.mapIso (asIso (rightChartDoubleMap l r U P M)) upZ ≪≫
    totalImageIso _ _

abbrev kernelDoubleArrow {P' : CochainComplex (PresheafOfModulesOfCommRing.{u} E) ℤ} (t : P ⟶ P') :=
  (((coefficientActionBifunctor l r).flip.mapBifunctorHomologicalComplex upZ upZ).map t).app M

abbrev rightDoubleArrow {P' : CochainComplex (PresheafOfModulesOfCommRing.{u} E) ℤ} (t : P ⟶ P') :=
  (((curriedTensor (ModuleCat.{u} (R.obj U))).mapBifunctorHomologicalComplex upZ upZ).map
    (((rightKernelSections r U).mapHomologicalComplex upZ).map t)).app
      (((chartEval R U).mapHomologicalComplex upZ).obj M)

theorem rightChartDouble_naturality {P' : CochainComplex (PresheafOfModulesOfCommRing.{u} E) ℤ} (t : P ⟶ P') :
    ((((forget₂ (ModuleCat.{u} (R.obj U)) Ab.{u}).mapHomologicalComplex upZ).mapHomologicalComplex upZ).map
        (rightDoubleArrow r U P M t)) ≫ rightChartDoubleMap l r U P' M =
      rightChartDoubleMap l r U P M ≫ ((((coeffForget U).mapHomologicalComplex upZ).mapHomologicalComplex upZ).map
        (kernelDoubleArrow l r P M t)) := by
  ext i j : 2
  exact (forgetKernelNatIso (l.app U).hom (r.app U).hom ((M.X j).obj U)).inv.naturality ((t.f i).app U)

theorem rightChartTotal_naturality {P' : CochainComplex (PresheafOfModulesOfCommRing.{u} E) ℤ} (t : P ⟶ P') :
    ((forget₂ (ModuleCat.{u} (R.obj U)) Ab.{u}).mapHomologicalComplex upZ).map
        (HomologicalComplex₂.total.map (rightDoubleArrow r U P M t) upZ) ≫ (rightChartTotalIso l r U P' M).hom =
      (rightChartTotalIso l r U P M).hom ≫ ((coeffForget U).mapHomologicalComplex upZ).map
        (HomologicalComplex₂.total.map (kernelDoubleArrow l r P M t) upZ) := by
  let H := forget₂ (ModuleCat.{u} (R.obj U)) Ab.{u}
  let V := coeffForget U (R := R)
  let x := rightDoubleArrow r U P M t
  let y := kernelDoubleArrow l r P M t
  let a := totalImageIso H (rightChartDouble r U P M)
  let a' := totalImageIso H (rightChartDouble r U P' M)
  let b := totalImageIso V (kernelDouble l r P M)
  let b' := totalImageIso V (kernelDouble l r P' M)
  let u := HomologicalComplex₂.total.map (rightChartDoubleMap l r U P M) upZ
  let u' := HomologicalComplex₂.total.map (rightChartDoubleMap l r U P' M) upZ
  let x' := HomologicalComplex₂.total.map (((H.mapHomologicalComplex upZ).mapHomologicalComplex upZ).map x) upZ
  let y' := HomologicalComplex₂.total.map (((V.mapHomologicalComplex upZ).mapHomologicalComplex upZ).map y) upZ
  have ha : x' ≫ a'.hom = a.hom ≫ (H.mapHomologicalComplex upZ).map (HomologicalComplex₂.total.map x upZ) :=
    totalImageMap_naturality H _ x
  have hb : y' ≫ b'.hom = b.hom ≫ (V.mapHomologicalComplex upZ).map (HomologicalComplex₂.total.map y upZ) :=
    totalImageMap_naturality V _ y
  have hu : x' ≫ u' = u ≫ y' := by
    dsimp only [x', u', u, y', x, y, H, V]
    rw [← HomologicalComplex₂.total.map_comp, rightChartDouble_naturality, HomologicalComplex₂.total.map_comp]
  change (H.mapHomologicalComplex upZ).map _ ≫ a'.inv ≫ u' ≫ b'.hom =
    (a.inv ≫ u ≫ b.hom) ≫ (V.mapHomologicalComplex upZ).map _
  rw [← cancel_epi a.hom, ← Category.assoc a.hom, ← ha, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, hu, Category.assoc, hb]
  simp [y]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

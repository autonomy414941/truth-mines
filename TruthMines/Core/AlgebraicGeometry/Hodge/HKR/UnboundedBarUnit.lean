module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexCoefficientAugmentation
public import Mathlib.Algebra.Homology.BifunctorHomotopy

/-! # The bar unit for arbitrary unbounded coefficient complexes

The right-linear local homotopy equivalence survives tensoring and the
signed direct-sum total. The resulting quasi-isomorphism descends to the
whole site, without assembling local contractions or testing Ext on charts. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory
open AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def tensorFirstHomotopyEquiv {R : Type u} [CommRing R] {P Q : CochainComplex (ModuleCat.{u} R) ℤ}
    (z : HomotopyEquiv P Q) (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomotopyEquiv (mapBifunctor P M (curriedTensor _) upZ) (mapBifunctor Q M (curriedTensor _) upZ) := by
  let F := curriedTensor (ModuleCat.{u} R)
  let G := (F.map₂HomologicalComplex upZ upZ upZ).flip.obj M
  refine ⟨G.map z.hom, G.map z.inv, ?_, ?_⟩
  · change Homotopy (G.map z.hom ≫ G.map z.inv) (𝟙 (G.obj P))
    rw [← G.map_comp, ← G.map_id]
    exact mapBifunctorMapHomotopy₁ z.homotopyHomInvId (𝟙 M) F upZ
  · change Homotopy (G.map z.inv ≫ G.map z.hom) (𝟙 (G.obj Q))
    rw [← G.map_comp, ← G.map_id]
    exact mapBifunctorMapHomotopy₁ z.homotopyInvHomId (𝟙 M) F upZ

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (M : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ)

abbrev siteTotalAugmentation :=
  HomologicalComplex₂.total.map (kernelDoubleArrow (siteEnvelopeLeft f) (siteEnvelopeRight f)
    (siteBarKernel f) M (siteBarKernelEpsilon f)) upZ

/-- No flatness or upper/lower boundedness condition on the coefficient
complex is needed for this augmentation. -/
theorem siteTotalAugmentation_quasiIso : QuasiIso (siteTotalAugmentation f M) := by
  apply presheafQuasiIsoOfEvaluations
  intro U
  let l := siteEnvelopeLeft f
  let r := siteEnvelopeRight f
  let a := siteBarKernelEpsilon f
  let H := forget₂ (ModuleCat.{u} ((siteRings X).obj U)) Ab.{u}
  let N := ((chartEval (siteRings X) U).mapHomologicalComplex upZ).obj M
  let t := HomologicalComplex₂.total.map (rightDoubleArrow r U (siteBarKernel f) M a) upZ
  obtain ⟨z, hz⟩ := rightEvalBarHomotopy f U
  have hzt : (tensorFirstHomotopyEquiv z N).hom = t := by
    change mapBifunctorMap z.hom (𝟙 N) (curriedTensor _) upZ = _
    rw [hz]
    simp [mapBifunctorMap, t, rightDoubleArrow, N, r, a]
  have ht : QuasiIso t := hzt ▸ inferInstanceAs (QuasiIso (tensorFirstHomotopyEquiv z N).hom)
  let φ := siteTotalAugmentation f M
  have hv : QuasiIso (((coeffForget U).mapHomologicalComplex upZ).map φ) :=
    (quasiIso_iff_of_arrow_mk_iso ((H.mapHomologicalComplex upZ).map t) _ (Arrow.isoMk' _ _
      (rightChartTotalIso l r U (siteBarKernel f) M) (rightChartTotalIso l r U (sitePointKernel f) M)
      (rightChartTotal_naturality l r U (siteBarKernel f) M a).symm)).mp
      (inferInstanceAs (QuasiIso ((H.mapHomologicalComplex upZ).map t)))
  exact (quasiIso_map_iff_of_preservesHomology _ H).mp hv

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

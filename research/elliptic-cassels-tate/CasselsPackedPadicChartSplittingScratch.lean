import CasselsRawPadicChartRepresentativeScratch
import CasselsActualTowerInflationCompositionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPackedPadicChartSplittingScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsUnramifiedFrobeniusGeneratorScratch CasselsPAdicCanonicalComparisonStageScratch
open CasselsPAdicInflatedUniformizerScratch
open CasselsRawPadicChartRepresentativeScratch CasselsRelativeLocalCharacterScratch
open CasselsH2ActualGaloisTowerScratch CasselsActualTowerInflationCompositionScratch
open CategoryTheory

variable {p : ℕ} [Fact p.Prime]

abbrev stageCohomology {B T : QStage p} (h : B ≤ T) : ModuleCat ℤ :=
  letI := inclusionAlgebra h
  relativeH2 B T

private abbrev incAlg {B T : QStage p} (h : B ≤ T) : Algebra B T :=
  (inclusionAlgebra h).toAlgebra

def stageInflate {B E T : QStage p} (hBE : B ≤ E) (hET : E ≤ T) (hBT : B ≤ T)
    (g : letI := incAlg hBE; IsGalois B E) :
    stageCohomology hBE ⟶ stageCohomology hBT := by
  let aBE := incAlg hBE
  let aET := incAlg hET
  let aBT := incAlg hBT
  let t : IsScalarTower B E T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let n : Normal B E := g.to_normal
  exact @towerInflation B E T _ _ _ aBE aET aBT t n

def stageRestrict {B C T : QStage p} (hBC : B ≤ C) (hCT : C ≤ T) (hBT : B ≤ T) :
    stageCohomology hBT ⟶ stageCohomology hCT := by
  let aBC := incAlg hBC
  let aCT := incAlg hCT
  let aBT := incAlg hBT
  let t : IsScalarTower B C T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact @towerRestriction B C T _ _ _ aBC aCT aBT t

structure StageDiagram (B E C T : QStage p) (hBE : B ≤ E) where
  U : QStage p
  M : QStage p
  hBU : B ≤ U
  hEM : E ≤ M
  hUM : U ≤ M
  hUC : U ≤ C
  hMT : M ≤ T
  gU : letI := incAlg hBU; IsGalois B U
  gM : letI := incAlg (hBE.trans hEM); IsGalois B M

variable {B E C T : QStage p}
variable (hBE : B ≤ E) (hBC : B ≤ C) (hET : E ≤ T) (hCT : C ≤ T)
variable (gE : letI := incAlg hBE; IsGalois B E)

def splitMap : stageCohomology hBE ⟶ stageCohomology hCT :=
  stageInflate hBE hET (hBE.trans hET) gE ≫
    stageRestrict hBC hCT (hBE.trans hET)

def StageDiagram.represented (D : StageDiagram B E C T hBE) (x : stageCohomology hBE) : Prop :=
  ∃ y : stageCohomology D.hBU,
    stageInflate hBE D.hEM (hBE.trans D.hEM) gE x =
    stageInflate D.hBU D.hUM (hBE.trans D.hEM) D.gU y

private theorem point_of_diagram_eq_zero (D : StageDiagram B E C T hBE)
    (x : stageCohomology hBE) (h : D.represented hBE gE x) :
    splitMap hBE hBC hET hCT gE x = 0 := by
  obtain ⟨y,hy⟩ := h
  let U := D.U
  let M := D.M
  let aBE := incAlg hBE
  let aBC := incAlg hBC
  let aET := incAlg hET
  let aCT := incAlg hCT
  let aBT := incAlg (hBE.trans hET)
  let aBU := incAlg D.hBU
  let aEM := incAlg D.hEM
  let aUM := incAlg D.hUM
  let aBM := incAlg (hBE.trans D.hEM)
  let aMT := incAlg D.hMT
  let aUT := incAlg (D.hUC.trans hCT)
  let aUC := incAlg D.hUC
  let tBEM : IsScalarTower B E M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let tBET : IsScalarTower B E T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let tBMT : IsScalarTower B M T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let tEMT : IsScalarTower E M T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let tBUM : IsScalarTower B U M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let tBUT : IsScalarTower B U T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let tUMT : IsScalarTower U M T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let tBCT : IsScalarTower B C T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let tUCT : IsScalarTower U C T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let nE : Normal B E := gE.to_normal
  let nM : Normal B M := D.gM.to_normal
  let nU : Normal B U := D.gU.to_normal
  exact @restriction_zero_of_middle_chart B E M T _ _ _ _
    aBE aBM aBT aEM aET aMT tBEM tBET tBMT tEMT nE nM
    U C _ _ aBU aUM aUT aBC aUC aCT tBUM tBUT tUMT tBCT tUCT nU x y hy

variable [FiniteDimensional ℚ_[p] B] [FiniteDimensional ℚ_[p] E]

private def canonicalDiagram (hD : comparisonChart B E hBE ≤ C) :
    StageDiagram B E C T hBE where
  U := comparisonChart B E hBE
  M := comparisonJoin B E hBE
  hBU := le_sup_left
  hEM := le_sup_left
  hUM := sup_le_sup hBE le_rfl
  hUC := hD
  hMT := sup_le hET (le_sup_right.trans (hD.trans hCT))
  gU := relativeResidueLiftStage_isGalois p B (comparisonResidueStage p B E hBE)
  gM := liftCompositum_isGalois p B E hBE (comparisonResidueStage p B E hBE) gE

private theorem canonical_represented (hD : comparisonChart B E hBE ≤ C)
    (x : stageCohomology hBE) :
    (canonicalDiagram hBE hET hCT gE hD).represented hBE gE x :=
  exists_rawChartRepresentative B E hBE gE x

/-- If the change of lower field contains the degree-matched chart,
the actual finite relative Brauer class is killed after inflation
and restriction. The chart and compositum are proof inputs, not
unfolded recursively while processing the concrete cohomology. -/
theorem splitMap_eq_zero (hD : comparisonChart B E hBE ≤ C) :
    splitMap hBE hBC hET hCT gE = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact point_of_diagram_eq_zero hBE hBC hET hCT gE (canonicalDiagram hBE hET hCT gE hD)
    x (canonical_represented hBE hET hCT gE hD x)

#print axioms splitMap_eq_zero

end CasselsPackedPadicChartSplittingScratch

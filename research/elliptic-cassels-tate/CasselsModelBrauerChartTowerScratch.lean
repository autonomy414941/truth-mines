import CasselsBrauerChartSplittingScratch
import CasselsPAdicAbsoluteUnramifiedCoverScratch
import CasselsPAdicAbsoluteBrauerExistenceScratch

set_option autoImplicit false
noncomputable section

namespace CasselsModelBrauerChartTowerScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsPAdicCanonicalComparisonStageScratch CasselsPAdicAbsoluteUnramifiedCoverScratch
open CasselsPAdicAbsoluteBrauerExistenceScratch CasselsAbsoluteH2ClosureModelScratch
open CasselsH2ActualGaloisTowerScratch CasselsRelativeLocalCharacterScratch
open CasselsBrauerChartSplittingScratch

variable {p : ℕ} [Fact p.Prime] (F E : QStage p)
variable [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
variable (hFE : F ≤ E)
variable (gE : letI := inclusionAlgebra hFE; IsGalois F E)

private abbrev E₀ := givenModelStage p F E hFE gE
private abbrev D := unramifiedModelStage p F (comparisonResidueStage p F E hFE)

set_option maxHeartbeats 70000 in
/-- In the true local closure, a finite class of the stage E/F is
split by any intermediate base containing its degree-matched chart. -/
theorem model_stageRestriction_transition_eq_zero
    {C W : FiniteGaloisIntermediateField F (Qpbar p)}
    (hEW : (E₀ F E hFE gE).toIntermediateField ≤ W.toIntermediateField)
    (hDC : (D F E hFE).toIntermediateField ≤ C.toIntermediateField)
    (hCW : C.toIntermediateField ≤ W.toIntermediateField)
    (x : relativeH2 F (E₀ F E hFE gE)) :
    letI : Algebra C W := (IntermediateField.inclusion hCW).toAlgebra
    letI : IsScalarTower F C W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    towerRestriction F C W (modelStageTransition hEW x) = 0 := by
  letI : CharZero F := TruthMines.Core.NumberTheory.Arith.Local.charZero p F
  let e := pAdicClosureModelComparison p F
  obtain ⟨y,hy⟩ := canonicalComparison_covers_modelStage p F e E hFE gE x
  exact relative_restriction_zero_of_absolute_chart e hEW hDC hCW x y hy.symm

#print axioms model_stageRestriction_transition_eq_zero

end CasselsModelBrauerChartTowerScratch

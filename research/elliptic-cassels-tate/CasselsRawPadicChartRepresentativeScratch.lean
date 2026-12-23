import CasselsPAdicCanonicalComparisonStageScratch

set_option autoImplicit false
noncomputable section

namespace CasselsRawPadicChartRepresentativeScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsUnramifiedCyclicStagesScratch CasselsUnramifiedFrobeniusGeneratorScratch
open CasselsPAdicCanonicalComparisonStageScratch CasselsPAdicRelativeInflationImagesScratch
open CasselsRelativeLocalCharacterScratch CasselsH2ActualGaloisTowerScratch

variable {p : ℕ} [Fact p.Prime]
variable (F E : QStage p) [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
variable (h : F ≤ E)
variable (g : letI := inclusionAlgebra h; IsGalois F E)

abbrev comparisonChart : QStage p := F ⊔ residueLift p (comparisonResidueStage p F E h)
abbrev comparisonJoin : QStage p := E ⊔ residueLift p (comparisonResidueStage p F E h)

/-- The genuine raw field-unit morphisms at the compositum, on
the same concrete fields used by the tower restrictions. -/
def RawChartRepresentative (x : letI := inclusionAlgebra h; relativeH2 F E) : Prop :=
  let R := comparisonResidueStage p F E h
  let U : QStage p := F ⊔ residueLift p R
  let M : QStage p := E ⊔ residueLift p R
  let hFU : F ≤ U := le_sup_left
  let hEM : E ≤ M := le_sup_left
  let hFM : F ≤ M := h.trans hEM
  let hUM : U ≤ M := sup_le_sup h le_rfl
  letI := inclusionAlgebra h
  letI := inclusionAlgebra hFU
  letI := inclusionAlgebra hEM
  letI := inclusionAlgebra hFM
  letI := inclusionAlgebra hUM
  letI : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower F U M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsGalois F E := g
  letI : IsGalois F U := relativeResidueLiftStage_isGalois p F R
  ∃ y : relativeH2 F U, towerInflation F E M x = towerInflation F U M y

set_option maxHeartbeats 65000 in
theorem exists_rawChartRepresentative (x : letI := inclusionAlgebra h; relativeH2 F E) :
    RawChartRepresentative F E h g x := by
  let R := comparisonResidueStage p F E h
  have hx : givenStageInflation p F E h R g x ∈
      (lowerUnramifiedInflation p F E h R).range := by
    rw [canonical_comparison_images_eq p F E h g]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,hy.symm⟩

#print axioms exists_rawChartRepresentative

end CasselsRawPadicChartRepresentativeScratch

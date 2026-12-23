import CasselsPadicRelativeModelInvariantScratch
import CasselsPackedPadicChartSplittingScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteModelInvariantNaturalityScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsPadicRelativeModelInvariantScratch CasselsAbsoluteH2ClosureModelScratch
open CasselsCanonicalPadicBrauerInvariantScratch CasselsPAdicAbsoluteBrauerExistenceScratch
open CasselsPackedPadicChartSplittingScratch CasselsUnramifiedResidueLiftsScratch
open CasselsRationalCircleTorsionScratch

variable {p : ℕ} [Fact p.Prime] (F E W : QStage p)
variable [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] W]
variable [CharZero F] [Finite (res F)]

/-- Once embedded in the same actual local closure, finite-stage
inflation changes neither the absolute class nor its invariant. -/
theorem finiteModelInvariant_stageInflate
    (hFE : F ≤ E) (hFW : F ≤ W) (hEW : E ≤ W)
    (gE : letI := inclusionAlgebra hFE; IsGalois F E)
    (gW : letI := inclusionAlgebra hFW; IsGalois F W)
    (x : stageCohomology hFE) :
    finiteModelInvariant p F W hFW gW (stageInflate hFE hEW hFW gE x) =
      finiteModelInvariant p F E hFE gE x := by
  let E₀ := finiteModelStage p F E hFE gE
  let W₀ := finiteModelStage p F W hFW gW
  let i := pAdicClosureModelComparison p F
  let k := canonicalPadicBrauerInvariant p F
  have h : E₀.toIntermediateField ≤ W₀.toIntermediateField := hEW
  have hx : modelStageInflation i W₀ (modelStageTransition h x) = modelStageInflation i E₀ x :=
    modelStageInflation_natural i h x
  exact congrArg k hx

#print axioms finiteModelInvariant_stageInflate

end CasselsFiniteModelInvariantNaturalityScratch

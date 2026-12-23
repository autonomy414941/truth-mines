import CasselsTateChoiceUniquenessScratch
import CasselsTateNativeFamilyTowerScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateActualChoiceScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open CasselsTateActualValueScratch CasselsTateStageRepresentationScratch.PointStage
open CasselsTateChoiceUniquenessScratch CasselsTateNativeFamilyTowerScratch
open CasselsRationalCircleTorsionScratch

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

theorem actualInflationStable : InflationStable W := by
  intro C T h v a b e
  exact IsLineValue_inflated C.le h W v a b e

/-- The homogeneous-space invariant sum on actual Sha is independent
of the representatives, the finite splitting stage, and the residual
and scalar corrections. -/
theorem existsUnique_casselsTate_value (x y : pointSha K W) :
    ∃! v : rationalModIntegers, IsCasselsTateValue W x y v := by
  obtain ⟨v,hv⟩ := exists_casselsTate_value W x y
  exact ⟨v,hv,fun _ hv' => casselsTate_value_unique W (actualInflationStable W) hv' hv⟩

#print axioms existsUnique_casselsTate_value

end CasselsTateActualChoiceScratch

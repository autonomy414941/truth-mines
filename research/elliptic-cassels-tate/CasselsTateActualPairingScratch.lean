import CasselsTatePairingScratch
import CasselsTateActualChoiceScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateActualPairingScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open CasselsTateActualValueScratch CasselsTateStageRepresentationScratch.PointStage
open CasselsTateNativeFamilyTowerScratch CasselsRationalCircleTorsionScratch

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

private theorem actual_inflation_stable : InflationStable W := by
  intro C T h v a b e
  exact IsLineValue_inflated C.le h W v a b e

/-- The alternating Cassels–Tate pairing for actual elliptic Sha
over any number field, with no finiteness or torsion-exponent premise. -/
def casselsTate : pointSha K W →+ (pointSha K W →+ rationalModIntegers) :=
  CasselsTatePairingScratch.casselsTate W (actual_inflation_stable W)

theorem casselsTate_formula (x y : pointSha K W) :
    IsCasselsTateValue W x y (casselsTate W x y) :=
  CasselsTatePairingScratch.casselsTate_formula W (actual_inflation_stable W) x y

theorem casselsTate_eq_lineSum {x y : pointSha K W} {v : rationalModIntegers}
    (h : IsCasselsTateValue W x y v) : casselsTate W x y = v :=
  CasselsTatePairingScratch.casselsTate_eq_lineSum W (actual_inflation_stable W) h

theorem casselsTate_alternating (x : pointSha K W) : casselsTate W x x = 0 :=
  CasselsTatePairingScratch.casselsTate_alternating W (actual_inflation_stable W) x

theorem casselsTate_skew (x y : pointSha K W) : casselsTate W x y = -casselsTate W y x :=
  CasselsTatePairingScratch.casselsTate_skew W (actual_inflation_stable W) x y

#print axioms casselsTate_formula
#print axioms casselsTate_eq_lineSum
#print axioms casselsTate_alternating
#print axioms casselsTate_skew

end CasselsTateActualPairingScratch

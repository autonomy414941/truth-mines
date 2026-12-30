module

public import TruthMines.Core.Verification.DegreeDiameterCertificate

/-!
# Statements for Degree-Diameter Problem Lower Bounds at Diameter 3 (`N(19, 3)` and `N(20, 3)`)

Declares the settled pure-kernel lower-bound propositions and claims for `N(19, 3) ≥ 2828`
and `N(20, 3) ≥ 2909`, reusing `TruthMines.Core.Verification.DegreeDiameter.DegreeDiameterLowerBound` from
`TruthMines.Core.Verification.DegreeDiameterCertificate`.
-/

@[expose] public section

namespace TruthMines.Results.DegreeDiameterBounds

open TruthMines.Core.Verification.DegreeDiameter

/-- Proposition asserting the improved lower bound `N(19, 3) ≥ 2,828`: there exists a connected
simple graph on `2,828` vertices of maximum degree at most `19` and diameter at most `3`. -/
def DegreeDiameterBound19_3 : Prop :=
  DegreeDiameterLowerBound 19 3 2828

/-- Proposition asserting the improved lower bound `N(20, 3) ≥ 2,909`: there exists a connected
simple graph on `2,909` vertices of maximum degree at most `20` and diameter at most `3`. -/
def DegreeDiameterBound20_3 : Prop :=
  DegreeDiameterLowerBound 20 3 2909

/-- Claim asserting `N(19, 3) ≥ 2,828`. -/
def Claim.degreeDiameter_19_3_ge_2828 : Prop :=
  DegreeDiameterLowerBound 19 3 2828

/-- Claim asserting `DegreeDiameterBound19_3`. -/
def Claim.degreeDiameterBound19_3_proved : Prop :=
  DegreeDiameterBound19_3

/-- Claim asserting `N(20, 3) ≥ 2,909`. -/
def Claim.degreeDiameter_20_3_ge_2909 : Prop :=
  DegreeDiameterLowerBound 20 3 2909

/-- Claim asserting `DegreeDiameterBound20_3`. -/
def Claim.degreeDiameterBound20_3_proved : Prop :=
  DegreeDiameterBound20_3

end TruthMines.Results.DegreeDiameterBounds

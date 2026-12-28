module

public import TruthMines.Results.FanSubfieldObstruction.Statement
public import TruthMines.Results.FanSubfieldObstruction.FiveSetDescent

set_option autoImplicit false

/-!
# Open Frontier Questions for `TruthMines.Results.FanSubfieldObstruction`

The three settled theorem suites live in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Open degree-two Chowdhury left-kernel rigidity conjecture `H4*(6)` for arbitrary
11-arcs in `PG(5, 81)` toward a degree-five normal rational curve (settled in
`Solution.lean` for both `GF(9)`-subfield 10-arc projection families `Glynn10` and `NRC10`). -/
def ElevenArcChowdhuryRigidityGF81 : Prop :=
  H4Star6.Statement (GaloisField 3 4)

/-- Open dimension-30 case of Segre's 1955 MDS conjecture over `GF(81)`: no `83`-arc exists
in `PG(29, 81)` (equivalently, no `[83, 30]_{81}` MDS code exists). -/
def MdsConjectureGF81DimensionThirty : Prop :=
  MdsGF81Dimension30.Statement

end TruthMines.FanSubfieldObstruction

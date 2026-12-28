module

public import TruthMines.Results.SumFreeSequenceReciprocalSum.Statement

/-!
# Open Questions on Erdős's Sum-Free Sequence (`A`-Sequence) Reciprocal Sum

Records the open questions beyond the settled upper bounds
`sumFreeReciprocalConstant ≤ 67 / 25 = 2.68` and `sumFreeReciprocalConstantGe2 ≤ 43 / 20 = 2.15`
proved in `TruthMines.Results.SumFreeSequenceReciprocalSum.Solution`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-! ## Open next questions in the vein -/

/-- **Sub-`2.5` Global Upper Bound on Erdős's Sum-Free Sequence Reciprocal Sum Constant**:
Does `sumFreeReciprocalConstant < 5 / 2 = 2.5` hold? With `2.0654 < R ≤ 67 / 25 = 2.68`
(combining Yang's 2009 construction and `sumFreeReciprocalConstant_le_67_div_25`), pushing the
global bound below `5 / 2` requires sharper density control on the `1 ∈ A` branch. -/
def SumFreeReciprocalConstantSub2_5 : Prop :=
  sumFreeReciprocalConstant < (5 : ℝ) / 2

/-- **Does Every Sum-Free Sequence with `a₁ ≥ 2` Have Reciprocal Sum at Most `2`?**:
Does `sumFreeReciprocalConstantGe2 ≤ 2` hold? Both `{2^k | k ≥ 0}` (achieving `2`) and the
published `> 2` constructions of Levine–O'Sullivan (1977), Abbott (1987), and Yang (2009) start
with `a₁ = 1`, whereas our certified upper bound `R_{a₁ ≥ 2} ≤ 43 / 20 = 2.15` leaves open
whether any sum-free set with minimum element `a₁ ≥ 2` can exceed `2`. -/
def RestrictedSumFreeReciprocalConstantAtMost2 : Prop :=
  sumFreeReciprocalConstantGe2 ≤ (2 : ℝ)

end TruthMines.SumFreeSequenceReciprocalSum

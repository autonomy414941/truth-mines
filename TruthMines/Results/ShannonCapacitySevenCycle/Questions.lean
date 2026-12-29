module

public import TruthMines.Results.ShannonCapacitySevenCycle.Statement

/-!
# Open Questions for the Shannon Capacity of the Seven-Cycle (`Θ(C₇)`)

Records the open questions beyond the pure-kernel `700`-coordinate cross-decomposition lower bound
`Θ(C₇) > 3258840783182449645800016987965 / 10^30` proved in
`TruthMines.Results.ShannonCapacitySevenCycle.Solution`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

open TruthMines.Core.Combinatorics

/-! ## Open next questions in the vein -/

/-- **Does the Shannon Capacity of the Seven-Cycle Exceed `3.26`?**:
Is `Θ(C₇) > 326 / 100 = 3.26`? -/
def ShannonCapacitySevenCycleExceedsThreePointTwoSix : Prop :=
  (326 : ℝ) / (100 : ℝ) < shannonCapacity (SimpleGraph.cycleGraph 7)

/-- **Strict Gap Below Lovász's Theta Function for the Seven-Cycle**:
Is `Θ(C₇)` strictly smaller than Lovász's upper bound
`ϑ(C₇) = 7 cos(π / 7) / (1 + cos(π / 7)) ≈ 3.317667`? -/
def ShannonCapacitySevenCycleStrictlyBelowLovaszTheta : Prop :=
  shannonCapacity (SimpleGraph.cycleGraph 7) <
    7 * Real.cos (Real.pi / 7) / (1 + Real.cos (Real.pi / 7))

end TruthMines.ShannonCapacitySevenCycle

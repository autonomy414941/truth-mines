module

public import TruthMines.Results.MetricTSPOneTwoGap.Statement
import TruthMines.Results.MetricTSPOneTwoGap.OneTwoTSPIntegralityGap

/-!
# Solution for the Unconditional `11 / 9` Subtour-LP Integrality Gap for Symmetric `(1,2)`-TSP
-/

set_option autoImplicit false

namespace TruthMines.Results.MetricTSPOneTwoGap

public theorem existsHamiltonianCycleElevenNinthsOfOneTwoMetric :
    Claim.existsHamiltonianCycleElevenNinthsOfOneTwoMetric :=
  exists_hamiltonianCycle_eleven_ninths_of_oneTwoMetric

end TruthMines.Results.MetricTSPOneTwoGap

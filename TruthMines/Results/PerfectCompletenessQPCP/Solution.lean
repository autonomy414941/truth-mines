module

public import TruthMines.Results.PerfectCompletenessQPCP.Statement
import TruthMines.Results.PerfectCompletenessQPCP.AdaptiveToNonAdaptive

/-!
# Proof Entry Point for `TruthMines.Results.PerfectCompletenessQPCP`

Exports the `Claim.*` bijection for `TruthMines.Results.PerfectCompletenessQPCP`.
-/

namespace TruthMines.Results.PerfectCompletenessQPCP

public theorem uniform_adaptive_to_nonadaptive_perfect_completeness :
    Claim.uniform_adaptive_to_nonadaptive_perfect_completeness := by
  intro q hq s s' hs0 hs1 hs'0 P hAdapt
  exact uniform_adaptive_to_nonadaptive_perfect_completeness_proof hq hs0 hs1 hs'0 hAdapt

end TruthMines.Results.PerfectCompletenessQPCP

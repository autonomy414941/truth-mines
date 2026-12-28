module

public import TruthMines.Results.LonelyRunnerMixedThresholds.Statement
import TruthMines.Results.LonelyRunnerMixedThresholds.Questions

set_option autoImplicit false

/-!
# Solutions: Mixed Loneliness Parameter Spaces in the Lonely Runner Conjecture

Public theorem proofs discharging `TruthMines.Results.LonelyRunnerMixedThresholds.Claim`.
-/

namespace TruthMines.Results.LonelyRunnerMixedThresholds

public theorem mixedLonelinessNonConvexAndNoFiniteConvexUnion : Claim.mixedLonelinessNonConvexAndNoFiniteConvexUnion :=
  TruthMines.LonelyRunnerMixedThresholds.mixedLonelinessNonConvexAndNoFiniteConvexUnion_proved

public theorem classicalLrcThreeInConvexHullOfOtherBoundary : Claim.classicalLrcThreeInConvexHullOfOtherBoundary :=
  TruthMines.LonelyRunnerMixedThresholds.classicalLrcThreeInConvexHullOfOtherBoundary_proved

public theorem mixedLonelinessNotFinitelyDetermined : Claim.mixedLonelinessNotFinitelyDetermined :=
  TruthMines.LonelyRunnerMixedThresholds.mixedLonelinessNotFinitelyDetermined_proved

end TruthMines.Results.LonelyRunnerMixedThresholds

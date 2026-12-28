module

public import TruthMines.Results.MetricVoting.Statement
import TruthMines.Results.MetricVoting.Separation
import TruthMines.Results.MetricVoting.TwoLevel.Sharp
import TruthMines.Results.MetricVoting.Four.Sharp
import TruthMines.Results.MetricVoting.ThreeTypes.Sharp
import TruthMines.Results.MetricVoting.Five.Sharp
import TruthMines.Results.MetricVoting.GroupScores.Main

/-!
# Solution for Randomized Metric Distortion Bounds

Proves all 18 `Claim.*` propositions declared in
`TruthMines.Results.MetricVoting.Statement` in 1-to-1 bijection.
-/

namespace TruthMines.Results.MetricVoting

public theorem prefix_pairwise_lower_bound : Claim.prefix_pairwise_lower_bound :=
  TruthMines.MetricVoting.prefix_pairwise_lower_bound

public theorem twoLevel_sharp : Claim.twoLevel_sharp :=
  fun hk D => TruthMines.MetricVoting.TwoLevel.sharp hk D

public theorem twoLevel_sharp_weak : Claim.twoLevel_sharp_weak :=
  fun hk D => TruthMines.MetricVoting.TwoLevel.sharp_weak hk D

public theorem twoLevel_sharp_generalized : Claim.twoLevel_sharp_generalized :=
  fun hk D => TruthMines.MetricVoting.TwoLevel.sharp_generalized hk D

public theorem twoLevel_uniform : Claim.twoLevel_uniform :=
  TruthMines.MetricVoting.TwoLevel.uniform

public theorem twoLevel_uniform_weak : Claim.twoLevel_uniform_weak :=
  TruthMines.MetricVoting.TwoLevel.uniform_weak

public theorem twoLevel_enclosure : Claim.twoLevel_enclosure :=
  TruthMines.MetricVoting.TwoLevel.enclosure

public theorem four_sharp : Claim.four_sharp :=
  TruthMines.MetricVoting.Four.sharp

public theorem four_sharp_weak : Claim.four_sharp_weak :=
  TruthMines.MetricVoting.Four.sharp_weak

public theorem four_enclosure : Claim.four_enclosure :=
  TruthMines.MetricVoting.Four.enclosure

public theorem threeTypes_sharp : Claim.threeTypes_sharp :=
  TruthMines.MetricVoting.ThreeTypes.sharp

public theorem threeTypes_sharp_weak : Claim.threeTypes_sharp_weak :=
  TruthMines.MetricVoting.ThreeTypes.sharp_weak

public theorem threeTypes_sharp_three : Claim.threeTypes_sharp_three :=
  TruthMines.MetricVoting.ThreeTypes.sharp_three

public theorem threeTypes_enclosure : Claim.threeTypes_enclosure :=
  TruthMines.MetricVoting.ThreeTypes.enclosure

public theorem five_sharp : Claim.five_sharp :=
  TruthMines.MetricVoting.Five.sharp

public theorem five_sharp_weak : Claim.five_sharp_weak :=
  TruthMines.MetricVoting.Five.sharp_weak

public theorem five_enclosure : Claim.five_enclosure :=
  TruthMines.MetricVoting.Five.enclosure

public theorem groupScores_distortion : Claim.groupScores_distortion :=
  fun f _ _ _ _ hf bound => TruthMines.MetricVoting.GroupScores.distortion f hf bound

end TruthMines.Results.MetricVoting

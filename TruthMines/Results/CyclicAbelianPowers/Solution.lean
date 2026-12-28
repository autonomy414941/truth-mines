module

public import TruthMines.Results.CyclicAbelianPowers.Statement
import TruthMines.Results.CyclicAbelianPowers.MainBound

/-!
# Proofs for Cyclic Avoidance of Abelian Powers
-/

namespace TruthMines.Results.CyclicAbelianPowers

/-- Machine-checked proof of `5 ≤ 𝒜(2) ≤ 6`. -/
public theorem binaryCyclicAbelianPowerThresholdAtMostSix_proved :
    Claim.binaryCyclicAbelianPowerThresholdAtMostSix_proved :=
  cyclicAbelianPowerThreshold_two_bounds

end TruthMines.Results.CyclicAbelianPowers

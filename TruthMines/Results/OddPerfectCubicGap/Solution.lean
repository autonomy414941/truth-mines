module

public import TruthMines.Results.OddPerfectCubicGap.Statement
import TruthMines.Results.OddPerfectCubicGap.Main

/-!
# Solutions for the Stretched-Exponential Cubic Gap for Odd Perfect Numbers
-/

namespace TruthMines.Results.OddPerfectCubicGap

public theorem prime_divisor_cubic_gap : Claim.prime_divisor_cubic_gap :=
  fun hN hq hd hk => prime_divisor_cubic_gap_proof hN hq hd hk

end TruthMines.Results.OddPerfectCubicGap

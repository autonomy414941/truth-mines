module

public import TruthMines.Results.IntegralTwists.Statement
import TruthMines.Results.IntegralTwists.Results

/-!
# Proofs for Distinct Integral Twists of a Separable Polynomial
-/

namespace TruthMines.Results.IntegralTwists

/-- Power-free twists of arbitrary separable polynomials in the range
n(k-1) > k. The implicit constant in the error may depend on F, k and ε. -/
public theorem power_twists : Claim.power_twists :=
  fun {_} {_} hF hn hk hg => _root_.IntegralTwists.power_twists hF hn hk hg

/-- Granville's integral-point conjecture, with a power saving.
The twist parameter d is signed. Neither solution coordinate is bounded. -/
public theorem quadratic_twists : Claim.quadratic_twists :=
  fun {_} hF hn => _root_.IntegralTwists.quadratic_twists hF hn

end TruthMines.Results.IntegralTwists

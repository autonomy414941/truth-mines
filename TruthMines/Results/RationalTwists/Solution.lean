module

public import TruthMines.Results.RationalTwists.Statement
import TruthMines.Results.RationalTwists.Results

/-!
# Proofs for Rational Points on Quadratic Twists
-/

namespace TruthMines.Results.RationalTwists

/-- Distinct signed twists with a nontrivial affine rational point,
with no restriction on the height of that point. -/
public theorem rational_twists : Claim.rational_twists :=
  fun {_} hf hd => _root_.RationalTwists.rational_twists hf hd

end TruthMines.Results.RationalTwists

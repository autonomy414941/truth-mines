module

public import TruthMines.Results.PowerTwists.Statement
import TruthMines.Results.PowerTwists.Results

/-!
# Proofs for Rational Points on Power Twists
-/

namespace TruthMines.Results.PowerTwists

/-- Count distinct signed m-free integers d with |d| ≤ D for which
d y^m = F(x) has a rational solution with y ≠ 0. No height restriction
is placed on x or y. The genus condition is r + m + gcd(m,r) < mr. -/
public theorem order_of_growth : Claim.order_of_growth :=
  fun {_} {_} hf hm hg => _root_.PowerTwists.order_of_growth hf hm hg

/-- Under the usual divisibility assumption in §11, the count is of
order D^(2/r). This leaves the asymptotic constant undetermined. -/
public theorem divisible_degree : Claim.divisible_degree :=
  fun {_} {_} hf hm hg hd => _root_.PowerTwists.divisible_degree hf hm hg hd

/-- If m does not divide the degree, the ratio to D^(2/r) tends to zero
even when several denominator scales contribute logarithmic factors. -/
public theorem nondivisible_degree : Claim.nondivisible_degree :=
  fun {_} {_} hf hm hg hd => _root_.PowerTwists.nondivisible_degree hf hm hg hd

/-- For every separable quartic, the number of signed cube-free twists
with a nontrivial affine rational point is of order D^(1/3) (log D)^2. -/
public theorem cubic_quartic : Claim.cubic_quartic :=
  fun {_} hf hr => _root_.PowerTwists.cubic_quartic hf hr

end TruthMines.Results.PowerTwists

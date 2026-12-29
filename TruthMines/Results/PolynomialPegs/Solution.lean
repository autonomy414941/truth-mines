module

public import TruthMines.Results.PolynomialPegs.Statement
import TruthMines.Results.PolynomialPegs.Inscription

/-!
# Proof of Polynomial Inscriptions on Winding Arcs

Proves `Claim.polynomial_inscriptions` by delegating to
`TruthMines.PolynomialPegs.polynomial_inscriptions`.
-/

namespace TruthMines.Results.PolynomialPegs

/-- In every tail of a winding arc with no exponential upper bound
on its radius, inscribe any 2d+2 distinct concyclic points by a complex
polynomial of degree exactly d, injectively on those points.

The parameter μ depends only on the nodes. Between points of comparable
radii the change in angle may differ from elapsed time by any fixed bound.
After a fixed delay the squared radius can never exceed its earlier value
by a factor greater than 1/μ. Both coordinates may reverse repeatedly. -/
public theorem polynomial_inscriptions : Claim.polynomial_inscriptions :=
  fun hd hn z hin c R hR hc =>
    TruthMines.PolynomialPegs.polynomial_inscriptions hd hn z hin c R hR hc

end TruthMines.Results.PolynomialPegs

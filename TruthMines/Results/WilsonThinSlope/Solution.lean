module
public import TruthMines.Results.WilsonThinSlope.Statement
import TruthMines.Results.WilsonThinSlope.Limits

/-!
# Finite part of the straight-link flux integral

The theorem concerns the explicit one-loop lattice integral in the statement.
For its derivation and the conventions for gauge fixing, coarse orbit volume
and neutral color, see part I of `papers/WilsonThinSlope.md`.
The identification of the integral with that expansion is separate from the
formal statement. No positive-coupling mass gap is asserted.

## Proof structure

* `Shell` and `Regulation` compute the exact logarithmic integrals on annuli
  by radial integration and a permutation of the two coordinate planes.
* `JetLaws` through `FlatValues` evaluate the two endpoint symbols, including
  the contribution from the longitudinal inverse. Compact sets of radial
  parameters control the remaining terms and their first derivatives.
* `Parseval` and `Summation` give both a matrix-valued Fourier identity
  for the straight wire and an estimate for its concentration. The estimates
  are uniform in the alias perpendicular to the wire.
* `Green` and `FlatError` isolate the three-dimensional lattice Green
  integral, including all noncentral aliases. Its strict positivity and
  the power of the blocking factor multiplying it determine the crossover
  radius. `Split` expresses the exact rescaled covariance as a convex
  combination and `Envelope` keeps the inverses regular.
* `Majorant` and `Limits` verify the uniform bounds and two pointwise
  limits. `TwoScales` supplies a dominated convergence argument with two
  changes of scale. `FinitePart` puts the annular terms back into the integral.
-/

namespace TruthMines.Results.WilsonThinSlope

public theorem straightSlope : Claim.straightSlope :=
  slope_by_twoScales two_scales

end TruthMines.Results.WilsonThinSlope

# Proper-time maximization in Lorentzian normal regions

This is the finite piecewise smooth version of
[Minguzzi, Lorentzian causality theory (2019), Theorem 2.9](https://doi.org/10.1007/s41114-019-0019-x).
It uses the actual native smooth future causal curves and their integral
proper time, the actual normal exponential domain, and the Lorentzian
metric and Levi-Civita geodesics of the existing theory.
The main theorem, `NormalChartAt.local_properTime_maximization`, applies
to every vector in the closed future causal cone of the center in
every genuine star-shaped normal chart. The genuine affine radial
geodesic attains the sharp bound, equal to the square root of the
negative squared initial norm; every finite chain of native future
causal pieces contained in the region has at most that proper time.
Equality holds if and only if the full image of the chain is precisely
the radial exponential image, including null vectors and the constant
path. In particular, no causal convexity of the region in the ambient
spacetime is needed. The adopted normal causal characterization and the endpoint form
`NormalChartAt.local_properTime_of_causal_endpoint` cover all endpoints
reachable by relative causal curves.

* [ReverseSchwarz](ReverseSchwarz.lean): pointwise reverse Cauchy--Schwarz
  for the actual metric, with equality exactly when two nonzero future
  causal vectors are positively proportional. The null equality case
  is established using the positive observer-orthogonal subspace.
* [Paths](Paths.lean): genuine proper-time integral of each established
  smooth piece and finite causal chains with retained curve witnesses;
  the existential closure of these chains is the existing relative
  causal relation.
* [RadialPotential](RadialPotential.lean): native Gauss pairing and
  relative cone preservation give the radial square derivative and
  the actual speed inequality. A nonzero causal piece cannot return
  to the radial origin at an interior parameter.
* [Comparison](Comparison.lean): the radial squared time is monotone,
  its zero set is an initial interval, and the proper-time comparison
  is continuous across the null boundary. No square root derivative at
  zero is assumed. This proves the sharp proper-time bound on each
  piece and pointwise equality in reverse Schwarz when attained.
* [Equality](Equality.lean): equal proper time gives a positively
  increasing radial parameter throughout every piece. Conversely the
  true proper time of a causal piece on the radial ray equals the
  radial potential increment by the fundamental theorem of calculus.
* [Maximization](Maximization.lean): telescope the increments along
  arbitrary finite chains; combine the equality images; construct
  the actual maximizing radial piece (or constant path).

The comparison is relative to the normal region and to the existing
piecewise smooth regular causal curve convention (and trivial path).
No claim is made for curves that leave the neighborhood, no extension
to absolutely continuous causal curves is asserted, and no global
Lorentzian distance or global causality assumption is needed.

# Local SU(N) logarithmic means and Wilson contours

For finite native SU(N) data, a chart of radius ρ about C consists of
relative elements C⁻¹U = exp(A) where A is skew-adjoint, traceless, and has
operator norm at most ρ. The trace condition matters even at small norm:
central SU(N) matrices can approach the identity in unbounded rank while
their principal-log trace remains a nonzero multiple of 2πi. The package
uses the existing principal matrix logarithm and the trace theorem along
actual small special-unitary paths, not a second branch of logarithm.

- [Remainders](Remainders.lean) derives noncommutative Lipschitz estimates
  for the exp and log remainders and specializes the existing
  [four-factor BCH](../FourFactorBCH.lean) to two factors.
- [FixedPoint](FixedPoint.lean) gives the function `sunLogMean` on any
  common chart with 0 ≤ ρ ≤ 1/128 and weights nonnegative and summing to
  one. Its actual SU(N) value has chart radius at most 5ρ/4 and is unique
  within radius 4ρ. The operator-norm error of the linear log average is
  at most 111ρ³: the averaged quadratic commutator reduces to the
  commutator with the existing O(ρ²) error. In a common chart,
  `sunLogMean_lipschitz` bounds the change by six times the weighted
  sum of the input distances.
- [Equivariance](Equivariance.lean) proves that *any* two centers that
  admit the whole ρ-cloud give the same mean, not just centers selected
  from the cloud. It also proves left/right transport, inversion,
  permutation, and the equivalent published logarithmic equation.
- [WilsonContour](WilsonContour.lean) gives the actual function
  `wilsonDetourMeanSmallField` and its gauge covariance. A rectangular
  detour first moves along a transverse straight path, then along the
  desired axis, then returns along the reversed transverse path. The
  native non-Abelian Stokes word supplies its chart whenever the
  rectangle area times the elementary plaquette chart radius ε is at
  most ρ/2, with ε ≤ 1/16. The stated small-field hypothesis bounds
  **every** elementary plaquette of the finite torus. The mean takes
  the same two endpoint gauge
  factors as each detour. The straight path is the one in
  [WilsonBlockSpin.Holonomy](../../WilsonBlockSpin/Holonomy.lean). In the
  two-step longitudinal geometry it uses the same two ordered fine
  links as [coarseLongitudinalLink](../../BalancedTubeBlockSpin.lean);
  that existing balanced-tube disintegration is unchanged.

The classical unweighted equation is Bałaban,
[*Communications in Mathematical Physics* 109 (1987), pp. 253–254,
(0.10)–(0.11)](https://scispace.com/pdf/renormalization-group-approach-to-lattice-gauge-field-3ygai0vxt1.pdf#page=5),
crediting Federbush. Equation (0.10) sets the sum of the logs of
V Uᵢ⁻¹ to zero with inputs in a small neighborhood of V; Eq. (0.11)
takes the group mean of the contour variables with common endpoints.
We use probability weights; equal weights recover the displayed sum.
The Wilson application here is a family of one-transverse-axis
rectangular detours, not all shortest coordinate-permutation contours
in Bałaban's block gauge or a full multi-axis averaging map.
Compare [Pennec–Arsigny, Eq. (10), Theorem 12](https://www.cis.upenn.edu/~cis6100/Bi-Invar-Means-Pennec.pdf)
for the general local exponential barycenter and
[Karcher (1977)](https://doi.org/10.1002/cpa.3160300502) for the
Riemannian center of mass. This package does not claim a complexified
analytic continuation, an estimate on the probability of the small-field
condition, a full ultraviolet stability step, or the continuum mass gap.

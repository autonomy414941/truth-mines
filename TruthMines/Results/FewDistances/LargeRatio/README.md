# A uniform 25-point bound at large distance ratios

The Lean result is
`SWLargeFinal.three_dimensional_two_distances_large_ratio_25_finset`
within this package. There exists a constant `R₀ > 3` such that, in
any real three-dimensional normed space, a finite set whose distinct
pairwise distances are `short > 0` or `long`, and satisfying
`R₀ * short < long`, has at most 25 points. The threshold is independent
of the norm. The proof uses compactness across finitely many class-size
profiles and does not give a numerical value.

This is a partial result on [Swanepoel's conjecture](https://arxiv.org/abs/0712.0953).
In the three-dimensional two-distance case the conjecture gives 27
without a restriction on the distance ratio, with an equality condition
on the unit ball. This contribution leaves the ratio interval between
3 and the uniform threshold open for general norms. It does not prove
the all-ratio conjecture.

## Proof

Normalize the long distance to one. When the short distance is less
than one half, the relation of being equal or at the short distance
partitions the points into equilateral classes; a set of representatives
is itself equilateral. The proof treats its class profiles as follows.

- There are at most eight points in any equilateral class and at most
  eight classes. The usual near-cube shape of seven equilateral points
  is reproved; an eighth point completes the cube, with the norm in
  that chart exactly the sup norm.
- A short class with seven points rules out two further classes.
  Seven long-distance classes give a total of at most 18; eight long
  classes are singletons. Four or fewer classes of size at most six
  total at most 24.
- The five- and six-class branches have the genuinely asymptotic step.
  A finite-coordinate normalization and one subsequence produce a
  single realized norm from finitely many oriented support witnesses,
  retaining the class sizes and the short offset data. Exact geometric
  counts give 25 in each limit, including varying norms and degenerate
  cases. There are finitely many profiles, so the bound has a common
  threshold rather than a threshold that depends on the norm.

All auxiliary geometric classifications used in the dependency chain
are Lean results, not assumptions. The known seven-point normal form
is [Schürmann and Swanepoel, Theorems 2.4 and 5.8](https://msp.org/pjm/2006/228-2/pjm-v228-n2-p08-p.pdf).
The proof here derives its six-point parallel-layer split by an affine
Gale transform with an exact finite sign check, and uses exposed face
incidence for the seven-point bridge.

The closest located bound for unrestricted three-dimensional norms is
[Correia's 37-point preprint](https://doi.org/10.5281/zenodo.24998761).
That preprint proves 27 when the ratio is at most three or the unit ball
is a polytope with at most four pairs of opposite facets. The large-ratio result here
has a different scope; it is stronger in that regime and does not
improve Correia's small-ratio or facet-restricted equality theorem.

The common exact geometry is in `SixGeometry`, `PrismGeometry`, and
`NearCubeNorm`; these modules are shared by the limit argument and
the seven/eight-point reconstruction. `Five` and `Six` are the compactness
branches, and `Main` connects all the branches to an actual finite set.

The Lean API uses universe-zero ambient types. Every finite-dimensional
real normed space of dimension three has an isometric coordinate model
in that universe, so the mathematical statement has no universe restriction.

## Verification

Build `TruthMines.Results.FewDistances.LargeRatio.Main` (or [`../Solution.lean`](../Solution.lean) for `Claim.three_dimensional_two_distances_large_ratio_25_finset`, stated in [`../Statement.lean`](../Statement.lean)) and audit the compiled
modules with the standard Lean verifier. The final finite-set theorem
uses only propositional extensionality, choice, and quotient soundness.

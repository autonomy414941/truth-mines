# Circle filling area

Status: parked

## Target
Gromov's filling area conjecture for the circle. An orientable isometric
filling of a circle of length 2π should have area at least 2π, in any
genus. See [Briggs and Wells](https://arxiv.org/abs/2602.17859).
A combinatorial target is the asymptotic Ngoc–Tuza bound for the
order of a 4-chromatic graph of odd girth 2k+1.

## Central gap
Draft #483 proves conditional reductions for parametrized integral
chains. For unit squares in the distance-word model with a signed
boundary of length 2n it needs at least (1−o(1))n²/2 squares.
Folding a refined boundary gives a non-3-colorable graph.
A lower bound of (2−o(1))k² vertices in odd girth 2k+1 would suffice.
The bound proved in #496 has leading coefficient 1.0051.
A separate step would connect the patch hypotheses to arbitrary
smooth fillings.

## Ruled out
- **Argument (literature).** A sharp linear calibration valid on
  rational chains of the same mass would contradict the rational
  examples reported by [Peng and Wu](https://doi.org/10.5281/zenodo.25225595).
  This does not decide the integral problem.
- **Lean (#564).** A sharp rational lower bound in the bipartite
  injective hull fails already on the 14-cycle. An exact integer
  check found 41 oriented squares with boundary twice that cycle.
  On the same graph integer edge weights of square circulation at
  most 16 have boundary circulation 328. Thus the rational minimum
  is 41/2 while a single circuit costs 21. For every fixed boundary
  multiplicity m ≥ 2 the savings start precisely at length 14.
  This resolves the threshold asked for in
  [Cossarini §14.1](https://arxiv.org/abs/2009.02415).

- **Computation (integer inequalities, no Lean).** In the same
  bipartite hull, a 27-square single-copy filling at length 16
  is impossible even though the rational LP gives about 26.64286.
  See the working log for the dual certificates conditioned on the
  presence of one boundary square. This isolated finite step is not
  a submission.

## Next
Find a scalable version of the conditional dual method or exploit the
topology of integral fillings. In the 14-cycle example the doubled
boundary lifts to one 28-step disk boundary, not two disconnected
14-step boundaries. Look for an uncrossing argument controlling the
extra freedoms on a surface with handles. No proof for arbitrary
lengths at multiplicity one is known here.

## Branch / PR
Draft [#483](https://github.com/tomato414941/truth-mines/pull/483)
on `circle-filling-area`. Its conditional reductions are not a solution.

[Merged PR #564](https://github.com/tomato414941/truth-mines/pull/564)
on `discrete-circle-threshold` resolves the first rational saving.


## Antipodal intersection branch
**Hand argument, not a new area bound.** For n arcs with pairwise alternating boundary endpoints, if the arcs are pairwise disjoint, close them across a capping disk. The mod-2 intersection matrix of the closed curves is I+J, of rank n (even n) or n-1 (odd n). Hence n<=2g+1. This only bounds the independence number of the intersection graph, giving genus-dependent density, insufficient to improve Briggs-Wells in arbitrary genus. For antipodal length-pi geodesics with starting angles delta apart in [0,pi], an intersection at arc-length coordinates x,y satisfies |x-y|<=delta and delta<=x+y<=2pi-delta, by the four boundary-distance comparisons. The next test is whether these positions and the isometric boundary supply a genus-independent obstruction to concentrated missing intersections; no such obstruction is verified. Keep proper interior arcs distinct from minimizing boundary arcs when passing from combinatorics to metric surfaces.


**Obstruction, hand construction.** A smooth isometric disk filling with area tending to 2pi need not possess any proper exact shortest antipodal arc. Add an arbitrarily thin product cylinder to a cap whose warping dominates the hemisphere warping cos(t), equals 1 near the joining equator, and equals cos(t) outside an arbitrarily short transition interval. The cap boundary is isometric by metric domination and its own boundary circle. Every route entering the cap has first and last product-cylinder segments whose positive radial traversal makes them strictly longer than their angular endpoint distances; all other intervening excursions cannot shorten the angular distance (replace cap excursions by their boundary distances, or collapse the product radially and use cap domination). Routes staying in the cylinder that leave the outer boundary likewise have strictly greater length. Thus the boundary semicircles are the only antipodal minimizers, even near the optimal area. Reopen the geodesic-intersection branch only with a quantitative route using near minimizers forced beyond the boundary collar, or a replacement independent of proper minimizers. No new lower bound, Lean theorem, or PR is claimed.

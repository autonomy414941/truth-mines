# Circle filling area

Status: open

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

## Next
Examine the geometry of the multiplicity-two saving, and test
single-copy fillings beyond the linear relaxation. At length 16
the numerical rational bound is below 27, so integer rounding
alone no longer certifies the conjectured 28.

## Branch / PR
Draft [#483](https://github.com/tomato414941/truth-mines/pull/483)
on `circle-filling-area`. Its conditional reductions are not a solution.

[PR #564](https://github.com/tomato414941/truth-mines/pull/564)
on `discrete-circle-threshold` resolves the first rational saving.

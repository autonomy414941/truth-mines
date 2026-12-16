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

## Next
Look for a global counting argument on the bipartite double cover,
or exploit the specific signed boundary condition on squares.
Track odd-cycle distances together with the cost of changing a cut.

## Branch / PR
Draft [#483](https://github.com/tomato414941/truth-mines/pull/483)
on `circle-filling-area`. Its conditional reductions are not a solution.

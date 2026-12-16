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
- **Computation.** A sharp rational lower bound in the bipartite
  injective hull fails already on the 14-cycle. An exact integer
  check found 41 oriented squares with boundary twice that cycle.
  On the same graph integer edge weights of square circulation at
  most 8 have boundary circulation 164. Thus the rational minimum
  appears to be 41/2 while a single circuit costs 21.

## Next
Certify the first strict gap in [Cossarini §14.1](https://arxiv.org/abs/2009.02415)
in Lean, including sharp lower bounds through the 12-cycle and
propagation to larger cycles. Examine how the integral 14-cycle
obstruction can be used beyond the linear relaxation.

## Branch / PR
Draft [#483](https://github.com/tomato414941/truth-mines/pull/483)
on `circle-filling-area`. Its conditional reductions are not a solution.

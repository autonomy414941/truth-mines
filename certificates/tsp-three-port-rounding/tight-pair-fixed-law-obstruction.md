# Fixed-law obstruction for tight two-pair contraction

Take a seven-slot local point with prescribed unit edges 34 and 56
and residual weight 1/2 on the cycle with sorted edges
01,06,13,23,25,45,46. A robust law, in that residual edge order
followed by 34,56, is

| Even port | Multiplicity vector | Probability |
|---|---|---|
| 2 | 011022112 | 1/6 |
| 2 | 011200112 | 1/6 |
| 1 | 101010111 | 1/3 |
| 0 | 110101011 | 1/3 |

Expand the former unit edge 34 into marked pairs 34 and 56, and
relabel the old 56 as 78. The nine-slot residual half support has
edges 01,08,13,24,27,57,68,35,46. The last two are the positive
diagonal entries of the internal two-by-two bundle. Its four-slot
internal union has residual cut weight two.

We require the lift to preserve the joint boundary multiplicities
of the displayed compressed law on the first seven edges in each
row, allowing arbitrary refinements of each row. In every row, the
external multiplicity at new vertex 3 has parity opposite to that
at new vertex 5. Let p be the parity of the lifted internal edge
35. Since the old fixed units are the only other incident edges,
the parities on 34 and 56 equal those external parities each
XOR p. Hence exactly one of these two fixed units is even in every
lifted state, regardless of whether multiple internal traversals
or extra mixing are allowed. The robust unit budget requires each
even probability to be at most 1/3, because a unit of odd parity is
charged one and a unit of even parity two. The sum of the required
probabilities is at most 2/3, but it is one in any preserving lift.

The attached checker verifies the two local points, all reduced
rows, and the two possible internal parities with integer arithmetic.
The result rules out treating an arbitrary compressed law as a
black box. It does not rule out selecting a different law or give
a counterexample to the existing complete nine-slot theorem.

For an explicit positive control, in the displayed nine-edge order
followed by 34,56,78, the vectors 101010110211, 011200101122,
110012011111 for even ports 1,2,0 respectively give a robust law
when each has probability 1/3. Thus the obstruction is genuinely
to preserving the given joint boundary law, not to local rounding.

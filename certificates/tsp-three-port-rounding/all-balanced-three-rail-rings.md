# All balanced capless three-rail rings

Let a cycle consist of disjoint blocks, each made of three disjoint
unit-weight paths of positive length. Join consecutive blocks with
arbitrary nonnegative real doubly stochastic 3-by-3 matrices at the
seams. If the resulting point satisfies the subtour inequalities,
there is a distribution of connected Eulerian spanning multigraphs
with every expected edge multiplicity at most four-thirds its
fractional weight. This imposes no bound on ring length, no restriction
to two matching choices, and no limit on the number of overlapping
seams. It does not treat caps, additional ports, or arbitrary metric TSP.

## Trace inequalities
A cut splitting two unit edges pays at least two. With one split, the
incoming and outgoing sides of that block differ in cardinality by
one, so some seam pays at least one more by balance. With no split, a
change in successive cardinalities pays at least its absolute size, so
unless all cardinalities agree their total is at least two. The only
remaining nontrivial cases have one selected rail in every layer (or
the complement). For a closed label trace the required inequality is
that its loss, the sum of one minus its selected weight at each seam,
is at least one. This applies to all ring lengths at least two.

## Rank at a feasible vertex
Let F be the product of support faces of the doubly stochastic
matrices at a feasible vertex. Thus zero entries are fixed on F, and
unit entries also are fixed by their row sums. Every supported entry
is positive at the vertex, so it is in the relative interior of F.
The tight trace derivatives must span the dual of the direction
space of F; otherwise a nonzero direction annihilating them could be
perturbed with either sign. A tight trace using a zero edge contributes
zero derivative, since all other selected edges then have weight one.

Join two distinct positive-support tight traces when they share a
label in any layer. If they are joined, there is a divergence seam
and a convergence seam. At divergence their two different transitions
share a row, and at convergence share a column, so the sum of the two
losses at either seam is at least one. The total loss of the two
traces is two. Thus exactly these two seams contribute, at each of
them their two edges exhaust the entire positive support of the
shared row or column, and all their other selected edges have
weight one. In particular, as affine forms on F, the two total
losses add to the constant two, and their derivatives are opposite.

Consequently each connected component of this trace graph supplies
at most one independent derivative on F. Traces in different
components cannot share a label in any layer, and there are only
three labels. Therefore dim F<=3. Every nonpure seam contributes
at least one dimension (a positive support face that is a point
is a permutation matrix by Birkhoff). At most three seams remain
nonpure at a vertex. Absorb pure seams into rails.

## Residual vertex classification
There is no vertex with exactly one nonpure seam: a positive-support
trace can only earn positive loss there, but its loss there is strictly
less than one. Thus all tight trace derivatives vanish, incompatible
with a positive-dimensional face.

With exactly two nonpure seams, the only dimension patterns are
(1,1) and (2,1), up to reversal. In the latter case dim F=3, so
there are three trace components. In every layer they occupy three
different labels; every component therefore consists of exactly one
trace, and the three traces are vertex-disjoint. Relabel along them,
using the selected matchings as the identities. The two matrices
P,Q have positive diagonals, with P_ii+Q_ii=1. Let Q have the
one-dimensional support face. Its endpoints are permutation
matrices, one of them the identity. If the other is a transposition
then a diagonal Q_ii is one, contrary to positive P_ii. Otherwise
the other permutation is a 3-cycle, so Q has constant diagonal
and P does too, say t in (0,1). Then (P-tI)/(1-t) is doubly
stochastic with zero diagonal, hence a mixture of the two 3-cycles.
If only one is used P has a dimension-one support face; if both
are used P has full support and dimension four. Neither is two.
Thus only (1,1) is possible. Its two binary parameters are determined
by two independent tight trace equations, each with signs +1 or
-1 on both parameters (a supported loss at only one seam cannot
be tight) and integer right side. The determinant is ±2, so the
parameters are both one-half. The two half seams are covered by
the exact residual certificate (verify_two_arbitrary_half.py).

With exactly three nonpure seams, all faces have dimension one.
As above the three trace components are single, mutually disjoint
traces. Let their matching choices be the baselines. A column of
the three tight equations is the incidence vector of labels moved
by the other permutation, using the nonbaseline probability as
variable. Each column is either all ones or has two ones. The
columns must be independent. With one all-ones column and two
different two-ones columns the determinant is ±1, and an integer
right side of three ones gives integral parameters, a contradiction.
Thus all three distinct two-ones columns occur; the three parameters
are one-half. The baseline labels run along the three tight traces,
so this is exactly the three distinct half-transpositions. Use the
existing three-state Eulerian law. Zero nonpure seams is a single
Hamilton cycle by feasibility (a pure permutation orbit disconnected
from the others would give a zero cut). Convexity completes the proof.

This is a rank reduction from arbitrary length; no enumeration over
rings of increasing size or assertion about the remaining general
TSP conjecture is part of the proof.

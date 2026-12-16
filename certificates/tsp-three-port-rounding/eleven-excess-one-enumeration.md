# Exact enumeration of eleven-slot unit-free extremes with twelve residual edges

A unit-free eleven-slot local support has minimum degree two. With
twelve edges its degree surplus above two sums to two. After suppressing
degree-two paths, its branching component has either a single vertex of
degree four, or two vertices of degree three. It is respectively a
bow-tie (two loops), a theta (three parallel paths), or a dumbbell
(a loop at each end and a joining path). Any other components are
ordinary cycles. On a degree-two path its positive residual weights
alternate t and 1-t. A loop of even length contributes exactly one
to the degree of its branching vertex, leaving no capacity for another
positive incident edge, so all loops are odd. On a theta, if J denotes
the even paths, the two degree equations imply sum_{j in J} t_j=|J|/2.
Strict positivity on all paths therefore permits at most one even path.
Simple support permits at most one length-one theta path.

Generate all such path lengths together with any disjoint cycle lengths
at least three, using exactly eleven vertices. This gives 29 support
presentations. For each support write the degree-one solutions as an
affine rational family by elimination (at most three independent
parameters). For any placement of ports and prescribed pairs, the
only nonautomatic inequalities are residual cuts of unions of at least
two prescribed pairs. The underlying vertex subsets have sizes
4, 6, or 8. Collect the affine equality rows for *all* such abstract
subsets before making a placement. Every candidate extreme positive
on this support is the intersection of a full-rank choice of these
rows, since positivity means no coordinate bound is active. Use exact
rational elimination and keep positive candidate vectors.

For each candidate, classify its abstract subsets of sizes 4, 6 and 8
as infeasible, feasible-slack, or tight. Place prescribed pairs
recursively (possibly leaving up to three unmatched port vertices),
disallowing support edges inside each prescribed pair. Whenever a pair
is added, test all new unions of that pair with already selected pairs
against the precomputed cut capacities. At four selected pairs, the
three unmatched slots are ports; require the tight cut rows to have
full rank in the degree-solution parameter space. Therefore the sweep
has no false positives and no omitted extreme on such a support.

It generates 8,020 distinct normalized-label presentations before
symmetry. Quotient by the 2,304 permutations of ports and flips and
permutations of pairs. A direct orbit sweep and a separate
color-refinement-accelerated canonicalization give the same counts.
The latter colors slots by port status, then iteratively refines
by the multiset of neighbor colors and residual weights, treating
prescribed matching links as a separate color. Every isomorphism
preserves these colors; exhausting all remaining permutations within
equal color groups gives a complete canonical key.

| Denominator | Orbits |
| --- | ---: |
| 4 | 2,312 |
| 6 | 463 |
| 8 | 28 |
| **Total** | **2,803** |

The total size of the expanded labeled orbits is 6,356,736.


## Robust laws and consequence

For each of the 2,803 orbits there is a stored integer law with
three equal-designation classes, including multiplicities where
necessary. The replay regenerates the complete polyhedral candidate
set in a temporary directory, canonicalizes it, and checks exact
set equality with the law data. It independently checks all
union-of-pairs cuts, parity, connectivity and coordinate caps.
The negative replay removes one certificate and must fail coverage.
Discovery used optimization software, but proof replay uses standard
Python only.

With the degree-two theorem and the unit-chain reduction, this
settles every real eleven-slot local point on a residual support of
at most twelve edges: fix the zero coordinates, use the vertices of
that face, and mix their certified laws. A vertex with a residual
unit edge is covered regardless of support size. The remaining
case consists of unit-free extrema on thirteen or fourteen edges,
apart from separately certified samples. The same strict-metric
exposure argument as in the eleven-slot progress note applies to
these orbits, because the full local rank was tested using only
slot degrees and tight union-of-pairs cuts.

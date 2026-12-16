# Eleven slots with thirteen positive residual edges

This is a separate finite slice of the four-pair, three-port class, not a
bound for the unrestricted subtour LP. At a unit-free extreme point the
positive residual degree is at least two at every slot. Thirteen positive
residual edges give total degree surplus four above two. Suppress maximal
degree-two paths; every remaining vertex has degree at least three, so the
kernel has at most four vertices. Keep pure cycle components separately.
The result can have loops and parallel edges, although the original support
is simple. A subdivided kernel loop must have odd length: an even loop would
supply residual degree one at its branch vertex and leave no positive weight
for the other incident edges. A loop uses at least two internal vertices,
and at most one thread of a parallel class may have length one. These
conditions and the slot budget are sufficient for the enumeration, not for
subtour feasibility.

The enumeration iterates sorted kernel degree sequences, all multigraph
incidences of these degrees, and sorted thread lengths within each parallel
class. Pure cycles are integer partitions into parts at least three. A
Birkhoff decomposition of the symmetric supported degree-one matrix shows
that positivity is equivalent to every arc of the bipartite double cover
belonging to a perfect matching; an arbitrary perfect matching and its
alternating reachability relation give an exact filter. Dimension over the
degree equations is at most three at an extreme point by the forest rank
bound. Color refinement followed by exhaustive within-cell permutations
merely removes isomorphic supports. The 1,699 thread presentations leave
1,171 distinct surviving labeled supports before quotienting, and 282
uncolored support types.

For each remaining support, rational row reduction parametrizes the degree
equations in two or three dimensions. The only remaining nontrivial local
cut constraints are unions of prescribed pairs. Therefore every strictly
positive extreme point can be recovered by intersecting an independent set
of the residual cut equalities of cardinality four, six or eight before
labeling the four pairs. The recursion then selects disjoint pairs that
are nonedges, verifies all required unions, and checks that their active
rows have full rank. Port labels and within-pair labels are normalized at
this step, then the weighted support is quotiented by relabeling preserving
the ports and the pair system.

The resulting 14,348 normalized presentations give 8,727 weighted orbits,
or 20,052,864 fixed-port/fixed-pair labeled points. The orbit counts by
denominator 4, 6, 8, 10, 12, 14 are 5,605, 2,568, 437, 108, 7, 2.
The law checker regenerates the candidate set, then verifies connectivity,
port parity, per-edge loads including unit-edge subdivision charges, and
one-to-one coverage by exact arithmetic. A missing orbit must be rejected.

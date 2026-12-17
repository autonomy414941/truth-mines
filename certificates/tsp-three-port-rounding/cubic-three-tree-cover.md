# A three-colour sufficient condition for a cubic 8/9 tour cover

Let G be a 3-edge-connected cubic graph with a proper three-edge
colouring. For each colour i let F_i be the complementary
2-factor and Q_i its contraction, ignoring loops. Suppose each Q_i
satisfies the partition condition
    |delta_Q(P)| >= 3(|P|-1)
for every partition P. Then the everywhere 8/9 vector on G
dominates a convex combination of tours. Indeed the condition
is exactly that the 1/3 vector on Q_i dominate a spanning tree
distribution (or use the three disjoint spanning trees criterion
for an integral graph). Choose i uniformly, use F_i once, and
double a sampled spanning tree on Q_i. This is a connected
spanning Eulerian tour. An edge of G appears in two F_i and
its contribution as a doubled tree edge is at most (1/3)*2/3.
This gives the 4/3 ratio against the uniform subtour point
x=(2/3) on the cubic graph.

In particular it suffices that the colouring have no monochromatic
four-edge cut. Each cut of a Q_i is a cut of G not crossed
by F_i, hence it is monochromatic in G. In a proper three-edge
colouring of a cubic graph, for each colour class the number of
crossed edges is congruent to the shore size modulo two (each
vertex of a shore is met once by that colour). Thus a monochromatic
cut is even. Excluding four and using 3-edge-connectivity leaves
minimum cut at least six. For any partition into t blocks,
summing the block cuts and dividing by two gives at least 3t
crossing edges. If the graph is cyclically 5-edge-connected, a
monochromatic four-cut is automatically excluded because each
shore is a union of cycles of F_i and contains a cycle.

A smaller extension allows four-cuts provided every partition
of each Q_i has at most three blocks with boundary four. The
other block cuts are even and at least six, so their total is
at least 6t-6. Conversely a particular colouring may fail the
condition even on easy TSP graphs: arrange m alternating
two-colour squares, joining consecutive squares by two edges of
the third colour that respect the bipartition. For that third
colour the quotient is a doubled m-cycle with 2m edges; the
singleton partition violates the criterion at m>=4. This is
only a limitation of the fixed-colouring scheme.

Haddadan--Newman--Ravi
[2019, Sections 2.2 and 3](https://arxiv.org/html/1707.05387v4)
already use a single cycle cover crossing all 3- and 4-cuts,
yielding a six-edge-connected contraction for bipartite cubic
graphs and a 12/13 uniform tour cover. Boyd--Iwata--Takazawa
give the underlying existence algorithm for one cut-covering
2-factor. The criterion here needs a uniform decomposition
into such good factors, supplied by the additional colouring
condition. Neither cited theorem implies that every cubic
bipartite graph admits this decomposition. No assertion of
publication novelty is made for this restricted corollary.

## Separation of the hypotheses by exact examples

The checker's sixteen-vertex example is simple, cubic,
bipartite and 3-edge-connected. Of its 41 perfect matchings,
19 avoid containing every edge of any four-cut. Assign marker
weight one to edges (0,1), (2,2), (3,3), (4,4), (5,5), with
left and right labels interpreted separately, and zero to
all others. Every one of those 19 perfect matchings uses at
least two marked edges, whereas uniform marginal 1/3
would have expected count 5/3. The stronger requirement of
retaining only four-cut-safe matchings therefore cannot work
in general. All 41 matchings of the same graph pass the
weaker three-tree partition condition, and the checker
also replays a ten-term rational uniform matching law.

A twelve-vertex example separates fractional decomposition
from three-colourability with the cut condition: there is no
proper three-colouring whose three colour classes all avoid
containing a four-cut, yet the displayed six good perfect
matchings with equal weights give exactly 1/3 on every edge.
The checks enumerate all perfect matchings and all cuts up
to complement; no numerical solver is needed.

The open condition suggested by these examples is whether
every 3-edge-connected cubic bipartite graph has a uniform
perfect matching decomposition into matchings whose
complementary contractions satisfy the three-tree partition
inequalities. This would give a coordinatewise 8/9 tour cover
on that class, but neither obstruction settles it.

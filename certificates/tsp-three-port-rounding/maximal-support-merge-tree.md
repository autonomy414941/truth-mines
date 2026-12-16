# A binary tight-union hierarchy at every maximal local support

Let a three-port block have m prescribed pairs and n=2m+3 slots.
Suppose an admissible extreme point has n+m-1 positive residual
edges, the general support upper bound. For m>=2, the projected
positive inter-pair weights z admit a binary merge tree on its
m pair labels. At each merge the total projected weight between
the two child clusters is exactly one; every cluster in the tree
is a tight pair union. In particular there is a tight union of
two whole prescribed pairs. The assertion is vacuous for m=1.

Indeed, the support-bound proof implies that the degree equations
have rank n and that the active normals of the forest constraints
on positive z-support have rank m-1. The exchange-component
argument there gives m-1 nondummy exchange components, each
with fixed positive integer mass. Forest rank is at most m-1,
so every mass is one and z(E)=m-1. In particular the positive
inter-pair support graph is connected. Take a linear weight
exposing the minimal face of z within its forest polytope
(e.g. the sum of its active forest-inequality normals restricted
to positive support). Its optimal forest bases are spanning
trees since every point in the face has total mass m-1.

Process the distinct edge weight levels in decreasing order,
as in Kruskal's algorithm. At a given level contract each
component connected by strictly higher levels. All optimal
trees give exactly these higher-level components, regardless
of which edges were chosen. No positive edge of the current
level becomes a loop: such an edge would lie in no optimal
tree, contrary to its positive coordinate in z.

If the simple graph obtained by identifying parallel
edges in the current level contains a cycle of length c>=3,
choose one actual edge for each of its links. The path obtained
by dropping one edge can be extended to a spanning forest of
the level graph, and Kruskal extends this to an optimal tree.
In that tree each of the c-1 chosen path edges can individually
be exchanged with the omitted edge. All c edges consequently
lie in one optimal-basis exchange component. That component
has mass one on every optimal tree, whereas the chosen tree
contains at least c-1 of its edges, a contradiction.

Thus the underlying simple graph of this level is a forest.
Within each parallel class of a link, exactly one edge is
chosen in every optimal tree. The z-mass of that link is
therefore one. Process these links in any order as binary merges.
There is no additional positive edge of lower weight between
the just-merged clusters: such an edge would become a loop
at its own level. And because the current underlying graph
is a forest there is no second current-level link between the
same two merged clusters. The full projected weight between
the children is therefore exactly one. Induction gives
z(E(S))=|S|-1 at every merged cluster S.
The first level was simple before any contraction, so any link
in that level already gives a pair of singleton clusters and
an inter-pair edge of mass one.

This strengthens the two-pair conclusion previously proved for
four pairs, and applies to the maximum seventeen-edge case at
thirteen slots. It does not assert that arbitrary weighted
merges satisfy the universal lift criterion: overlap with the
smallest-cluster bundle rules still has to be checked, or a
new boundary-law selection argument is needed.

## Bounded arity below maximum when the forest rank is full

More generally suppose the positive inter-pair projection has
total z-mass m-1, and the local residual support is deficient by
r=(n+m-1)-|support|. The active forest normal rank is at least
|support|-n, by the degree-rank and pullback bound, so there are
at least m-1-r exchange components on positive support. There
are no dummy components carrying positive mass, because all
optimal forests are spanning trees. If a component has rank k
on an optimal tree its mass is k, and the sum of k-1 over the
components is at most r.

To see the corresponding hierarchy, at each Kruskal layer
consider the graphic matroid of the multigraph after contracting
higher levels. Every spanning forest of that layer extends to
an optimal tree. Its matroid components are its cycle blocks
(with a parallel-edge block allowed) and its individual bridges.
A swap between optimal trees preserves weights, so it occurs
inside the same layer. Within the layer the possible swaps are
exactly the spans of swaps of its forest bases; consequently
the exchange components above are these layer blocks. A connected
block on k+1 current vertices has rank k. Different blocks meet
in at most one vertex and the block incidence graph is a forest,
so their contractions can be ordered without identifying two
vertices of a still uncontracted block. Contracting a block
merges k+1 current clusters, and the total crossing mass at this
merge is k: every optimum forest uses k of its edges, other
same-layer blocks cannot give extra edges between its vertices,
and lower-level edges between its vertices would later become
loops. Each merge preserves the tight-union equation. Thus
there are at most r nonbinary merges and no merge has arity
larger than r+2. In particular at deficit one, under the full
projection-mass hypothesis, there is at most one ternary merge.

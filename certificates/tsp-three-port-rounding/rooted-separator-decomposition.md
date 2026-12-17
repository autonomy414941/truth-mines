# Rooted cubic-bipartite decomposition and the exceptional four-cut shape

Write P(G,r) for a uniform 1/3 matching law with coupled spanning tree
of the complementary-factor quotient, tree marginals <=1/9, avoiding
all tree uses of edges incident to the specified original vertex r.
Given a nontrivial three-edge cut in a simple three-edge-connected
cubic bipartite graph, degree balance gives 3 times the imbalance of
the shore as the signed boundary size. Three boundary stubs therefore
have the same bipartite color on each side. They have distinct
endpoints: two at one vertex would allow deletion of just that vertex
from its nonsingleton shore to expose a cut of size at most two.
Contracting the opposite shore to a cap vertex gives a simple cubic
bipartite torso and preserves three-edge-connectivity, because cuts
of the contracted graph pull back to cuts in the original graph.
Both torsos are strictly smaller.

If both torsos have property P at every root, choose the side holding
r as parent, its P law at r, and the other as child with P at its
deleted cap. Couple by the uniform selected seam label. Gluing the
open factor paths identifies the ordinary quotient vertices
representing the two removed cap cycles. The fresh child tree does
not use its deleted selected cap edge. If the parent tree uses
its selected cap edge, delete it and reconnect the detached branch
through the new matching seam edge to the intact child tree.
Otherwise just unite the two old trees at their shared quotient
vertex. This preserves all surviving tree usage probabilities and
the seam tree usage equals that of the corresponding deleted parent
cap edge. In particular if r is adjacent to the parent cap, its old
incident port edge was avoided, so its replacement is also avoided.
No cap nonadjacency restriction is needed for this rooted property.
The resulting rooted graph thus has P at r. Induction reduces the
all-root P problem for all cubic bipartite 3-edge-connected graphs to
torsos without a nontrivial 3-cut. The argument does not transmit
specified four-cell profiles at endpoints that have changed. A
cyclically five-edge-connected simple bipartite torso has P at every
r by three-tree packing after one selected root edge is deleted, as
shown in the earlier attachment note.

For possible follow-up on 4-cuts, let G now have no nontrivial 3-cut.
Take a minimum-cardinality cyclic four-cut shore S. Both sides are
cyclic, and S is bipartition-balanced by the same signed degree
count: the signed boundary is an even multiple of three of absolute
value <=4, hence zero. Complete the shore by adding adjacent
cap vertices to its two ports of each color. The completed object
may in general have parallel cap edges if two same-color ports had
the same endpoint. In fact two stubs at one shore vertex would, by
removing that vertex, produce a proper 3-cut, since S is cyclic and
has order >=4. Thus ports on each side of the cap are distinct and
the completed graph B is simple.

A cyclic cut in B of size <=4 with both caps on one side would lift
from its cap-free, cyclic side to a strictly smaller cyclic four-cut
shore in G (smaller size cuts ruled out by original assumptions).
Therefore any such cut separates the two caps. Write X and Y for
the parts of S after removing the caps from the two sides. Each has
at least three vertices because each corresponding side in B
contains a cycle and graph is simple bipartite. Let k be the
number of crossing edges in S. Let t and u be the counts in X
of the two ports attached to its own cap and the two attached to
the opposing cap. Their original boundary sizes are k+t+u and
k+4-t-u. Neither can be <=3 because both are nontrivial cuts in G.
Neither can equal four: a forest of at least three vertices in a cubic
graph has at least five boundary edges, so that would give a smaller
cyclic shore. Thus both sizes >=5, giving k>=3. The cut in B itself
has size k+3-t+u and therefore can be <=4 only if k=3, t=2, u=0.
Both original boundary sizes then equal five. This is a necessary
shape for the remaining cyclic four-cuts, not an existence claim.
Any hypothetical nontrivial cut of B of size <=3 is also cyclic:
with both sides of size >=2 the cubic degree count forces a cycle
on both sides. Singleton cuts have size three. The counted cut
cases therefore also prove that B has no nontrivial three-cut and
is three-edge-connected. At the minimum shore size four the completed
torso is K3,3, as the shore is a 4-cycle with one exterior stub at
each vertex.

## Realizing the exceptional minimal-shore case

**Underlying-graph cut lemma.** Four-sum a simple cyclically
4-edge-connected cubic bipartite A with a simple cyclically 5-edge-
connected cubic bipartite H of girth at least six. Each fragment
split has at least two internal crossings: cap restoration gives
k+h>=3 and k+4-h>=3, and if k=1 then h=2 and both restored
three-cuts would have to isolate singletons. Distinct ports exclude
a cap-free singleton containing two port ends, while the side with
restored caps has size at least three. If both fragments split in
a cut of size <=4, there are exactly two internal crossings on
each side and no crossing seam edge, so the port count h is identical
on both shores. If h=1 or 3, cap restoration on the one-port side
gives a three-cut isolating a singleton in each torso. The resulting
side has exactly two vertices and is not cyclic. The remaining
h=2 would, in H, give a cap-free four-cut side of exactly two
adjacent vertices: order >=3 would force a cycle by degree
counting, and the cap-restored opposite side has a cycle by the
same argument. But no two distinct ports in H can be adjacent:
same-color pairs are excluded by bipartiteness and an opposite-color
port adjacency closes a 4-cycle with the cap edge. Therefore no
cyclic cut of size <=4 splits both fragments. If only one fragment
splits, its cut lifts to that old torso by placing both caps on the
side of the wholly contained other fragment. A cyclic cut of size
<=4 lifts to a cyclic cut there: its cap-free side already has a
cycle, and its restored side has >=3 vertices and thus has a cycle
by cubic degree counting. Cuts smaller than three cannot occur by
the same split trichotomy. If neither fragment splits, the seam
itself is a cyclic 4-cut. In particular, the only other cyclic
4-cuts are lifted parent cuts that do not separate the parent
deleted caps. This is only a graph-structure statement.

Take two Heawood graphs and four-sum them along edges with any
compatible wiring to make B of order 24. By the cut lemma its only
cyclic 4-cut is the seam. Choose any seam edge as the next cap
edge e; its endpoints are separated by that unique cyclic 4-cut.
For the fresh H use the 26-vertex simple bipartite circulant
L_i--R_(i+d), d=0,1,3 modulo 13. Its Hamilton cycle alternates
d=1 and d=0 edges. All cuts of size <=4 must cross this fixed cycle
at exactly two or four edges, which uniquely specifies a shore up
to complement. The exact cycle-boundary enumeration checks all
15,275 such boundaries: all cuts have size >=3; if both sides have
at least three vertices they have cut size >=5. Thus H is cyclically
5-edge-connected, with girth >=6. The same Heawood property follows
from its earlier cut replay. Four-sum B with H along e on the B
side and any cap edge of H. The resulting G on 46 vertices has
a unique cyclic 4-cut by the lemma: the previous cut of B cannot
lift with both e endpoints co-located. Its strictly smaller shore
is B minus the e endpoints (22 versus 24 vertices). Re-capping
that minimum shore recovers B, whose cyclic 4-cut does indeed
separate the two restored cap endpoints, in the exceptional shape
from the preceding structural reduction.

This obstruction is to greedy decomposition that assumes every
minimum cyclic 4-shore becomes cyclic5 upon capping. The 46-vertex
graph itself is covered by the established fresh high-girth
attachment theorem; there is no ordinary-cover counterexample.

## Both capped shores can be old cyclic4 cores, yet transfer can work

Let B be the equal-label four-sum of two copies of the Heawood graph
at the cap L_0 R_0 (oppositely orient the two bipartitions). As above,
its unique cyclic 4-cut is its original seam, its order is 24, and it
is girth >=6 (otherwise a square and its complement would give a
different cyclic 4-cut). Choose an edge e in this seam. Four-sum two
such copies of B at e. The result on 44 vertices again has only its
new seam as cyclic 4-cut. Indeed the proof of the underlying cut
lemma requires that a cap-free size-4 cut with two ports cannot occur
in either side. In B its cap-restored counterpart would be a cyclic
4-cut keeping both caps on the same side, impossible for the unique
old seam. A cap-free side of order two is also impossible by girth,
and a port count of one or three in both split fragments would still
yield a noncyclic two-vertex side. Thus the new graph has a unique
cyclic 4-cut; both its capped shores have order24 and are not cyclic5.
This example can be checked directly against all 136,697 two- and
four-edge boundaries of an explicit Hamilton cycle in the joined
graph.

Nevertheless B with cap e can be a fresh transfer torso into any old
averaged 8/9 law. The quotient-splitting proof for the fresh high-
girth theorem uses cyclic5 only for two assertions: ordinary fresh
factor quotients in the chosen law are Q6, and no cyclic four-cut of
the torso keeps both cap vertices on one side in the restored cut.
The latter is already true here; girth>=6 and three-edge-connectivity
give the rest of that split proof verbatim. The cap table can be
matched using two proper colorings of B that realize opposite types
at e and for which each complementary factor quotient is Q6 or
trivial. The finite replay gives exactly these colorings, inherited
from matched exterior colors on the two Heawood parent torsos. Their
quotients have either one vertex or two with at least eight edges
between them. Either extreme uses uniform color sampling, and mixing
realizes arbitrary incoming bias. Both of the graph's exposed cyclic4
torsos are therefore valid fresh attachments at their designated caps.
It is not a metric-gap obstruction.

## Unbounded universal fresh cyclic4 torsos with a designated latest seam

Start with a Heawood graph and attach another Heawood along any edge.
Thereafter attach a fresh Heawood at any chosen edge of the newest
seam. At each step the most recent seam is the only cyclic 4-cut, by
the cut lemma: the previous sole cut separates the cap chosen for
removal and cannot lift with its caps together. The resulting graph of
order 14+10k after k>=1 attachments has girth >=6 because a square
would give a different cyclic 4-cut (the two shores of the newest seam
each have more than four vertices). As before it has no nontrivial
3-cut.

The following exact small fact makes the construction inductive:
among the 48 labeled proper three-edge-colorings of the Heawood
graph, at its distinguished cap the 12 possible assignments of
colors to the four ports each occur in four colorings. For each of
the four ports and each fixed assignment, the other two colors
at that port's surviving vertex occur in either order. This was
verified by enumerating proper colorings directly; the marker cap
is general by edge transitivity. Thus given any prior valid proper
coloring, a fresh Heawood can match all four prescribed old port
colors while independently choosing either type at any one specified
new seam edge (we do not claim independent control of multiple new
seam edges). Gluing retains a proper coloring. Start with a proper
Heawood coloring; every complementary factor quotient is trivial.
At each stage all factors of the glued coloring have Q6 or trivial
contraction by the statewise fresh high-girth cut lemma, since both
old and fresh factors have that property and agree in the seam masks.
This proves by induction that the assembled torso has two proper
colorings with opposite types at its designated most recent seam
edge, and all their factor quotients are Q6 or trivial.

The designated cap separates the sole cyclic four-cut. Therefore this
fresh torso meets the two generalized hypotheses described for B:
ordinary factor Q6 for both extreme laws, and no cyclic four-cut with
the cap endpoints co-located. Uniformly sample a color in an
appropriately biased mixture of the two colorings to match any old
cap table, then apply the split-quotient lift. The result extends any
old averaged 8/9 law. Sizes are 24,34,44,... . This is an unbounded
family of positively transferable cyclic4 torsos, not a claim about
all roots in these torsos or all cyclic4 graphs.

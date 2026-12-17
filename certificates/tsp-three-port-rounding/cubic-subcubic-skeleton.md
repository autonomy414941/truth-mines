# Cubic three-sums over an arbitrary simple subcubic skeleton

Take simple bipartite cubic pieces that are 3-edge-connected and
cyclically 5-edge-connected. Their assembly graph is any simple
connected graph of maximum degree three. In each piece the
distinct three-sum cap vertices are at pairwise distance at
least three. Sew the caps across assembly edges preserving
the bipartition. Suppose the pieces possess proper three-edge
colourings agreeing at all seam ports. Then the assembled
graph has an everywhere 8/9 tour cover.

Fix a colour and consider a union of final complementary
2-factor cycles, defining a cut in its contracted quotient.
On a seam the two factor edges are either selected both,
selected neither, or selected exactly one (mixed). In each
piece the number of selected factor seam incidences is even
by the degree-two identity, so the mixed seams form a
vertex-disjoint collection of cycles in the subcubic
assembly graph. All mixed vertices have exactly two mixed
incident seams.

Restore the cap vertices on the original pieces. On a
nonmixed seam put each cap in the common shore of its two
factor stubs. For a mixed cap put the cap vertex in the
same shore as its colour-matching neighbour, so its old
matching cap edge has no crossing; exactly one old factor
edge at that cap crosses. The distance condition ensures
that all neighbours of different caps are distinct surviving
vertices. In a piece incident with two mixed seams there
are therefore at least two surviving vertices in each
shore. An original cut of size three would isolate a
singleton: its shores are connected by 3-edge connectivity,
and a tree shore of size three has one vertex, whereas two
cyclic shores violate cyclic 5-edge connectivity. Thus
every mixed piece contributes an original restored cut
size at least four, of which two edges are factor edges.
A partial nonmixed piece has a restored union of original
factor cycles, and its cut is at least six: these matching
cuts are even by bipartiteness and cannot be cyclic
four-cuts.

Write p_m and p_o for the numbers of mixed and partial
nonmixed pieces. In comparing the sum of restored matching
cuts with the true cut, a mixed seam has no old matching
edge crossings to subtract. A pure seam can lose two
only when both its pieces are partial: its restored cap
labels agree on both sides, and both old neighbour labels
must be opposite. Even in the general case the loss is
at most two. Each mixed piece has room for only one pure
seam, and the partial nonmixed pieces have at most three.
Thus the true cut is at least p_m+3p_o. If all pieces were
unmixed and entirely in one or the other shore, equal seam
labels and connectedness would make the cut trivial.

A sole nonmixed partial piece, or two or more nonmixed
partial pieces with no mixed edges, gives at least six.
If there are mixed seams and at least one partial nonmixed
piece the lower bound is at least six. The only cases
not yet giving six are p_o=0 and a mixed cycle of length
three or four. A triangle has no available pure internal
diagonal, so the sum of its mixed-piece contributions
gives six directly. In a four-cycle there is also no
loss beyond two unless both diagonals are present. If both
are present the entire connected assembly graph is K4.
Therefore except in K4 all nontrivial quotient cuts are
at least six.

For K4, the quotient still has minimum cut at least four.
In any partition, a block with boundary four must have a
mixed four-cycle and consume one selected factor wire on
each of its four mixed seams. The six seams have just
twelve factor wires total; disjoint blocks consume disjoint
wires. Therefore at most three blocks have boundary four.
The quotient is Eulerian (every contracted complementary
cycle had even size), so the other nontrivial block sizes
are at least six. The total crossing count is at least
3(t-1) for a partition into t blocks. All the quotients
thus pack three spanning trees by Nash–Williams–Tutte.
Three colours times three doubled trees give nine tours,
and edge-use sum at most eight implies the claimed cover
as well as 3-edge connectivity of the support.

Global colour agreement is the only additional assumption
not automatic from the cubic bipartite pieces: a tree would
allow colour alignment from a parent seam, but cycles can
impose several simultaneous port correspondences.
An exact checker covers K4 and Petersen assembly skeletons
with Moebius–Kantor pieces (52 and 130 vertices), rebuilding
all nine Eulerian tours in either case.

For an arbitrary nonnegative metric on the vertices, this
coordinatewise cover gives the (4/3) bound against the
uniform feasible (x_e=2/3) point of the assembled support:
take a cheapest cover member and shortcut it. The advance
over the piece-tree argument is to preserve the cover even
when factor cycles reroute around cyclic interfaces; it does
not handle general nonuniform Held--Karp points. The
[graphic TSP bound in the APPROX 2014 paper](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.284)
bounds total length in unweighted cubic bipartite graphs,
not the coordinatewise expectation established here for
the stated assembly class. See also
[Haddadan, Newman, and Ravi](https://arxiv.org/abs/1707.05387v4)
for the broader cubic uniform-cover problem.

# Cubic three-tree covers under tree gluing

There are two closure results for the everywhere 8/9 tour cover.
First, take a tree of cubic three-sums of 3-edge-colourable
cyclically 5-edge-connected cubic pieces. Distinct cap vertices
may be adjacent and their count per piece is unrestricted.
Second, take a tree of bipartition-respecting adjacent-cap
four-sums of simple bipartite cubic 3-edge-connected, cyclically
5-edge-connected pieces. Different cap pairs in one piece must
be disjoint with no edge joining them, but may share exterior
neighbours. There is no restriction on repetition of cap colours
or the number of joins. Each theorem concerns the actual
weighted-coordinate tour cover on its support and hence the
2/3 subtour vector, not all cubic or metric instances.

The tree-packing method is the standard Nash–Williams–Tutte
partition criterion. The family and its relation to earlier
uniform covers are described in [Cubic tree covers](cubic-three-tree-cover.md).
The new content is the rooted one-sided tree exchange and the
balanced-shore argument for simultaneous repeated central colours.
The [older three-sum lemma](eligible-square-assembly.md) imposes
a stronger cap-avoidance hypothesis and also retains eligible
profile cells, which are not claimed here. The [older
single-four-sum theorem](bipartite-four-cut.md) gives a finer
cut-safe law for an isolated join; the new proof does not claim
to preserve that stronger condition under repeated sums.

## Cubic three-sums: preliminary three-cap bound

Take properly three-edge-colourable cyclically 5-edge-connected
cubic pieces. Join them in a tree by cubic three-sums, namely
delete one cap vertex on either side and join their three neighbour
ports by edges. Suppose each piece has at most three cap vertices,
all distinct, and that the gluing preserves the ordinary cubic
three-sum hypotheses (no self join). The resulting graph has an
8/9 coordinatewise uniform tour cover.

Permute the colour names of the pieces from the root out so that
every seam joins ports of the same colour. For each colour i,
the complement is a 2-factor. In a piece, any cut not crossed
by its complement is monochromatic, and any monochromatic cut
is even: the count of each colour on a cut is congruent to the
shore cardinality. Such a nontrivial cut is a union of whole
complement cycles on both shores, so cyclic edge-connectivity
at least five makes its size at least six. Its complement
contraction Q_i is therefore either a single vertex or
6-edge-connected.

Delete from each Q_i all edges that arise from colour-i edges
incident with cap vertices. There are at most three such edges;
loops and duplicate occurrences are harmless. For any partition
into t>=2 blocks the old crossing count is at least 3t by
summing cut bounds. Deletion leaves at least 3(t-1), so
Nash–Williams–Tutte gives three edge-disjoint spanning trees
in the remaining quotient, also allowing three empty trees
for a singleton quotient.

At a three-sum the two complement edges entering a cap are
spliced to their two counterparts, joining the two affected
complement cycles into one. Successive splices along the
piece tree only merge cycles and never split one. The
corresponding quotient operation is exactly a vertex
identification between the two previously disjoint sides,
together with replacements of the cap colour-i edges, none
of which is needed by the chosen trees. For each of the three
tree indices, take the union of the trees on the pieces.
Induction along the gluing tree shows that each union is a
tree after those vertex identifications; the three unions
are edge-disjoint. For each of the three colours take its
complement and double one of these three quotient trees:
the resulting nine connected Eulerian spanning multigraphs
have each edge in at most eight copies in total.

Ordinary cubic three-sums preserve 3-edge-connectivity.
If a cut splits both residual sides, assign the deleted cap
to the majority side of its three local ports; the original
cut bounds imply at least two internal crossing edges per
side. If only one residual side is split, place its cap on
the side of the other entire piece and use the original
3-cut bound. If neither is split, a nontrivial cut has all
three seam edges. Consequently 2/3 is an actual subtour point
on the resulting support, and 8/9 is four-thirds of its
coordinates. This is not a claim for general cubic metrics;
higher cap multiplicities can exhaust the partition slack.

An exact test instance is the star of four generalized Petersen
G(8,3) pieces (Möbius–Kantor graphs), with three caps on the
centre. The cyclic cut condition at most four was checked on
the 16-vertex pieces; the assembled 58-vertex graph has nine
verified Eulerian tours with maximal sum multiplicity eight.

## Removing the bound on the number of cap vertices

In fact each nonroot piece need avoid only the colour edge of its
parent cap. A single deletion from a 6-edge-connected contracted
quotient still leaves three edge-disjoint spanning trees by the
same partition bound. Root the piece tree and perform the joins
bottom-up. For each colour and each tree index, the child's tree
avoids its cap edge. If the parent's tree does not contain its own
cap edge either, simply join the trees at the identified complement
cycle. Otherwise replace the parent's used cap edge by the new
seam edge of that colour. Deletion of the parent's cap edge separates
a parent branch from the identified quotient vertex; the new seam
joins that branch to the child's tree, which is connected to the
identified vertex. Thus the result is again a tree. No two of the
three trees can use the new seam edge, because at most one parent
tree used the cap edge it replaces.

An unprocessed cap edge touching the next parent is still unused
if it was prescribed forbidden: if adjacent cap joins replace it
as a physical edge, its replacement is unused by the same rule.
The induction therefore applies to adjacent distinct caps as well.
There is no degree bound on the rooted tree of pieces. In a test
of a four-leaf Möbius–Kantor star (72 vertices), the algorithm
makes two selected-edge replacements and all nine final tours
are spanning, Eulerian, and have maximum exact usage sum eight.

## Adjacent-cap four-sum: preliminary quotient lemmas

Let both pieces be simple, bipartite, cubic, cyclically
5-edge-connected and 3-edge-connected. Remove an adjacent cap pair
from each, then join the four exterior stubs across the pieces,
two each in opposite bipartition parts, to retain a bipartite cubic
graph. Suppose at least one piece has girth at least six. Then the
result has an everywhere 8/9 tour cover.

Any compatible boundary colouring can be arranged. At each cap
edge, its two endpoint pairs of remaining colours are the same
two colours. For either desired pattern, prescribe a pair of
outside edges that should share one colour. They extend to a
perfect matching: if deleting their two left and two right
endpoints creates a Hall deficit, its neighbour set had one
extra vertex before deletion and included both removed right
vertices. The corresponding original 3-cut contains the cap
edge and both prescribed edges, sharing an endpoint. Moving
that endpoint makes a 2-cut, a contradiction. Extend the
matching to a proper colouring by alternation on its even
complement cycles. Choosing the appropriate pattern on the
other piece and renaming colours makes all four seams preserve
colours. Denote the common cap edge colour by e.

In either piece the contraction of a colour complement is either
a singleton or six-edge-connected: every quotient cut is cyclic
and monochromatic, and every monochromatic cut is even. For a
colour other than e the two caps are adjacent in its complement
through the e edge. Their deletion removes a single consecutive
segment of a complement cycle; sewing merges one cycle from
each side. On the child side delete the two matching-colour edges
incident on its caps. The quotient still packs three trees because
6-edge connectivity gives partition slack three. On the parent
side use any three edge-disjoint quotient trees. If a tree used
either old parent cap edge, replace it by the new matching-colour
seam at that port; if it used both, both were incident to the root
of the same parent tree and detach distinct branches. The connected
child tree reconnects each detached branch, while tree indices
using no replacements join directly at the merged root. Edges
remain disjoint across the three trees.

For the colour e, no new seam edge has that colour. If both sides'
caps lie on distinct complement cycles, the seam identifies roots
in pairs, and removes the one old e edge between the roots on
each side. Cuts separating the two roots therefore have size at
least (6-1)+(6-1), and all nontrivial cuts not separating them
have size at least six. If exactly one side's caps lie on the same
complement cycle, all the affected roots merge. The resulting
colour quotient is a vertex sum of original quotients with any
extra roots contracted, again at least six-edge-connected when
nontrivial.

If both sides' caps are on the same complement cycle, deleting
the caps leaves two paths on each side between the cap locations.
Each path connects stubs of the same seam colour: stubs at
opposite cap locations lie in opposite bipartition classes, so
the alternating path has odd length and its end edge colours agree.
Consequently the sewn graph has two new complement roots.
View its quotient as a sum of two split quotients with their
roots identified in pairs. In a single split quotient any
root-preserving cut is inherited from the old quotient. For a
root-separating cut of matching size t, restore both caps to one
side in the original piece. Exactly two complement edges are
thereby cut, so its size is t+2. The cap side contains a cycle
using the cap edge and one residual path. If t<3 then the opposite
shore is acyclic by cyclic 5-edge connectivity. A nonempty forest
of size s in a cubic graph has boundary at least s+2, hence t>=s.
The residual path has at least two vertices, and at least four
if this piece has girth at least six (the path plus the cap
vertices forms an original cycle). Thus the split-root cut is
at least two on either side and at least three on the girth-six
side. The shore consists of one even-order path and entire even
cycles, so t is even, improving the latter lower bound to four.
The sewn quotient has root-separating cuts of size at least
two plus four. Its other nontrivial cuts are inherited from at
least one old quotient and have size at least six. It therefore
packs three spanning trees.

Finally, the sewn graph is 3-edge-connected. With both residual
sides partially cut, each contributes at least two internal
edges. Indeed if an internal cut had at most one edge, the
two original cuts obtained by putting both cap vertices on
either side would have capacities whose sum is at most six,
so both are exactly three and exactly two boundary stubs are
on each side. The corresponding shore on some side is a singleton
(otherwise, a 3-cut with both shores containing cycles would
violate cyclic edge connectivity). A single vertex cannot be
adjacent to both of the adjacent bipartite caps, a contradiction.
With one side partial, putting the cap pair on the other piece's
side reproduces the relevant original cut; with no partial side
the cut has the four seam edges. Thus 2/3 is subtour feasible, and
the three colour complements, each followed by doubling one of
its three quotient trees, give the claimed nine tours.

A restricted extension permits a tree of such sums under an
already compatible colouring if the central cap-edge colours
are distinct within each piece. For any fixed colour its central
seams form a matching of the piece tree. Process them first,
obtaining six-edge-connected quotients on the contracted piece
tree. Every subsequent seam identifies one root and has two
child cap matching edges that may be forbidden using the
partition slack. Bottom-up tree replacement as above then
applies, also using one-edge replacement at an ordinary three-sum.
Repeated central colours at a piece are not covered by this
argument.

## No girth qualification for a single four-sum

For the single join above, no girth assumption on either piece
is required. In the e-colour case with two split roots, the
sewn quotient has cut size at least four, and any cut of size
four separates those roots. Within a partition at most two
blocks can separate the roots (each contains one of the two).
Every other block has cut size at least six. The partition
crossing count is therefore at least 3t-2, enough for three
trees. All other colour arguments are unchanged. For the
stated multi-seam extension keep the earlier girth assumption
on each paired central seam: the one unit of guaranteed
partition slack without it is not enough for the subsequent
two-edge cap deletion.

## Arbitrarily many repetitions of the same central colour with
## pairwise nonadjacent cap pairs

Consider a tree of four-sums on the indicated bipartite cubic pieces.
A compatible colouring always exists: root the piece tree and align
each child colouring to its one parent seam by the cap partner lemma.
Children then adapt to the determined colours of the other caps. In any piece cap pairs
are vertex-disjoint and no edge joins two different cap pairs.
External neighbours may be shared. Fix a matching colour e and
first glue just the seams whose removed cap edge has colour e.
The other caps are retained in this first step.

The resulting quotient for the complement of e is 6-edge-connected
if it is not a singleton, with one exception: an isolated joining
of two K3,3 pieces, for which the single-seam three-tree lemma
suffices. To see this, consider a nontrivial cut of the quotient,
i.e. a union of resulting complement cycles. The number of selected
edges across any central seam is even, because each resulting
cycle crosses that seam evenly (it separates a piece subtree).
Thus it is zero, two, or four. The two-edge case occurs in two
forms: both selected edges meet the same removed cap on one side
(the same then holds on the other), or each cap meets one selected
edge on both sides.

Restore cap vertices separately in each original piece. For zero
or four, restore both outside or inside, respectively, with no
extra crossing. For two on the same cap, restore that cap inside
and the other outside, adding only the central colour-e matching
edge to the cut. For the split case, place both cap vertices
together on either side, freely; this adds exactly two complement
edges to the cut, with no matching cap edge. Every restored shore
is bipartition-balanced. In the residual degree-two factor paths,
twice the left-right vertex imbalance is the left-right imbalance
of selected external factor stubs. In a same-cap two-edge state
the single cap addition balances the two stubs; zero, four and
split states are already balanced or add a balanced pair.
Consequently every partial piece has an even restored cut of
size at least four.

Let p count pieces with residual vertices on both sides. Then
p>=1: otherwise an edge of the connected piece tree between
entirely opposite shores would have all four factor edges crossing
the selected union of factor cycles. Each two-edge seam joins
two partial pieces, and these seams form a forest. The sum of
restored cut sizes minus the true cut size is at most four per
such seam and hence at most 4(p-1). This already gives four.

If any split seam meets a piece with at least six residual vertices,
both residual shores in that piece have at least two distinct
vertices (the stubs of a single cap pair meet distinct vertices).
Put the split cap pair on the small shore if necessary, so both
restored shores have at least four vertices. A cut of size four
with two such shores would be cyclic: a 3-edge-connected cubic
graph has connected shores at cut size four, and a tree shore
of boundary four has only two vertices. Thus that piece actually
contributes at least six, and the true cut is at least six.
If there are no split seams, at most two is lost per two-edge
seam, so for p>=2 the bound is also at least six. For p=1 in that
case, each restored complement edge stays on its own side; the
restored cut is an ordinary local quotient cut and is at least six.

A piece with just four residual vertices has two of each
bipartition class. If it has d>=2 central cap pairs, each cap
vertex must attach to both residual vertices of the opposite
class, since there are no edges between cap pairs. Thus d<=3.
The shore consisting of residual left vertices and all right caps
has cyclic graphs on both sides (each contains K(2,d)) and cut
size d+(6-2d)=6-d<=4, contradiction. The only four-residual
exception is a single cap on K3,3, a leaf among central pieces.
Two such leaves form a standalone paired component. Their
quotient has the partition slack one from the single-join lemma.

After these central joins, contract the corresponding edges of
the piece tree. All other joins for colour e have two complement
seams and a single root identification, because their central
edge belongs to the e complement. For each nonroot paired
piece forbid one of its two parent-cap matching edges in its
three-tree packing (one unit of partition slack suffices).
The other edge can occur in only one child tree. Permute the
child's three tree indices so that this usage coincides with a
parent tree using neither of its two cap matching edges, which
is possible because they occupy at most two indices. Then
each join has cap-edge usage only on one side per tree index;
replace each used cap edge by its actual seam edge into the
connected other-side tree. Induction preserves all three trees.
Apply this argument separately for each colour. The nine
final tours yield the coordinatewise 8/9 bound (which itself
ensures support 3-edge connectivity by the minimum even number
of crossings of every nontrivial cut).

This extends the single-four-sum result in the existing
bipartite-four-cut manuscript, but does not iterate its stronger
all-four-cuts avoidance conclusion. The assumption on cap
separation and the existence of compatible colourings are
retained. Unrestricted successive square expansions are not
covered, since later cap pairs can overlap earlier replacements.

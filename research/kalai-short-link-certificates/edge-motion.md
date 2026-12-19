# Motion of a shared-edge label

Research note, not independently reviewed. Let K and K' be combinatorial
3-spheres with an identified facet-ridge graph. Compare their transports
as in partner-cycles.md. Write H, H' for the old and reverse partner
graphs. The support D consists of shared triangles where the transports
differ. Here each triangle of either complex indexes one dual edge.

## Motion cycle

An old edge e is tainted if at some shared triangle containing it the
comparison does not preserve its two-element set of old corners.
Visit the tetrahedra in the true link cycle of e. Their matched
tetrahedra in K' each have a two-element subset P representing e.
At a taint event P changes to Q. The triangle at the crossed dual edge
in K' consists of P union Q. Its third edge is s = P symmetric
difference Q, and belongs to H': a transposition gives the pair swapped
in the reverse comparison; a nonidentity even permutation gives all
three pairs in the reverse partner graph.

Let S_e be the set of taint-event dual edges. Viewed as triangles in K',
its mod-two boundary is M(e) = sum of the motion edges s, since the
intermediate pairs P telescope. This is an even graph in H'. It is
nonzero: if it were zero, H_2(K'; F_2)=0 would make S_e the boundary
of a tetrahedron chain, i.e. a dual cut. The same dual cut in K would
have closed triangle support. Its actual support consists only of
triangles containing e, and any one selected triangle has a side edge
not in any other selected triangle. This is a contradiction.

In particular a tainted partner edge e=uv generates a nonzero cycle
of length at most its number of events. If H has maximum degree d,
that number is at most 2d-2. The third vertex at an event has to be
a partner of u or v other than each other; there is only one triangle
on each proposed triple. Thus if the girth of H' exceeds 2d-2 no
partner edge is tainted.

For an untainted partner edge, its two-element image in K' is constant
over its entire true link cycle. This image is itself a partner edge
in the reverse direction and its entire link is the same graph cycle.
Distinct untainted partner edges have distinct images since a true
edge-link cycle, with its turns, determines the old edge. When there
are no tainted partner edges every changed triangle is a transposition
tagged by its only partner edge. At an active old vertex v, the changed
link graph D_v is nonempty and bridgeless, and each edge touches a
partner. Consequently there is a nonpartner point of degree at least
two in D_v (there are no edges in D_v joining two partners under the
unique-tag assumption). The cyclic walk around this point gives a
closed trail of distinct image partner edges in H': on each side of a
link edge the v-corner image is one endpoint of the image of its tag.
The trail length is at most the number of partners of v. This is
impossible when girth(H') > d. Combining the two arguments shows that
girth(H') > 2d-2 rules out disagreement (the case d at most one also
follows from the bridge argument in partner-cycles.md).

## Independent motion cycles and seams for d=3

Let N(e) be the old mod-two boundary of S_e. The cut argument applies
to any symmetric difference over the tainted edges, in both directions
since both complexes have vanishing second homology. Thus M and N
have the same kernel. The support of N(e) distinguishes e: it is
the complete bipartite graph on the endpoints of e and the distinct
third vertices of its event triangles, with e itself adjoined if their
number is odd. There are at least three event triangles. The two
endpoints of e are precisely the two vertices of degree at least four.
Consequently all the nonzero M(e) for distinct e are distinct.

If H has no 4-cycle, an old partner edge is in at most one partner
triangle. Every tainted partner edge has at least three event
triangles, so at least one of its events is a face with a tag,
a different tainted partner edge, and a nonpartner edge g. The
endpoints of g have at most one common partner (otherwise a
4-cycle). This makes g a private nonzero coordinate of N(e) among
the columns for tainted partner edges. Thus those N(e), and their
images M(e), are linearly independent. Under d=3 these images are
independent cycles of length three or four in H'.

Here are further necessary conditions for d=3. Let B be the endpoints
of the tainted partner edges. At an active vertex outside B, every
partner edge has a constant image along its true link. A nonpartner
point of degree two in D_v would force two such different tag edges
to have the same constant image (the two sides of these two link
edges are in the same two regions). Thus D_v has exactly three
partner points and two nonpartner points, forming K_{2,3}: the
nonpartner points must have degree three, planarity forbids a third,
and bridgelessness needs at least two. Call the two nonpartner
points the apexes. If two vertices outside B are partners, their
apex sets coincide.

At any primal nonpartner edge vx, all changed faces swap exactly
one endpoint. Those faces form part of the odd permutation support,
which is a dual cut since both 3-spheres are orientable (compare
coherent tetrahedron orientations). If x is an apex of v outside B,
there are three such faces moving v. The other faces moving x
have number zero, two, or three, by the bridge condition and d=3.
The sum is even, so exactly three move x. Thus v is a degree-three
nonpartner point in D_x, and there are at most two such points by
planarity. Every connected component of H minus B consequently has
at most two vertices: it has a shared apex set, and either apex
would otherwise have more than two degree-three nonpartner points.
Every active vertex outside B has three partners, at least two
in B; each vertex in B has at most two neighbors outside B. Thus
at least half of the active vertices lie in B and at least one
quarter as many partner edges are tainted.

If H is triangle-free the tainted edges form a pseudoforest with
components only paths, simple cycles, or trees with one trivalent
vertex. Each taint event is a directed wedge at its center: one
of two incident partner edges is tagged, the other tainted. For
a tainted edge, at both endpoints the event count is one or two,
and at least one endpoint has count two (there are at least
three events, since M(e) is a nonzero even graph). A vertex can
have count two for at most one of its three possible incident
edges, because the wedge between any pair is unique. Charge every
tainted edge to one such strong endpoint. This gives at most as
many tainted edges as endpoints in every component. A vertex of
degree three in the tainted subgraph has count one on each edge
and cannot receive a charge. A tree component can therefore
have at most one trivalent vertex, and a unicyclic component
cannot have any.

These are conditional constraints on different reconstructions,
not an argument that all triangulated 3-spheres are reconstructible.


For completeness, in the all-transposition case form W whose vertices
are all old tainted edges, not only partner edges. A changed triangle
tagged uv with third vertex w gives an edge of W between uw and vw.
Then the span of the sets S_e is the cut space of W. Its intersection
with the dual cut space is contained in the subspace of dual cuts
supported in D, of dimension beta_2(D) over F_2 by the old sphere's
vanishing second homology. Therefore
  |V(W)| - components(W) - beta_2(D) <= rank M <= beta_1(H').
This is a necessary condition, without a general upper bound on the
middle intersection or on the dimensions needed to prove uniqueness.

## No subcubic motion in both directions

**Hand proof, independent review pending.** Suppose both H and H' have
maximum degree at most three. Then the transports agree everywhere.

First suppose only H is subcubic. A tainted partner edge has either
three or four events. Label its successive distinct-at-each-event
image pairs cyclically P_i. No pair can repeat: for four or fewer
events a nonconsecutive repeat must be at opposite places, and the
two consecutive unions with the intervening pair would be the same
target triangle. All event triangles are distinct.

With three pairs, pairwise intersection makes them a triangle or a
star. A triangle repeats the target event triangle, impossible.
With four pairs, either they form a star or a 4-cycle: if three
successive pairs have a common point z, the fourth must contain z
or connect the two outside endpoints of the first and third, in
which case two event triangles repeat. Otherwise the four successive
intersection points are distinct (opposite intersection points
being equal would repeat a pair), giving the 4-cycle. In that case
the motion edges of opposite transitions coincide, so M(e)=0,
impossible.

In the star case all old e-link tetrahedra are carried to the star
of one target vertex z. The event triangles in the link sphere of
z are the edges of a simple cycle on the distinct outer endpoints.
The e-link walk in the dual graph of this link sphere crosses that
cycle once for each event and never crosses it elsewhere. A simple
cycle in a sphere separates, so there are an even number of
crossings. Thus precisely four events occur.

The four old event triangles have different third vertices, all
in the union of the two other-neighbor sets of the endpoints in H.
Consequently each endpoint has degree three and they have no common
partner. A tainted partner edge therefore belongs to no triangle of
H. A 3-cycle comparison on a face taints all three edges of a
partner triangle, so none occurs. If a swap has two or three other
partner pairs in its triangle (including the swap tag there are at
most three pairs), the case of three partner pairs is also forbidden:
the two other pairs in that case would be tainted. Thus differences
are all swaps and each face has either just its tag or its tag
and one tainted partner edge.

Each tainted partner edge has exactly two events at each endpoint,
where the event center is the old vertex shared with the swapped
edge. If two incident partner edges were tainted at one vertex,
the wedge between them would have to be used in both directions:
each of them needs both of the other available old partners at
that endpoint. But their shared wedge is one triangle with only
one swap. Therefore the tainted partner edges are a matching.

Now assume H' is also subcubic. For any tainted partner edge uv,
write its successive images as {z,l_i}, i modulo 4. At a taint
event the old endpoint not moved by the swap carries z, and the
reverse swap tags the two leaves on either side of the event.
Within a gap between events, the carrier of z can change only
at a triangle tagged uv. Whenever the event centers at the
ends of a gap differ there must therefore be such a tag in the
gap. It produces a reverse partner edge z l_i; that edge is
tainted in reverse by either event bordering the gap (the other
endpoint is a leaf being swapped). There are at least two such
gaps, since both old endpoints occur as event centers. Their
distinct reverse tainted partner edges meet at z, contradicting
the already proved reverse matching condition. No old partner
edge can be tainted. Finally, with B empty the K_{2,3} argument
above requires every nonempty partner component to have at most
two vertices but every active vertex to have degree three. This
rules out all disagreement.

Consequently any counterexample has maximum partner degree at
least four in some direction, without hypotheses on girth or
triangle-freeness. This is not a reconstruction theorem for
arbitrary sphere dual graphs.

## Motion rank in the prime subcubic case

**Hand proof, independent review pending.** Suppose the old sphere has
no nontrivial 4-edge cut in its facet graph and H is subcubic; no
hypothesis is made on H'. Then the cycles M(e) of its tainted partner
edges are independent over F_2, even when H contains 4-cycles.

Suppose a nonempty combination of their N(e) vanishes. Take a selected
tainted partner edge uv and one event triangle uvw, with tag uw after
possibly switching u and v. Here vw is not a partner edge, since there
are no partner triangles containing a tainted partner edge. In N(uv)
the coordinates vw and uw are present (each old third vertex occurs
only once). A column N(f) can contain an edge only if that edge meets
an endpoint of f. The tainted partner edges form a matching. Thus the
only other selected column that could cancel vw is N(wx), with wx a
tainted partner edge. It must use vwx as event triangle, tagged vx.
Similarly the only possible cancellation of uw in N(uv) is N(wx),
so uwx occurs and is tagged uw. Finally vx occurs in N(wx), and its
only possible canceling column is N(uv), so uvx occurs and is tagged
vx. The four distinct old vertices thus give the full four triangles
of a tetrahedron boundary. Vanishing old H_2 makes these triangles
a dual cut. The assumption on cuts makes one side a single actual
tetrahedron, with vertices u,v,w,x.

In the matched tetrahedron consider the pair representing uv. The
faces uvw and uvx both give taint events of uv from this tetrahedron.
In the first event the common anchor is the image of v because tag
uw fixes v; in the second it is the image of u because tag vx fixes u.
This contradicts that a tetrahedron has distinct corners, and proves
independence. Hence the cycle rank of H' is at least the number of
tainted old partner edges, at least one quarter the number of active
old vertices by the earlier good/bad counting. The same argument
without the no-cut hypothesis shows that a dependence forces a
nontrivial 4-edge cut. It does not bound the reverse cycle rank above.

In addition, without primeness, any old tainted partner edge in the
one-sided subcubic case gives a reverse vertex of partner degree at
least four among its anchor and the leaves of its carrier-flip gaps.
Indeed at least two reverse tainted edges z-l_i occur at these gaps.
The local proof of four events and the two-at-each-end distribution
for each such reverse edge requires only that its own endpoints
be subcubic. If all the listed vertices were subcubic, two reverse
tainted edges would then use their shared wedge twice, a contradiction.

The preceding independence proof in fact does **not** require the
no-cut hypothesis. Keep the four old triangles forced by cancellation.
The same four dual edges form a cut in the reverse sphere, so the
corresponding distinct reverse triangles are a mod-two cycle. Every
mod-two cycle on four distinct triangles is a tetrahedron boundary:
start with abc, use a different triangle to cancel each of ab, bc,
ca (three distinct triangles are needed), and compare the remaining
side edges to see that all three new third vertices coincide. The
tetrahedron need not be present.

The old tag uw is untainted, so both target event triangles
corresponding to uvw and uwx contain its same stable target edge.
Their intersection is exactly that edge. The other two triangles,
from uvx and vwx, intersect in the stable target edge of tag vx.
On a tetrahedron boundary the common edges of complementary pairs
of faces are opposite, hence disjoint and together contain all four
vertices. But the target anchor of uv is on both of its event
triangles and outside the target tag in each: a transposition fixes
that anchor and swaps the other two vertices. Thus the same anchor
would lie outside both opposite tag edges, impossible. This proves
independence, and the cycle-rank lower bound above, for any old
subcubic partner graph in combinatorial 3-spheres.

## One-sided subcubic reconstruction

**Hand proof, independent review pending.** In any unequal
reconstruction of a combinatorial 3-sphere, each of the two partner
graphs has maximum degree at least four. Equivalently, one subcubic
partner graph suffices to force equal transports.

Assume H is subcubic. Use B and the two-apex description of each
active vertex outside B above; by the four-event lemma the tainted
partner edges are a matching and all differences are swaps. Suppose
u in B is a partner of v outside B. Let ux be the tainted matching
edge at u. One of its two u-centered events must use tag uv, on
triangle uvx. Thus uvx swaps u with v and fixes x. Vertex x is not a
partner of v because ux has no common partner of its endpoints; it
follows that x is an apex of v. The parity argument above makes v a
degree-three nonpartner point of D_x. All three edges of D_x
incident with v must join it to distinct partners of x, since each
such triangle moves x by swapping it with another vertex on the
triangle and v is not one of those partners. As x has at most
three partners and u is one, triangle uvx must also move x. This
contradicts its tag uv. No partner edge joins B to an active
vertex outside B.

A nonempty component disjoint from B would have all degrees three
yet at most two vertices, by the shared-apex condition. Finally,
if B is nonempty, sum M(e) over all its tainted partner edges.
Every old non-tainted tag with a bad endpoint occurs at exactly
one event at that endpoint: the other two partner edges at a bad
endpoint are precisely its two necessary tags. It therefore
occurs twice globally, since no edge runs between B and its
complement. Equivalently, every changed triangular event cancels
its motion edge with the event at the other endpoint of its tag.
Thus the sum of those M(e) is zero, contradicting independence.
So B is empty and there is no active vertex. Apply the same
argument to the reverse comparison.

This excludes a whole shape of possible counterexample without a
reverse degree, cut, or girth hypothesis. Its hypothesis refers
to a comparison with a putative competitor, not to an invariant
automatically certified by the tetrahedron graph. It does not
handle arbitrary partners of degree four or more.

## The direction constraint and five or six events

In an oriented target sphere, coorient every event triangle by the
old e-link's crossing direction (via the matched directed dual edge),
and give it the corresponding face orientation. For a stationary
gap with value P, the entire path consisting of both flanking events
and the intervening dual edges is in the true dual link cycle of P:
the two flanking event triangles also contain P. The traversals of
both flanking events have the same circular direction in this true
link cycle, because the path is simple and cannot backtrack. If the
gap would cover the complete old link starting and ending at the same
event, it would have only one event, already excluded. Oriented
transverse links then imply the two oriented event triangles induce
the same edge orientation on P. Concretely, with an oriented P
and positive angular direction in an oriented transverse disk, any
face oriented by a dual crossing in that angular direction has the
same induced orientation on P. Reversing angular direction reverses
all these induced orientations.

Give each candidate edge a signed orientation relative to increasing
labels. The product of forced sign ratios over the transitions must
be +1. At the common endpoint of two successive candidate edges,
one induced direction enters and the other leaves (as these are two
edges of the same oriented triangle). Thus the forced ratio is -1
if the common endpoint has the same index in both sorted pairs, +1
otherwise. This is a purely combinatorial necessary test independent of
direction choices, since changes of reference signs telescope.

Replay node verify-motion-words.mjs in this directory. It exhausts
cyclic pair words of length three through six subject to distinct
union triangles, nonzero mod-two motion and the sign constraint.
Relabel the first pair as 01; subsequently an event changes only
one endpoint so at most one new label is added, numbered in order
of first appearance. The enumerated counts thus keep possible
duplicates from swapping the first two labels, but no possible word
is missed. The only five-event survivors have five distinct image
pairs on five vertices, no common anchor, and mod-two motion on
five edges (therefore a 5-cycle). Six events still admit 4- or 6-edge
nonzero motions and may repeat an image pair. This verifies the
finite filter only, not realizability in a competitor or a solution
in maximum degree four.

### Degree four versus reverse girth six

**Argument plus a finite checker, independent review pending.**
If H has maximum degree four and H' has girth at least six
(including a forest), the transports coincide. The earlier
girth-only argument required girth at least seven in this case.

Every tainted old partner edge must now have six events, with M(e)
a simple 6-cycle (an even graph of at most six edges in H').
The short-word checker retains only the six-leaf star shape when
the motion is a simple 6-cycle. Six distinct old third vertices
require three other partners at each endpoint with no common
neighbor. As in the subcubic case this excludes any nonidentity
even permutation, and every tainted partner edge lies in no
partner triangle. Its three events at each endpoint use all
other partner edges as tags. Two tainted edges at one endpoint
would need the same triangle to be tagged both ways, so these
tainted partner edges again form a matching.

An active vertex outside that matching has only stable tags.
Its moving graph in its spherical link has no edge between two
partners (any such changed face moving the vertex would taint
one of its incident partner edges). Choose a nonpartner vertex
of that moving graph and follow the target image of the old
marked corner around it. As in the first girth argument this is
a nonempty closed trail with no repeated edges: its edges are
the distinct stable images of the tags encountered. There are
at most four. This contradicts reverse girth at least six.

The independence proof applies word for word to the six-leaf
motion: a cancellation yields precisely the same four old faces,
a reverse tetrahedron boundary, disjoint fixed tag images and a
common anchor outside both. It uses no upper bound of four on
leaf count. Since every active vertex is matched, each tag on a
matched endpoint occurs twice globally, once on either endpoint.
Thus the sum of all M(e) would vanish, contrary to independence
unless no partner edge is tainted. There are then no active
vertices, as already shown.

## Even simple motions and a general girth bound

The preceding degree-four/high-girth argument in fact needs no
enumeration. Track the two elements of P as distinctly named tokens.
At each event the shared pivot is the token that stays, and the
other token moves along the motion edge. Use token order (first
token, second token) as the reference orientation on each current
P. At each transition the pivot keeps its index; by the direction
constraint the signs on the two successively oriented pair edges
are opposite. Consequently the final order is the initial order
for an even event count, and its reversal for an odd event count:
the first and last underlying pair carry the same edge orientation,
while the reference sign has been multiplied by (-1) per event.

Suppose M is a simple cycle and each event uses one of its edges
exactly once. The moves orient its edges cyclically: net occupancy
is zero at every vertex, so each vertex receives and emits one move.
If a token starts off that cycle it remains fixed, giving a
constant anchor. Otherwise both tokens move along the oriented
cycle, and they cannot pass one another. Number its vertices in
that direction modulo m. Lift the positions with initial difference
strictly between 0 and m and increase the moving position by 1
at each event. Their difference remains in (0,m), since equality
or a difference of m would give a collision. If the final named
positions matched the initial ones modulo m, each lift would
increase by a multiple of m. The sum of increases is exactly m,
so one would increase by m and the other by zero, contradicting
the difference bound. Hence in this case the two named positions
are exchanged. In particular, when m is even only the fixed-anchor
case is possible; when m is odd only the two-moving-tokens case
is possible. This is a hand argument, with the finite enumeration
above still useful for motions with canceled edges or shorter cycle
components.

**General girth consequence.** Let d be at least three. If H has
maximum degree at most d and H' has girth at least 2d-2, then
the transports agree. For any tainted partner edge, nonzero M
and the event upper bound force 2d-2 events and M a simple cycle
of this length. By the even simple-motion argument it has a
constant anchor. Distinct third vertices force exactly d-1 other
partners at each of the two endpoints and no common neighbor.
As in the degree-four argument, all differences are swaps,
tainted partner edges form a matching, active vertices outside
that matching yield a reverse closed trail of distinct tags of
length at most d (less than 2d-2), and the independent M(e)
vectors would sum to zero if the matching were nonempty. Those
arguments require no special value of d: saturating d-1 wedges
at an endpoint gives the matching, and the independence proof
uses just the fixed anchor and the reverse four-face boundary
from a cancellation. No restriction on the number of vertices
of the original sphere is used. This does not handle reverse
girth 2d-3 or lower, where odd nonanchored motions may occur.

### The next girth band

**Hand proof, independent review pending.** For d at least four,
the girth hypothesis above improves to girth(H') at least 2d-3.
Set g = 2d-3. This is at least five, so there is no reverse partner
triangle, hence every changed comparison is a transposition. A
tainted partner edge can have only g or g+1 events. Since the
cardinality of M has the same parity as the event count and a
nonzero M contains a cycle of length at least g, M must be a single
simple cycle of the same length as the event count (two such
cycles would need at least 2g edges). It remains to exclude g
events, because the even g+1 case uses the preceding proof.

With g events, the two tokens on the target motion cycle are
exchanged. A token is carried by one of the two marked old
endpoints. At a motion event this carrier assignment cannot switch:
the swapped old endpoint is the moving token, and the other old
endpoint stays. In a stationary gap it can switch only at a
triangle tagged by the old edge itself, and each such triangle
does switch it. On returning to the starting tetrahedron the
matched corner of each old endpoint is the same, hence the
number of gaps with an odd count of such tags is odd.

Such a gap must have the two tokens adjacent on the target cycle:
a swap tag gives a reverse partner edge between their positions,
and a cycle of length g has no chord in a graph of girth at least g.
Start cyclically in any odd-tag gap, naming the token positions
0 and 1 along the directed motion cycle. The exchange requires
the first token to move exactly once and the second g-1 times,
since the sum of forward movements is g. The first token must
wait until the second reaches some k between 2 and g-1, then move
0 to 1 (it could not move first because 1 was occupied, and the
second cannot reach 0 before this step). Before that one step,
besides the initial adjacent gap, adjacency is possible only at
second-token position g-1. After the step, besides the gap returning
to the start, adjacency is possible only at second-token position
2. The two extra possibilities require respectively k=g-1 and
k=2, so cannot both occur, since g is at least five. Thus at most
two distinct gaps allow tags, and odd parity means precisely one
of them has an odd number. This is the chosen start/end gap.
Every other gap has even tag parity, so in all motion events
the old endpoint assigned to the first token is the same, and
similarly for the other token. The two old endpoints thus account
for respectively 1 and g-1 moves. But each endpoint can account
for at most d-1 distinct old third vertices (its other partners).
This contradicts g-1 = 2d-4 > d-1.

This gives a new sufficient condition for equal transports.
It relies neither on finite enumeration nor on identifying a
chosen sphere from a graph alone; assessing low-girth competitor
pairs remains necessary for the general conjecture.

### One canceled edge and reverse girth 2d-4

**Hand proof, independent review pending.** If d is at least six,
maximum degree(H) at most d and girth(H') at least g = 2d-4
force equal transports. Here g is even and at least eight.
A nonzero M has exactly one cycle: its size is at most g+2
and two cycles would need at least 2g edges. Event count is
one of g, g+1, g+2, with matching parity for size(M).

All differences are transpositions (a 3-cycle would give a reverse
partner triangle). In any stationary gap, a carrier flip can occur
only if the current pair is a reverse partner edge, by a tag of the
old pair. Only the parity of those tags in the gap affects carriers
at events. The total number of odd gaps has the parity of the token
exchange, as in the preceding proof.

If M is a simple cycle of the full event length m, an even m gives
an anchored star. Its anchor can be adjacent in H' to at most
one cycle leaf: two spokes form a cycle with the shorter connecting
arc of length at most floor(m/2)+2 <= g/2+3 < g. There is at most
one possible tagged gap, and parity is even, so only one old
endpoint moves, m times, impossible since m>d-1. Odd m is g+1.
Its motion cycle is chordless (a chord with the shorter arc makes
a cycle shorter than g), so the previous argument for an odd
simple motion still applies: one odd gap and the 1 versus m-1
imbalance.

The last case is g+2 events and |M|=g. Every edge of M is used
once, and there is exactly one other edge f used twice.
Indeed the two extra occurrences could also consist of using
one cycle edge three times; that case cannot occur: the token-flow
and girth argument below treats it separately.

If f is outside M, it is not a chord, so it either misses the
cycle or is a pendant edge attached at a single cycle vertex z.
The number of moves in each direction across f agrees, by cut
balance in the graph of used motion edges. The cycle moves all
go the same direction, by balance on the cycle. The named tokens
return to their starting positions since g+2 is even.

* If f misses the cycle, there is one token on each motion
  component. At most one edge of H' joins an endpoint of f to
  any cycle vertex: two such edges with the shorter cycle arc,
  plus possibly f, create a cycle of length at most g/2+3
  (if they join the same cycle vertex and distinct endpoints,
  they create a triangle). The pair on that sole possible tag
  edge can occur in at most one cyclic stationary gap. Otherwise
  the cycle token must be stationary there across two successive
  moves out and back by the other token on f, repeating the same
  union triangle. Hence no gap has odd tag parity, and the old
  endpoint counts are g and 2.
* If f=z-x is pendant, the token using f goes out and back along
  it. Since each named token returns to its original vertex,
  the number of its cycle moves is a multiple of g. The token
  using f cannot make the entire cycle while the other token is
  stationary on the cycle, as this would collide. Thus the other
  token makes all g moves and must cross z while the first is at
  x. The only possible tag gaps are immediately before retreat
  with the moving token at the predecessor of z, while the moving
  token is at z and the retreating token is at x, and immediately
  after return with the moving token at the successor of z.
  Indeed there are no cycle chords and x can have no second
  cycle neighbor (would give a cycle of length at most g/2+2).
  The moving token visits each vertex once, and the retreat must
  encompass its visit to z. Between consecutive possible tag
  positions the two tokens make one move each. Parity limits
  odd tag gaps to zero or two, and the interval between any two
  of the listed gaps has equal numbers of moves by the tokens.
  A reassignment across two gaps therefore leaves the old endpoint
  counts g and 2, as without flips.

It remains to rule out a cycle edge f used three times. The used
graph is the cycle alone. Conservation of net motion at each
vertex applies to signed edge traversal counts. On the other g-1
edges the net is one in a common direction. Hence f is used twice
forward and once backward. The two tokens cannot pass on the
cycle, even with that one backward move: lift to positions with
difference in (0,g) and change each by +1 or -1 as needed; leaving
that interval would collide. Even event count fixes both named
positions modulo g, while total net forward increase of the two
lifts is g. One lift must therefore increase by g and the other
by zero, taking their difference outside (0,g), impossible.

In all cases a tainted partner edge is impossible, as g>d-1.
Finally if all tags are stable, a nonempty comparison yields a
reverse closed trail of at most d distinct tag images, as above.
This contradicts g>d. The unrestricted degree and low reverse
girth cases remain unproved.

### Saturation shortcuts: d=5 included

**Hand proof, independent review pending.** The previous girth
bound holds also for d=5, and the proof of the whole band simplifies.
Let d be at least five and g=2d-4 at least six. As before a
tainted partner edge has g, g+1, or g+2 events. Every difference
is a swap since the reverse graph has no triangle.

With g events, M is a simple g-cycle and its anchor is adjacent
to at most one leaf of that cycle in H': two spokes with the
shorter arc would give a cycle of length at most g/2+2 < g.
Thus at most one gap admits tags of the old edge itself; no gap
has odd tag parity since the pair tokens do not exchange.
Only one old endpoint moves, g>d-1 times, impossible.
With g+1 events, M is a simple (g+1)-cycle. It has no chord by
the shorter-arc bound, and the odd simple motion proof applies
verbatim: the old endpoint counts would be 1 and g, impossible.

Thus all tainted partner edges have g+2=2d-2 events, saturating
their endpoint neighbor sets. Exactly as above, there are no
partner triangles at such edges, and they form a matching. For
each tainted edge, the tags of its 2d-2 events are distinct old
partner edges: different third vertices give different tags
at either endpoint, and neither tag can be the tainted edge itself.
All these tags are untainted since the tainted edges form a
matching. Their distinct stable reverse images are precisely the
motion edges of the events. In particular, no motion edge is used
twice. Thus M is a simple (g+2)-cycle and has a global anchor
by the even simple-motion argument. This avoids analyzing the
one-canceled-edge motion words one at a time: the words can pass
local tests but cannot occur in a globally saturated comparison.

Now every active old vertex belongs to the matching, as an
active vertex with only stable tags produces a reverse closed
trail of distinct tag images of length at most d<g. Summing the
M vectors over the matching cancels all its tags, contradicting
their independence by the four-triangle proof (which only
requires stable tags, a matching, and global anchors).

### Local comparison when both partner graphs have degree at most four

A finite necessary test (not realizability) is replayed by
verify-quartic-local.mjs. Assume reverse girth at least four.
There are only swaps. The verifier enumerates every pair word
with four through six events, and all parities of same-pair tags
in stationary gaps; equivalently it guesses which stationary gaps
switch the association of old endpoint and named token. A gap
with odd count must supply the tagged reverse edge, and the
association at the end must match the token permutation. It
checks old endpoint motion counts at most three, and checks
the necessary reverse edges (all motion edges and the tagged
gap edges) for absence of triangles and maximum degree four.
For potential even tags, no reverse edge is required: ignoring
them only enlarges the checked space. Thus the only surviving
shapes have (events, motion support, vertices, anchor):
(4,4,5,yes), (6,6,7,yes), and (6,4,6,no). This gives a fully
exhaustive finite necessary check, not a proof of consistency
with full vertex links.

A six-event tainted partner edge saturates both endpoints.
Two such edges cannot meet: their common wedge would need to
be used in two different directions as a swap. In the six-event
four-motion shape, two different events use the same reverse
motion edge, while all event tags are distinct old partner
edges. At least one of those two tags is tainted, since stable
tag images are injective. This tag meets the given six-event
edge and therefore must be a four-event edge. So every canceled
six-event motion needs an adjacent anchored four-event motion.
A four-event motion must have two carrier flips, on opposite
gaps: adjacent reverse spokes would form a triangle, a single
odd gap would violate the token parity, and no flip leaves four
moves at one endpoint. These two reverse spokes are themselves
tainted. Whether these mutually constrained four- and six-event
motions can be globally placed is open.

### Both partner graphs subquartic and triangle-free

**Argument plus the quartic finite checker above; independent
review pending.** If each of H,H' has maximum degree at most
four and is triangle-free, the transports agree.

For a motion with constant anchor z, the event center is the
old endpoint that moves; the other old endpoint carries z.
There must be at least two stationary gaps whose end events
have different centers. Otherwise all moves would occur at one
old endpoint, exceeding three; and a cyclic binary sequence
that changes at all changes at least twice. In any such gap
there is a tag of the old edge, giving the reverse partner
edge from z to the gap leaf. (It is not merely a possible
edge: the old carrier of z has changed, so there was an odd
count of tags in the gap.) At each flanking event, this reverse
edge is tainted. The old common vertex of its inverse transition
is precisely the unmoved old endpoint at that event: the target
z-corner was fixed by the forward swap, and consequently its
preimage is the fixed member of the inverse pair. The two
flanking events have different centers and hence different
unmoved endpoints. Thus the reverse motion of the spoke is
not anchored. By the symmetric quartic checker, it must have
six events. The anchored word types have distinct leaves,
so the two flip gaps give two distinct reverse tainted edges
with six events, meeting at z. But two six-event tainted
edges cannot meet, by endpoint saturation and the unique
shared wedge. This contradiction rules out anchored motions.
The nonanchored six-event type requires an adjacent four-event
type by the stable-tag injection already proved. That adjacent
type is anchored, so it too is impossible.

It remains to handle a comparison with no tainted partner edge.
At an active old vertex v all moving link edges join a
partner to a nonpartner, because otherwise the comparison
would taint a partner edge. Around any nonpartner vertex of
the moving link graph, the stable tags give a closed trail
of distinct reverse images, as in the original girth proof.
Triangle-freeness forces the nonempty trail to have length
at least four, hence exactly four. Each such nonpartner
vertex touches all four partners of v. There are at least
two: with just one, the moving graph would consist of
bridges. There are at most two by planarity of the spherical
link (three would contain a K_{3,3}). Thus D_v is K_{4,2}.
Its two nonpartner vertices are the two apexes that occur in
the two changed triangles for every tag at v.

Adjacent active vertices have the same pair of apexes, since
the triangles used by their shared tag must agree. Therefore
each connected component of H has a common apex x, and x is
not in the component (the apex at x cannot be x). Every edge
uv of that component gives the triangle xuv. Hence the component
embeds as a graph in the spherical link of x. It is finite,
simple, triangle-free and 4-regular, contradicting the planar
bound of at most 2n-4 edges for at least three vertices.
So there are no active vertices, proving equality. The conclusion
is a restriction on any putative counterexample, not a graph-only
test that all competing reconstructions meet its hypotheses.

### Quartic asymmetry: no six-event anchored word against a triangle-free side

The next joint check permits triangles in H, but supposes both
partner degree bounds are four and H' is triangle-free.
The forward checker restricts an anchored motion to four or
six distinct leaves, with exactly two carrier-flip gaps on
opposite leaves: reverse spokes are independent on that leaf
cycle (two neighboring leaves would give a reverse triangle);
at most three are independent, even parity then allows only
two flips. The endpoint motion cap is three, so with six events
they cut the cycle into arcs of length 3 and 3. With four events
triangle-freeness makes them opposite.

The inverse crossings at the two ends of an original flip gap
lie on the same reverse spoke's true link, and the intervening
part of the path also lies in that link. The inverse image pair
is the original old pair throughout the gap, so these are
consecutive taints in the reverse motion word. The events change
the reverse spoke's leaf corner both times (z was fixed by
both swaps), but induce two disjoint old motion edges: these
old tags used the two different old endpoints and distinct old
third vertices. Their shared inverse stationary gap has odd
tag parity. At those events their common fixed old vertices
differ, so the inverse word is not anchored. The four-event
classification is always anchored, independently of triangles,
so the inverse word has five or six events. Two six-event
reverse edges cannot meet at z by saturation and the shared
wedge argument.

The exact finite test verify-quartic-two-spokes.mjs enumerates
all necessary reverse words satisfying these conditions,
then places both of them simultaneously over the specified
old pair and old tags of the forward word. It does not impose
absence of triangles on the old partner graph. Starting labels
0 and 1 denote the two old endpoints; labels 2+i denote the
prescribed distinct old third vertices of the original motion.
In each reverse word numbered in order of first appearance,
the pair positions immediately after and before the fixed gap
identify the corresponding third vertices. Other vertices may
coincide with unused named vertices or fresh predecessors
without restriction except injectivity within a word. Taking
the union of required old edges and imposing degree at most
four therefore overcounts, rather than missing, actual joint
placements. Reverse words are deduplicated only after preserving
their length, the pairs adjacent to the gap, the set of required
old partner edges, and the count of reverse leaf-centered moves.
There are 88 such word templates. The stabilized results are:
60 singly feasible placements and zero joint placements for six
events; 145 single and 1,363 joint for four events. Therefore
the six-event anchored case cannot occur, while the four-event
case is not resolved by this test. This is author-side replay
of a finite necessary test plus the stated geometric reduction.

### The remaining canceled six-event type against a triangle-free side

Keep both degree bounds at four and require H' to be triangle-free,
not H. A surviving canceled six-event motion has an old tainted
partner edge uv, whose six moves saturate both endpoints. The
quartic checker also verifies that the two events with the repeated
reverse motion edge f are centered at different old endpoints.
Their distinct old tags are therefore disjoint edges s=ua and
t=vb for distinct old third vertices a,b.

At least one of s,t is tainted by stable tag injectivity, and
a tainted one must have four events because six-event dirty edges
form a matching. For such a four-event star, the only possible
reverse partner images of its pair are the two opposite spokes:
two spokes at adjacent leaves would make a reverse triangle, at
least two opposite spokes are needed to balance its moves, and
no third independent leaf is possible. Both spokes are actual
flip gaps and are reverse-tainted. The repeated edge f is the
reverse image of this tagged old pair at one of its tag crossings,
so f is one of those spokes and hence reverse-tainted. The other
one of s,t cannot be stable: otherwise its full old and reverse
links agree, forcing its fixed reverse image f to be untainted.
Thus both s,t are four-event anchored tainted edges, and the
reverse word around f has at least two distinguished odd flip
gaps with disjoint initial pairs s,t. The surviving four-event
words and these joint restrictions do not yet prove absence of
all nonunique comparisons.

The canceled six-event case of this asymmetry is in fact
excluded by verify-quartic-canceled-spoke.mjs. The reverse
word of its repeated edge f is nonanchored and therefore has
five or six events. It has disjoint distinguished gaps for
s and t; both are on two distinct old anchor words. The
forward quartic checker states that the six-event four-motion
word has six image vertices, with no anchor. Its only repeated
motion edge is disjoint from the simple motion square: there
are exactly five distinct motion edges, no chord by
triangle-freeness, and a pendant edge would give only five
image vertices. For the last assertion, every image vertex
moves at some event unless it belongs to every image pair,
which would be an anchor. In the two forward events using
f the reverse tag is f itself, while in each of the other
events the target triangle contains at most one endpoint of f
(the moving token uses the square). Thus none of the six known
old event triangles can appear as inverse taint triangles of f.

The test labels the old e endpoints 0,1, their disjoint tags
s,t as 0-2 and 1-3, and their four further partner neighbors
as 4,5 and 6,7 respectively. It enumerates all candidate inverse
words, tags, and an additional distinguished gap disjoint from
the distinguished initial gap. Embeddings put the two denoted
pairs on s and t in either order of endpoints and respect
distinct labels within a word. They may reuse any compatible
known labels and add new ones. Imposing maximum degree four
on the union with the seven prescribed old partner edges and
excluding the six prescribed event triangles leaves no
placement. This removes the canceled six-event motion against
a triangle-free side, together with the earlier elimination of
its six-event anchored motion. Four-event anchored motions
and their global incidence remain.

### Global residual shape in the asymmetric quartic case

Keep maximum degree four on both sides and suppose H' is
triangle-free. By the finite checks, all old tainted partner
edges have the anchored four-event form. Every reverse tainted
partner edge f occurs as the image tag of some old tag s.
Such an s cannot be stable, because then the entire true link
would carry to the true link of f, making f stable. Therefore s
is an anchored four-event edge. In its old image sequence the
only two reverse partner images are its opposite flip spokes,
so f is one of these spokes. In particular every reverse
tainted edge has five or six events (the inverse spoke cannot
have an anchor, including the universally anchored four-event
case).

More generally a pair P in a stationary gap in the reverse
word of f is an old partner edge if and only if the gap has
odd tag parity. In the nontrivial direction, P is tainted
as an old partner edge at either flanking event. Its forward
stationary gap with image f is exactly the same dual path:
the interior has the two same edge images in both directions,
and the end crossings taint them both. Thus the corresponding
old four-event motion has its flip at this gap, proving odd
parity. Odd parity in the reverse word directly provides an
old partner tag. This also shows that each such odd gap
corresponds to one old anchored edge using f as a spoke.

Let J be the subgraph of tainted edges of H'. Every edge
uses either two or three taint events centered at each
endpoint, with at least one three-count endpoint. At a vertex
of J, a wedge of two reverse partner edges can contribute at
most one event centered there: there is only one triangle
with the three vertices, and triangle-freeness precludes
the opposite tag. Thus J has maximum degree at most three,
since four incident dirty edges would need at least eight
wedges among only six. If J-degree is three, all counts
are two. If J-degree is two, at most one count can be three:
among four partners only five wedges involve one of the
two tainted edges. At J-degree one the three-count condition
can occur at most once. Consequently each vertex is a
three-count endpoint of at most one dirty edge, and vertices
of J-degree three are never such endpoints.

For a component of J with n vertices, q edges, b trivalent
vertices and r six-event edges, counting these endpoint
charges gives q+r <= n-b. In a connected component q is
at least n-1. Therefore the possibilities are paths,
simple cycles, or a tree with one trivalent vertex and
three leaves. A six-event edge is possible only in a path
and at most once there. On a cycle every edge has five
events and every vertex is the three-count endpoint of
exactly one incident edge. At a vertex z of this cycle,
the odd gaps of each incident reverse edge with forward
anchor z are in bijection with the old anchored edges
using those two spokes: there are only two dirty edges
at z. The two incident edges therefore each have the same
number t(z) of these odd gaps. But one of the incident
edges already has three events centered at z, giving only
two at its opposite endpoint. Each gap anchored at z must
sit between two events centered at that opposite endpoint
and there can be at most one such gap. Thus t(z) is 0 or 1.
Every five-event reverse word has odd tag parity, so for each
cycle edge zw we obtain t(z)+t(w)=1. Cycle components are
therefore even, with alternating anchored positions. This
does not exclude paths, even cycles, or tripods globally.

Finally the old four-event motion squares with any fixed
anchor z are linearly independent in the link of z.
Their target event faces all contain z; a linear combination
of them with zero boundary must be zero, since the edge
opposite z in any one face is in no other face containing
z. In a selected old motion, at least one event face is
private among all tainted old partner edges: a nonprivate
event would require all three old edges to be partners,
but there are at most three old common neighbors of the
endpoints and four distinct event third vertices. Therefore
even the zero combination of those face sets is impossible
unless it uses no motion square.

The flag --asymmetric-reverse on verify-quartic-local.mjs checks
the reverse residual using all the known forward four-event
anchor conditions. To be an odd gap it must have the original
two distinct centers: the flanking inverse events have the
same reverse center, their old motion edges are disjoint,
and the old forward anchor corresponds to the other reverse
endpoint. An even gap is not an old partner edge, so if it
is forced by the word to be one of the old motion edges or
an odd gap edge the word is rejected. This exhaustive
necessary test leaves 20 instances of five events (with the
same label normalization as the earlier checker). In each,
the count of gaps anchored at the light endpoint exceeds
that of the heavy endpoint by exactly one. In a one-gap
word the old pair at that gap is a chord of its motion
pentagon with a unique common neighbor on the pentagon.

As a result the reverse dirty graph J has no cycle component:
an anchored position on its earlier alternating cycle would
be light in both incident words (each has one gap), while
each vertex on such a component must be heavy in exactly one
word. The tree components of J have bounded size. Indeed
every leaf has zero anchored gaps, and every bivalent vertex
where a five-event edge is heavy has local anchor count one
on both incident five-event edges. This is because the other
edge is light, bivalence requires equal counts, the heavy
end has count at most one and the light end at least one.
Two consecutive such vertices with their intervening edge
heavy at one, light at the other would give equal counts 1
at both ends, impossible for a five-event edge.

For a tree with only five-event edges there is exactly one
vertex with no heavy incidence, the root. The heavy
incidences point away from it: each nonroot vertex has just
one incoming incidence, and by the tree structure it is
the one on the edge from its parent. Thus every arm from
the root has length one or two; a one-step arm contributes
one anchored gap at the root and a two-step arm contributes
two. On a path the root has two arms of the same length,
giving path length 2 or 4. On a tripod the root is the
trivalent vertex, and the sum at the root is even (each old
anchor uses two spokes), so exactly one or three arms have
length two, giving 4 or 6 edges. Finally a path with a
single six-event edge has its two endpoints as roots of
the arms of five-event edges. The arm lengths, and their
anchor counts where they meet the six-event edge, are in
{0,1,2}; an absent arm gives zero because that vertex is
a leaf. Parity on the six-event edge makes the sum of the
arm lengths even and positive. The path therefore has 3
or 5 edges. In all cases each connected component of J is
one of finitely many small trees. This bounds a whole
component, but not the number of components or whether
distinct components can be pasted compatibly into a
pair of spheres.

### Stable tags in the asymmetric quartic case

**Hand proof, independent review pending.** Assume both maximum
degrees are at most four and H' is triangle-free. Suppose no
partner edge is tainted in either comparison. Indeed it would
suffice to assume this for H: every changed face would then
have only its stable tag, whose full link maps to the full
reverse link, so every reverse tag would also be stable.
Then the transports agree.

As in the triangle-free subquartic argument, every active old
vertex has moving link graph K_{4,2} and each old component C
has two common apexes. Fix one apex x, and embed C into the
oriented 2-sphere Lk(x) by its triangles xuv. Each old tag
occurs in exactly two changed faces (the two apexes), and its
stable image gives a bijection of old and reverse tag edges
preserving their occurrences. For any reverse active vertex
w, the partner points in D'_w consequently have degree two.
Every nonpartner point has degree at least three, by the
stable-tag trail (a nonempty closed trail with distinct edges
in a simple graph cannot have length one or two). There are
at least two such points, by the no-bridge condition. There
are at most two, since their degrees sum to twice the degree
of w, at most eight. Hence the degree of w is three or four,
and both nonpartner points meet all its partners. So D'_w is
K_{3,2} or K_{4,2}. The inverse images of the tags at w form
a simple 3- or 4-cycle Z_w in the old partner graph. Those
old edges lie in one connected old component C.

Follow Z_w in either direction. At an old vertex v of Z_w,
the link of the edge xv traces the sectors between consecutive
old partner edges in the embedding of C in Lk(x). The target
label of the old v-corner can change only at the four tagged
faces xvu (the four partners u of v). These four changes use
distinct reverse partner edges, a simple 4-cycle, so the
four sector labels are distinct. The two edges of Z_w incident
with v occur consecutively in the rotation at v: their image
edges are incident with w, so they are the two transitions
bounding the unique sector where the v-corner has target
label w. Note which side of the directed polygon this sector
occupies at v. For a directed edge u-to-v in the polygon,
its tagged face xuv induces the transposition of u,v. The
two sides of edge uv in the link Lk(x) index just the two
tetrahedra across xuv. A given w on the stable reverse tag
is thus the image of the u-corner on one side of uv and
the v-corner on the opposite side. Hence the chosen sector
signs at u and v are opposite (left/right refer to the
directed polygon in the same oriented link sphere). Around
a closed polygon these signs alternate, so Z_w has even
length. This excludes degree three at every reverse active
vertex.

The reverse moving links therefore all have the K_{4,2}
form. Each reverse partner component has a common apex by
the shared-tag argument and embeds in its link 2-sphere.
It is triangle-free and 4-regular, contrary to the planar
edge bound. Thus no active old or reverse vertices exist.
In the asymmetric quartic case any discrepancy must now
contain one of the bounded nonempty reverse dirty components,
rather than an all-stable comparison.

### Reverse components cannot all be two-edge paths

**Argument using the finite residual word test; independent review
pending.** Suppose J is nonempty and all its connected components
are two-edge paths. Each path has a single old four-event anchor
edge e=uv: its two reverse edges both have five events, the leaves
of J cannot have anchored gaps, and the central vertex is light
for each. The anchor counts on the two central spokes are each
one, as follows from the odd gap count and the light/heavy test.
Write z for the reverse anchor and x,y for its two dirty leaves.

For each of these two reverse five-event words with only one
flip, let u-a and v-b denote the old tags at the two events
flanking the flip, and let r denote the common neighbor of
the old chord uv in the motion pentagon. Up to direction
and labeling the five target-old event faces and their tags
are as follows:
  uvb (vb), ubr (ur), bra (ba), rav (vr), uva (ua).
The centers of those reverse events are respectively leaf,
center, leaf, center, leaf. This is the one-flip template
of the finite test (it can likewise be obtained by moving
two tokens around the pentagon). In particular the two
reverse center events use old motion edges ur,vr, and
the third reverse leaf event uses old motion edge ab.

All four of the old rim tags u-a and v-b for the two spokes
are stable: their reverse images are rim edges incident with
a reverse J leaf and are not its dirty spoke. Also the four
third vertices are distinct and none is a common partner
of u,v. Indeed if a flank triangle were a partner triangle,
the same event would taint its second partner edge. That
edge is also a four-event anchor, and the reverse pair gap on
the other side of the flank event, on the spoke applicable to
this flank, would then be an additional odd gap. This
contradicts the single odd gap of that reverse word.
The two reverse pentagons therefore require the same r,
distinct from the four rim-third vertices: u and v already
each have three partners, so they have room for only one
additional common partner. Both ur and vr are stable. At least
one of the two reverse words uses two stable center tags,
because if both used the other dirty spoke as a tag at z,
they would require the same wedge in opposite directions.
That word tags stable reverse edges at both its center events,
which therefore have stable old images ur and vr. These
stable image tags are exactly the two reverse stable edges
incident at z, since z also has its two dirty spokes.

The vertex r is incident to an old dirty edge. For example,
the moving graph D_r contains the link edge u-b from the
face ubr. The pair rb cannot be an old partner: the same event
would taint it, with anchor equal to the fixed image of b,
namely the reverse J leaf x. A J leaf cannot be a forward
anchor since that requires two spokes. For the same reason
none of the four rim-third vertices is a partner of r.
Nor can D_r contain v-b, since the tag rv on that triangle
would taint the already stable old tag vb. Consequently the
number of events moving r at the nonpartner b in D_r is at
most three. If all edges at r were stable, its stable tag
trail at b would be a nonempty closed trail with at most
three distinct edges in the triangle-free reverse graph,
impossible.

Let s be any dirty old edge at r, corresponding to another
length-two reverse component. Its common partner cannot be
u or v. For example if it were u, the other endpoint of s
would have to be a partner of u different from r; it cannot
be v since rv is stable, and the other two candidates are
the rim-third vertices at u, none a partner of r. Hence
the common partner, the other endpoint of s, and u,v are
four distinct neighbors of r, and the two distinct tag
neighbors of s at r must be exactly u,v. The reverse images
of these two stable tags are the two stable edges at z.
They are consecutive rim edges of the component of s,
touching at its non-spoke rim midpoint z, so the two
stable neighbors of z are exactly the two J leaves of
that other component. This also proves uniqueness of the
other component, and hence of s. We obtain a directed
map from the nonempty finite set of components to itself,
without self-maps, by sending each to this next component.

On a directed cycle of length k number the old edges
e_i=a_i b_i so that the common neighbor of e_i is a_{i+1}.
The first endpoint a_i uses as its two tag neighbors the
endpoints a_{i-1}, b_{i-1}. All these old edges e_i are
vertex-disjoint: both endpoints have degree four, their
other three neighbors are stable, and hence no two are
incident. If k=2 then the common neighbor of e_i is
one of its own tag neighbors, impossible. Let c_i be the
tag neighbor at b_i whose event pairs with the event tagged
a_i a_{i-1} at one of the reverse spokes. The five-event
template requires a stable edge a_{i-1}c_i, the middle
reverse leaf-event tag. As a_{i-1} is saturated, and c_i is
neither b_{i-1} (distinct old event third vertices) nor
a_i (an endpoint of e_i), it equals a_{i-2} or b_{i-2}.
If k=3 then a_{i-2}=a_{i+1} is forbidden as the common
neighbor, so c_i=b_{i+1}. This gives for every i the edge
b_i b_{i+1}, so b_i has two tag neighbors b_{i+1},b_{i-1}
(the fourth neighbors after its endpoint and its common
neighbor). But b_{i-1} already occurs as a tag neighbor at
a_i, violating distinctness of all four third vertices.

If k is at least four, c_i cannot be a_{i-2}, because
b_i would then be an additional neighbor of a_{i-2},
whose saturated list consists of b_{i-2}, a_{i-1},
a_{i-3}, b_{i-3}. Thus c_i=b_{i-2}. Let x_i be the leaf
of component i where the middle stable tag is
a_{i-1}b_{i-2}. That same old tag is one of the rim tags
of component i-1. Its stable reverse image therefore
joins x_i to a leaf of component i-1, and x_i must be a
rim midpoint of component i-1. It is not the midpoint
z_{i-2} (a distinct center), so it is the other midpoint
m_{i-1}. Hence x_i is adjacent to both leaves of component
i-1. Its four reverse neighbors are its own dirty center
z_i, its two rim midpoints z_{i-1},m_i, and its third
leaf-event tag neighbor. The two leaves of component
i-1 are distinct from both z_i and z_{i-1}, so m_i is
one of those two leaves. But the same argument with
index i+1 gives m_i=x_{i+1}, a leaf of a different
component. This is impossible. Thus reverse dirty
components cannot all be two-edge paths; combinations
with the longer allowed tree types are still open.

## Quartic reconstruction with just one triangle-free partner graph

**Argument plus exact finite replays, independent review pending.**
If both partner graphs have maximum degree at most four and
either one is triangle-free, the transports agree. In this
statement the two input complexes are combinatorial 3-spheres,
and the partner graphs are relative to the given dual-graph
identification. The result does not impose these hypotheses
on all competing reconstructions and so does not settle the
general sphere question.

To finish the asymmetric case (take H' triangle-free), no
reverse dirty spoke can be used twice by distinct old anchor
motions at the same reverse anchor z. First, two distinct
old anchors e and s cannot both use the same *pair* of reverse
spokes f,g at z. At the reverse spoke f, their two odd gaps
are both flanked by events centered at the spoke leaf
(different from z), of which there are at most three. Thus
the two gaps must share a flanking event. Its target-old
triangle is the union of e and s, since these are the
successive distinct pair values at that event. The same
would hold for the reverse spoke g. But a triangle cannot
taint two reverse partner edges in the triangle-free H':
it would need the third, tagged edge as well.

Now suppose two old anchors e=ua and s=ub use just the
same spoke f at z. The same argument gives a shared event,
with old triangle uab swapping a and b. Both old edges
have exactly two taint events centered at u. The wedge
with the other edge at u cannot be used (uab has its tag
ab), so u has degree four and the remaining partners c,d
are the two tags at u for *both* e and s. The two tag
edges uc,ud are stable: at u each has already lost its
wedges with ua and ub, since those wedges are used with
tags uc/ud and taint ua/ub respectively; if either uc or
ud were tainted it would need two available wedges at u
and has only the wedge with the other one. The fixed
reverse images of uc,ud are two distinct edges, and in
each forward motion square they form the consecutive
two-edge rim segment from the two events centered at u.
The two outside endpoints of that segment give precisely
the two flip spokes, since the event centers switch at
the boundaries of the segment. Both old anchors therefore
use the same pair of reverse spokes, already ruled out.
This argument proves at most one anchored gap per endpoint
of each reverse dirty edge.

The bounded-component result now leaves only the two-edge
path (5,5) and the three-edge path (5,6,5): the other
lengths and tripods require at least two anchored gaps at
one endpoint of an edge. In the three-edge path write its
vertices x,z,z',y in order. Let f=zz' be the central
six-event edge and e,e' its two old pairs at the odd gaps
anchored at z,z' respectively. Each outer five-event
edge has just one odd gap (at its internal endpoint).
Every occurrence of the outer edge xz as a reverse tag
therefore maps to the single old tag e: the gap containing it
has an old partner pair and hence odd parity, by the gap
equivalence. Likewise every tag z'y maps to e'.

In the f-word, the two events flanking the e' gap are
centered at z and use distinct tags z-p,z-q given by the
two midpoints p,q of the e' rim in the link of z'.
The tags are z-p and z-q; x is on the other dirty arm,
p and q being middle vertices of the rim. More explicitly
each of p,q is adjacent in H' to z and y along the rim; if
one were x then x and y would be joined by the rim, and
xy is not a dirty edge but this would not alone be forbidden.
The source face for such an equality would, however, be
z'zx and the reverse tag xz. Its target-old partner tag
would be e, as just proved. This would mean e is a motion
edge in the f-word. Equivalently, if neither is x, the
three-visit saturation at z with neighbors z', x, p, q
forces the third tag to be xz, also giving e as a motion
edge. Thus in either case the f-word contains as a motion
edge one of its own two odd gap pairs.

The asymmetrical replay of verify-quartic-local.mjs checks
that none of the 36 six-event words with exactly one odd
gap anchored at each endpoint has an odd gap pair used
as a motion edge. This contradicts the required f-word,
eliminating the three-edge path. Hence if J were nonempty
it would consist entirely of two-edge paths, already
excluded by the directed cycle argument. The stable-tag
argument then proves equality.

## The first even comparison in a prime subquartic pair

Here prime means **no nontrivial four-edge cut** in the
common facet graph. This subsection excludes a changed face
with a 3-cycle permutation when both partner graphs have
maximum degree four; it does not exclude all-swap comparisons
when both partner graphs contain triangles.

**Reduction and exact finite replay (independent review pending).**
A 3-cycle event taints each of its three old edges. For one
such edge, write the image-pair word starting immediately
before that event. Rotate the names of the shared three
corners so that the first pair is {0,1}, the second is {1,2}
and the shared target face is {0,1,2}. The three forward
words therefore have cyclic rotations of these base labels.
The carrier at this chosen first event is known from the
given old-to-target labeling on that tetrahedron. At a swap
event just one old endpoint uses a third-vertex slot and the
carrier assignment stays the same across the event. At an
even 3-cycle event, the third vertex must be a partner of
both endpoints, and the assignment switches across the
event: the shared target corner belonged to different old
endpoints on its two sides. At each stationary gap the
assignment switches only if there is an odd number of
tags of the old pair itself. Each old endpoint has at most
three other partners, and distinct events use distinct
third vertices. Thus event count plus even-event count is
at most six. With at least one even event and at least
four events (the general short-motion check), the total
event count is four or five. The token-order condition is
unchanged; it comes from the target oriented links, not
from comparing source endpoint names.

Enumerate all local target words of those lengths, the
even-event subset including the first event, and the tag
parities. Every motion edge, every pair of an even-event
triangle, and every tagged stationary pair is an edge of
the target partner graph. Combine the three words across
the same 3-cycle triangle. Their other event faces must be
distinct, because no other source face can contain two
different edges of the original triangle. The combined
target degrees are at most four. For any other known
target event face containing a target shared-triangle edge,
its reverse taint status and permutation parity are fixed
by that face's known swap tag or 3-cycle. These mandatory
reverse events are included in the reverse word for that
edge, which also has four or five events (its first is even).

For the prime filter, four faces forming a tetrahedron
boundary are a closed mod-two support and hence a dual cut
in the sphere. Since the graph is prime, it is the boundary
of one actual tetrahedron. Such a tetrahedron can contain
at most two event faces of any one word; if two, they must
be consecutive around the source link, since the matched
tetrahedron is visited just once. If the resulting known
four-face supports force the entire boundary of a
4-simplex, the sphere is that boundary by dual connectivity.
Its five-facet graph determines it with all graph
automorphisms: relabel the first tetrahedron and its four
neighbors, whose respective extra vertex must coincide
by their pairwise ridge adjacency. This case cannot yield
a discrepancy.

For every remaining forward triple the three target
triangle corners already have partner degree four
(checked in the replay). Thus any new event in one of the
reverse words uses a reverse source third vertex from the
known partner set of its endpoint(s) in this finite graph.
The reverse local templates reverse the cyclic permutation
on the shared face; this is implemented by swapping the
first two reference labels for each edge. Assign reverse
source event triangles to their required known faces where
applicable, with the prescribed swap tag and parity.
Simultaneously embed the three reverse target words in
the original corner labels and apply the degree and prime
filters. On any known face appearing on both lists the
triangle correspondence must be one-to-one, contain the
specified original old partner edge, and agree with the
known swap tag (or even parity already checked in the
reverse-source assignment). Missing face correspondences
are unconstrained, which can only enlarge this search.

Replay verify-quartic-even-prime.mjs. The number of
single local templates is 54. The forward joint levels
have 54, 2,004 and 11,928 placements, leaving 1,136
after the prime filters. For 772, 254 and 107 of these
the respective first, second and third inverse stages
have no placements. The final three forward candidates
give four joint placements; every one has at least
three four-face boundaries in the reverse sphere
sharing the same face {0,1,2}. They would be three
distinct actual tetrahedra incident with that face,
contradicting thinness. Therefore no such 3-cycle
event occurs in a prime pair with both degree bounds four.
The unresolved subquartic case now includes all swaps
with triangles in both partner graphs.

### A shared swap face cannot be a partner triangle in both directions

**Argument plus finite replay, independent review pending.**
In the same prime subquartic setting, after excluding 3-cycle
comparisons, no swapped face can have all three pairs as
partners on both the source and target triangles.

Fix a shared face labeled 012 on both sides with the swap
of 0 and 1, fixing 2. Its two tainted old edges 02 and 12
have relative pair words initially 02->12 and 12->02.
Each has four or five events: the first third vertex is
a common partner, so subsequent events centered at the
old fixed endpoint 2 have at most two remaining partner
slots, while the other endpoint has at most three moves
including the first event. The analogous conditions hold
for the two tainted reverse edges if both target partner
sides are present. These two swapped-word templates use
the same token orientation and tag parity tests as before
with no even events; notably the first corner assignment
is fixed by the chosen starting tetrahedron.

Replay verify-quartic-swap-triangle-prime.mjs. The 42 source
templates give 718 pair placements after distinct-face,
degree and old-link-order filters. Impose both target
partner sides and reject 414 placements by the degree
bound. Generate the two reverse-source word event matches
over the known target partner edges, permitting any
additional edges and labels consistent with degree four.
A previously used target event face has a fixed transposition,
so its source-side incidence and known old tag must agree.
When combining reverse words with the forward placement,
require one-to-one correspondence of event triangles; at
any shared event the original specified old edge is
contained in the recovered triangle, and the original tag
and recovered tag agree. There may be unknown triangles
outside these word sets, which do not impose restrictions
in the enumeration. Of the degree-eligible placements
238 have no first reverse word, 64 no second joint reverse
word, and two forward placements leave four joint matches.

In every joint match the known target triangles force a
tetrahedron in the prime case whose faces corresponding to
a single reverse word are not consecutive in that word.
For example, 0234 is forced, whereas its two event faces
023,024 occur in the order 012,023,025,024 of the reverse
link of 02 (and the enumeration checks the analogous
witness even if an unused outside label differs). This
violates the true edge-link traversal rule. Thus this
mutual-triangle-at-the-swap branch is excluded; it does not
show that every swap-face triangle on one side corresponds
to a partner triangle on the other.

## A planar cut-space obstruction for all stable tags

**Hand proof, independent review pending.** Assume neither
partner graph has any tainted edge, and the stable image
edges of every partner star in either direction contain at
most one simple cycle. Then the transports agree. In particular
this closes the all-stable case with both maximum degrees
four even when both partner graphs contain triangles.

Each changed face has a unique tag and is a swap. At an
active old vertex v each moving link edge runs from a
partner to a nonpartner. Each nonpartner link vertex supports
a closed trail of distinct stable tag images (the v-corner
moves as one follows its link), of length at least three.
The image graph of the partner star has at most one simple
cycle, so every one of these nonempty trails is that same
cycle. Every partner at v occurs in a changed face and
therefore in one of these trails. Consequently every
nonpartner in the moving link connects to all d_v
partners, with d_v at least three. There are at least two
nonpartner vertices (otherwise all its edges would be
bridges) and at most two (otherwise the moving graph in
a sphere would contain K_{3,3}). Thus D_v=K_{d_v,2}.
The same argument applies in reverse. One useful sufficient
condition for the hypothesis is that each maximum partner
degree is strictly smaller than 3/2 the opposite partner
girth: two distinct simple cycles would have union of size
at least 3g/2, from their two lengths and the length of
their nonempty even symmetric difference.

Every component C of H shares an apex x: the two apexes
at adjacent partners agree by the two changed faces of their
stable tag, and hence propagate through the component.
Thus C embeds in the 2-sphere Lk(x) by the faces xuv.
The image stable edges of C form an entire connected
component C' of H': the image star at every vertex of C
is connected (indeed a cycle), and the same property with
the inverse stable map ensures that no other edges of a
reverse component can be missed. Both C and C' are nonempty
if there is any discrepancy.

Assign arbitrary values in F_2 to vertices of C'. Pull the
resulting cut edge-vector back along the stable edge
bijection, obtaining b on C. This b is a cycle vector:
the image edges in each old vertex star are exactly the
edges of a simple cycle, so the cut values sum to zero.
It is also a cut vector of C, as can be checked via the
faces of the planar embedding in Lk(x). Around any old
vertex, the label of that corner in the reverse sphere
is constant within each sector of C in Lk(x), since the
only moving faces containing the apex and this old vertex
are the faces from its incident tags. At an edge uv of C,
the shared face xuv swaps the two corners u,v and fixes
the apex corner. The two sides of uv in Lk(x) thus
exchange the reverse values of the two old endpoints.
For either incident face of the planar embedding, b(uv)
is the sum of the two corner values on that face-side
at u and v: one of these values is the other endpoint
of the reverse tag because of the exchange. Summing around
the boundary walk of any planar face gives zero, by
telescoping the sector value at every visit to a vertex.
The face boundaries span the cycle space of a connected
planar graph over F_2, so b is orthogonal to every cycle,
equivalently a cut. This argument allows repeated vertices
in a face walk.

The image of the cut space of C' has dimension |V(C')|-1
and is contained in the intersection of the cut and cycle
spaces of C. This is a proper subspace of the cut space of
C: a vertex star, viewed as a cut, is not a cycle because
at any of its neighbors it has degree one in a simple
graph. Thus |V(C')|-1 <= |V(C)|-2. Applying the same
argument in reverse gives |V(C)|-1 <= |V(C')|-2, a
contradiction. Therefore there can be no active component.
No hypothesis on orientation of the original planar
component other than its spherical embedding is needed.

### Sparse dirty endpoints cannot support a large subquartic discrepancy

**Hand proof, independent review pending.** Under both partner degree
bounds four, let A and A' count active partner vertices and B and B'
the numbers of endpoints of tainted partner edges. Then
  A + A' <= 103 (B + B').
Thus the earlier all-stable obstruction has a quantitative version:
a nontrivial comparison cannot confine its taint to sublinear endpoint
sets in the two partner graphs.

Here is the boundary version of the planar argument. Call an active
vertex good if it is not a tainted-partner endpoint. At every good
vertex all its incident tags are stable. Its image star has at most
four edges, hence at most one simple cycle, giving the same
K_{d_v,2} moving link. Adjacent good vertices have the same two
apexes. A connected component C of the good-induced graph
therefore embeds into an apex link sphere; the tags from its
vertices to bad vertices meet the same apex link. Let Q_C be
the reverse graph of the stable images of every tag touching C,
including its boundary tags to bad vertices. Q_C is connected:
the reverse images at a good vertex form a cycle, and the cycles
at adjacent good vertices share the image of their common tag.

Contract every image boundary tag in Q_C, leaving possible loops.
A cut on the contracted graph pulls back to a vector b on the
old tags touching C whose boundary entries are zero. On C,
the vector is a cycle by the old running-corner color telescoping,
including the vanished entries at boundary tags. It is also a cut
of C by the facial walks in the planar embedding: the two sides
of each old internal edge exchange its endpoint sector labels,
and within a face of C the deletion of an intervening boundary
tag does not change the sector value (its reverse cut entry
is zero). Thus every such cut gives a vector in the bicycle
space of C. Pullback is injective for cut vectors, since the
full stable edge map is injective and the removed boundary
entries are zero. If q_C is the number of quotient vertices,
the dimension q_C-1 is therefore at most
  |V(C)| - 1 - rank_F2 Lap(C),
where Lap is the ordinary diagonal-degree plus adjacency
matrix in characteristic two. This is the dimension of
cut intersect cycle since cut values are gradients with a
one-dimensional kernel, and taking their boundary is the
Laplacian.

Call a reverse good vertex remote if every tag in its star
has inverse image between two old good vertices. Its inverse
star is a cycle in one old good component C, so it is assigned
uniquely to C. Such a vertex is never incident to an image
boundary tag, hence survives as a distinct quotient vertex
and the number assigned to C is at most
  |V(C)| - rank_F2 Lap(C).
For one-vertex C there is in fact no remote assignment
because there are no internal tags; use deficit one there.
Otherwise a packing of vertices pairwise at distance at
least three in C has size at least |V(C)|/17: a greedy
chosen vertex removes at most 1+4+4*3=17 vertices within
distance two. The corresponding Laplacian rows are nonzero
with disjoint closed-neighborhood supports, so their number
lower bounds the rank. Thus the total number of remote
reverse good vertices is at most 16/17 the number of old
good vertices, with the singleton case included.

A reverse good vertex that is not remote meets the image of
some stable tag incident to an old bad vertex. There are at
most 3 B such stable tags, since each bad vertex used at
least one of its at most four partners on a tainted edge.
So there are at most 6 B reverse good vertices not remote.
Writing G and G' for the two good counts gives
  G' <= (16/17) G + 6 B,
and symmetrically G <= (16/17) G' + 6 B'.
Adding yields G+G' <= 102(B+B'), and the stated result.
The comparison still need not have bounded partner degree
or large regions of stable tags, so this is an obstruction,
not unrestricted reconstruction.

## Dirty partner cycles from a vertex motion boundary

**Hand proof, independent review pending.** Let K be a connected
closed combinatorial 3-manifold with H_2(K;F_2)=0, and let
K' be any closed combinatorial 3-manifold with an identified
facet-ridge graph. In particular K can be a 3-sphere; K' need
not be one. For every reverse vertex w moved by the comparison,
the old tainted-partner graph contains the nonzero cycle
d D_w, where D_w is the set of old triangles at which the
reverse comparison moves w. Thus a forest of old tainted
partner edges suffices for uniqueness, with no degree, girth,
prime, or orientability assumptions. This supplies a shorter
ending to the subcubic matching proof and to the asymmetric
quartic case once its triangle-free dirty graph is a forest.

To prove the support assertion, take an old primal edge uv and
traverse its true dual link. At each matched tetrahedron take
the sum in F_2 of the indicators that its old u- and v-corners
have target label w. This sum returns to its starting value.

If uv is not an old partner edge, at an event face containing
uv there cannot be a 3-cycle (all pairs of its old triangle
would then be partners). A nontrivial swap is not tagged uv,
so it moves exactly one member of the pair uv and the third
vertex of that triangle. The sum of indicators changes precisely
when the reverse swap moves w, since exactly one of the two
swapped corners is counted. Therefore the parity of D_w at uv
is zero. If uv is an untainted old partner edge, every changed
face containing it is tagged uv by a swap: any other swap or
a 3-cycle would taint it. Its image pair is fixed over the
whole link, and the number of swaps is even because the two
named corners return to their positions. Thus again the
coefficient of d D_w is zero. The boundary is supported on
the old tainted-partner edges and is a cycle by d^2=0.

That boundary cannot vanish. If it did, H_2(K;F_2)=0 would
make D_w a tetrahedron-chain boundary, namely a dual cut.
The same cut is a tetrahedron-chain boundary in K', without
any homology condition on K'. But the corresponding nonempty
set of reverse triangles all contain w, and the edge opposite
w in each triangle belongs to no other triangle in that set.
Its reverse boundary is therefore nonzero, a contradiction.
If the old dirty graph is a forest, it has no nonzero cycle
vector, forcing equality of transports.

### One short edge per ridge suffices

If every old triangle has a primal edge whose true link has at
most five facets, then every dual edge lies on an induced
cycle of length three, four, or five. Each such cycle is
intrinsically a true edge link in either reconstruction, by
the small induced cycle lemma for manifolds with spherical
vertex links. At its ridge, its turn fixes the corner
opposite that primal edge. Consequently any changed triangle
uses a swap of the two endpoints of a short-link edge as its
tag (two different short links would fix both). Each such
edge is stable across its entire true link because that link
cycle agrees in the two complexes. All partner edges are
therefore stable. The preceding boundary contradiction proves
uniqueness. This strengthens the simpler sufficient condition
that two short links cover each triangle. In graph language
the hypothesis is coverage of every dual edge by induced
cycles of length three, four, or five, and the homology
condition concerns only the known reconstruction.

### Allowing a cactus of all-long triangles

Call an old primal edge short if its true link length is at
most five; call a shared triangle all-long if none of its
edges is short. Suppose the union of the 1-skeleta of all-long
triangles is a graph in which these triangles have disjoint
edge sets and their triangle boundaries span its cycle space
over F_2. Equivalently its only simple cycles are just these
triangles: it may have arbitrarily many of them connected
at vertices in a cactus. Then the same uniqueness conclusion
holds under the old homology condition.

A long partner edge can only first arise at an all-long
triangle: a changed non-all-long triangle is a short swap.
An old long partner edge therefore has a unique face
where it can be a tag. Every boundary d D_w above is
supported on the union of the all-long triangles, and on
each triangle block its coefficients must be either all zero
or all one by the cycle-space assumption.

If an all-long triangle changes by a swap, just its tag
edge can be a long partner among its three edges. That
edge is tainted: it is tagged once at its unique all-long
face, whereas a stable partner would be tagged an even
number of times around its entire link. For either endpoint
w of its reverse tag, the coefficient of d D_w at this
old edge is one. Indeed for any other swap along its link,
the two-endpoint indicator sum telescopes as above; only
its unique own-tag swap is missed by that sum, since
both endpoints move inside the pair. No even event can
occur there other than its unique all-long face, and that
face is a swap. This one nonzero coordinate in the block
is impossible.

If instead an all-long triangle changes by a 3-cycle,
all three edges are tainted. For each edge, at its unique
even event let the pivot be the common vertex of its
two target image pairs before and after the crossing.
At other faces along that edge only swaps of a different
tag occur, still captured by the two-endpoint indicator sum.
At the even event all three target vertices move, but the
indicator sum changes only for the two nonpivot vertices
in the symmetric difference of its two image pairs.
Thus the coefficient of d D_w at this edge is one
exactly when w is its pivot. The three pivots for the
three old edges of an even triangle are distinct: a cyclic
permutation sends the three pairs around the three sides
of the target triangle, with different pairwise intersections.
Taking w to be one of those pivots gives one nonzero
coordinate in the block, again impossible. Hence no
all-long triangle changes and all remaining tags are short
and stable, proving reconstruction.

Neither sufficient condition is known to hold in all
combinatorial 3-spheres. Examples with many long links have
interacting all-long triangles outside these conditions.

### Activity, long-face count, and iterative exclusive-tag tests

In fact for a comparison from K with H_2(K;F_2)=0, every
active reverse vertex is incident to a reverse tainted partner
edge. If not, its D_w only uses swaps tagged by stable reverse
edges; any 3-cycle moving w would taint partner edges at w.
Every such stable reverse tag gives a stable *old* partner
tag, since its full true link and its constant pair image
agree in both directions. So D_w does not pick up contributions
from swap tags on old dirty edges, or from any even event.
The two-endpoint indicator sum now shows its old boundary
also vanishes at old dirty edges. This contradicts the vertex
motion boundary theorem. For two mod-two homology spheres
both active vertex sets therefore consist exactly of dirty
endpoints; this strengthens the earlier density estimate.

More generally the formula for an old long edge e and a
reverse active vertex w is
  (d D_w)(e) = XOR of the following contributions:
  * w belongs to the reverse image tag at an old swap tagged e;
  * w is the pivot of e at an even event.
In the first item e is preserved (the two endpoints exchange
places), so the indicator sum over its old endpoints misses
the swap. In the second item the two-endpoint sum sees just
the two nonpivot moved vertices. All swap or even contributions
to a long e occur at all-long faces. A global all-long swap
therefore adds two entries to this edge-by-vertex matrix, an
even event three (one per side). Let s and t count these
two types of changed all-long faces; let g be the girth of
any old graph supporting all the dirty edges. Every nonzero
boundary column has weight at least g. Thus
  g * (number of active reverse vertices) <= 2s + 3t.
The symmetric inequality requires reverse vanishing H_2.
For two spheres, the earlier subcubic exclusion in each
direction gives at least five active vertices on both sides:
a graph with at most four vertices has maximum degree at
most three. Therefore there cannot be any unequal pair if
the number of all-long triangles is at most four, regardless
of their arrangement. If the comparison is known to use
only swaps, at most seven all-long triangles also suffice.
These last thresholds use both homology assumptions via
the bound on each active vertex set.

There is a finite mode test requiring only the known old
facet list and H_2(K;F_2)=0. Start with identity, each of
three swaps, and the two even cycles (grouped into one
mode) at every all-long triangle. Form P from all edges
that can become long partners under the current modes.
Call an edge exclusive to a triangle if it can become a
partner at that triangle only. The formula above determines
its full boundary row at a chosen mode of the triangle:
zero, the two-element reverse tag, or the singleton pivot.
Compute, for every edge of P, its incidence vector in a
binary fundamental cycle basis. A zero vector means every
boundary column must have entry zero there. Two equal
vectors mean every boundary column must have equal entries
on the two edges. For two exclusive edges in the same
face, the possible row descriptions can be compared without
knowing any reverse labels: a single swap can give a
nonzero pair only on its tag, and the three even singleton
pivots are distinct. Reject modes violating either test,
recompute owners and cycles, and repeat. Each step only
removes impossible hypotheses. A forest of remaining edges
then proves uniqueness by the boundary theorem.

This also gives a useful easy condition for overlapping
all-long triangles. If their 2-complex L has vanishing
H_1(L;F_2), every boundary column is a sum of its triangle
boundaries. Two free edges of one triangle then have equal
entries (each appears in that face alone). At a triangle
with at least two free edges, even modes are impossible
and no free edge can be a swap tag. Hence if the graph
remaining after deleting such free edges is a forest,
uniqueness follows. This covers edge-sharing books as
well as the earlier disjoint-edge cactus. Nonzero rank
at the end of the mode test is inconclusive.

Author replays: verify-dirty-cycle-modes.mjs certifies the
38-facet Doolittle sphere (one all-long face), the seed
100040 10-vertex/28-facet Pachner sphere (two all-long faces
sharing an edge), and the seed 120007 12-vertex/50-facet
Pachner sphere (four all-long faces in two such books).
Their candidate cycle ranks drop respectively 1->0, 2->0,
and 4->0. This computation validates the filter on these
inputs, not the general reconstruction conjecture.

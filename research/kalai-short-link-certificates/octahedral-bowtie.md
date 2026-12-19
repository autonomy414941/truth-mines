# Five-tetrahedron octahedral sides of marked eight-edge bonds

Throughout this note, an eight-edge bond in the marked dual graph
is an octahedral sphere in the indicated realization. The graph
identification alone does not mark its six corner labels.

## Shape and recognition

A side with five tetrahedra and eight boundary triangles has no
interior vertex. Such a vertex would occur in at least four tets
(its link is a simplicial sphere); its incident tets have at most
one boundary triangle each, and if there is one remaining tet it
has at most three boundary triangles by connectivity. In either
case this gives at most seven boundary triangles. Hence an
octahedral side with five tets uses exactly its six boundary
vertices. The exact enumeration in verify-octahedral-bowtie.mjs
finds six fillings for a fixed labeled octahedral boundary.
With opposite pairs ab, cd and pq, one normal form has central
tet abcd and four other tets abcp, abdp, acdq, bcdq. Its inside
dual graph is a bowtie (two triangles meeting at one vertex only),
with two outward ports at each of the four noncentral tets.

Conversely, a bond side of that dual type in any closed
combinatorial 3-manifold has the same shape. The two triangles
are true edge links. Their defining edges in the central tet
are disjoint: the two pairs of ridge omissions are disjoint and
cover the four vertices. Call them ab and cd. In the first
edge link the two other tets have an extra vertex p outside
abcd, and the second likewise q. If p=q, the four noncentral
tets pairwise share ridges, violating the induced bowtie. Thus
these six vertices are distinct and its eight port triangles
are exactly the octahedral boundary. This does not identify the
two ports of any one noncentral tet across an arbitrary marked
comparison.

## Caps and the precise ambiguity

The two octahedral diagonals ab and cd are interior edges of
the small side. Neither can occur in the retained other side:
the full star of each is the corresponding dual triangle.
More generally a non-boundary edge cannot occur in both sides
of a spherical cut, since its connected cyclic link would then
cross a port containing the edge. Once the boundary corners
are identified (for example from a rigid retained side), one
can cap the big side using four tets around either ab or cd.
The presence in the small side already follows from two marked
ports of one noncentral tet. A quadrilateral disk using either
of these diagonals exists in the small side, giving a four-tet
cap of that small side by the disjoint third diagonal rule.
Therefore both sides admit shrinking synchronized caps if their
corners are identified and the other side has at least five
tetrahedra. This sharpens a test based solely on finding an
existing two-triangle equatorial disk in the side to be capped.

Without corner identification, replacing the five side tets
by four with axial edge pq would need to pair each port of
the p arm with a port of the q arm, according to its two
equatorial corner labels. Each arm has two leaf tets and
their two ports. The abstract possibilities are exactly the
16 bijections taking each leaf's two ports to different
opposite leaves (choose a bijection independently at each
of the four leaves). This counts abstract boundary assignments,
not realizable global comparison competitors; pq can also
be present on the retained side and prevent using that cap
there. For cap along ab the two p leaves preserve their own
port pairings; the relative pairing across the q leaves and
attachment of the resulting four-cycle depend only on the q
arm's two orientation bits. Symmetrically for axis cd. In
particular if one arm's labeling is known on its ports
relative to the central tet, choosing the opposite arm's
axis makes the corresponding four-tet capped graphs agree;
no matching of the unresolved arm's two ports within each
of its leaves is needed, since each such leaf's ports go
to the same cap tet.

The two interior edges of the bowtie have legal individual
3-to-2 moves in both triangulations, since their equatorial
triangles are absent in the bowtie and would otherwise use the
other interior edge on the opposite side. This does not by
itself synchronize those moves: the two arm orientation bits
are the graph-marked obstruction. The next issue is forcing
at least one arm's port correspondence from the exterior, or
excluding a potential comparison in which both arms change.

## One-arm synchronized replacement (arbitrary closed target)

Suppose the ab arm is unmarked but the cd arm is known to keep
both central-to-leaf transports (with the central facet labeling
fixed). Replace the entire bowtie by abcp, abdp, abcq, abdq.
This is a ball on the same octahedral boundary, with internal
four-cycle ordered by the Cartesian product {c,d} by {p,q}.
The exterior cannot contain ab because its complete old link
lies in the bowtie, so gluing introduces no collisions.

For the p leaves abcp and abdp, both old ports of either leaf
become ports of the corresponding cap tetrahedron. Their unknown
relative ordering is irrelevant. For the q leaves acdq and bcdq,
the c-ports attach to abcq and d-ports to abdq. The assumed fixed
transports determine these choices from the marked graph on both
realizations. Thus the new dual graph with written outside and
cap markings is shared. In either capped realization, the
intersection of the four cap tetrahedra gives ab, the
intersection of the two p cap tetrahedra minus ab gives p,
and the intersection of the two q cap tetrahedra minus ab gives
q. The equally marked square edges identify c,d up to the
permitted simultaneous interchange. A marked simplicial
isomorphism of the capped pair therefore extends to the original
five-tet balls by restoring the normal form on these vertices.
This avoids a separate reconstruction theorem for the small side.
A minimal nonidentity marked comparison cannot have a bowtie
with an inactive arm.

A degree-three pair is known in both realizations and its
ridges can only retain or transpose that pair. Around its
complete link the number of such transpositions is even. In
particular the arm is inactive if at most one of its ridges
can transpose it, e.g. two of the three ridges contain another
known short pair. The checker also reuses the surviving possible
short-tag modes from global pruning. This is a valid
synchronized recursive reduction without an assumption on
target homology or on either entire boundary being premarked.
The source homology assumption of downstream peeling is
preserved because the operation replaces one ball by a ball.

## Sharp local obstruction for four-tet replacement

The four-tet octahedral fills likewise have no interior vertices,
and exact enumeration gives precisely the three axial fills.
Enumerate the four binary leaf-port swaps (two per arm).
For each of the 256 ordered pairs of assignments, form the
port-labeled cap graph, including its four internal edges.
The check gives:

* Axis ab agrees exactly when neither q-arm bit differs.
* Axis cd agrees exactly when neither p-arm bit differs.
* Axis pq agrees exactly when all four bits agree.
* Distinct axes never yield the same port-labeled cap graph.

This can also be read directly from the port pairs: ab retains
pairs within the two p leaves, cd within the two q leaves, and
pq always crosses arms. If both arms differ, no possible
four-tet cap works under the existing port marking, even when
all diagonals are allowed by the retained side. This is only a
local obstruction: it neither realizes the two assignments in
global marked competitors nor rules out a cap-and-exterior move
using more than these five tetrahedra.

## Overlap obstruction for the smallest enlarged patch

Consider two bowties sharing the degree-three ab link, in
different ab sectors: central tetrahedra abcd and abcp, and
opposite links cd and cp, with distinct new apices q and r.
There are seven tets on seven vertices. The ten boundary
triangles are given in verify-overlapping-bowtie-caps.mjs, with
letters a,b,c,d,p,q,r = 0,...,6. The ball has three interior
edges ab, cd, cp. Its five two-port leaf tets are abdp, acdq,
bcdq, acpr, bcpr, in that order.

Any replacement with at most six tets and this seven-vertex
boundary has no interior vertex. If it has one, at least four
tets contain it and each has at most one boundary face. The
remaining at most two have at most three boundary faces each.
To reach ten requires equality: a four-tet interior star and
two outside tets with one internal neighbor each. Each outside
tet then attaches by a face to the star, and can add at most one
new vertex to its four boundary vertices, allowing at most six
boundary vertices, contradiction.

A full relaxed enumeration on the seven boundary vertices
branches on an unsatisfied face, maintaining incidence one
on prescribed boundary faces and two internally. It finds
11 candidate caps with at most six tets; four use only existing
edges. For the obstruction all 11 are allowed, without needing
to show each is a geometrically legal filling. The cap graph
is labeled by its ten ports, unmarked cap nodes handled by
all permutations.

The six comparison bits are the five leaf port swaps and the
choice of whether the two last leaves exchange their ab roles.
The latter is induced by exchanging ab at central tetrahedron
abcp; exchanging ab at abdp is the first leaf bit. The two
q leaf swaps encode cd, the two r leaf swaps encode cp.
Thus there are 27 relative assignments nontrivial on each
of ab,cd,cp. None admits matching cap graphs between any two
strictly smaller caps, even allowing the eleven relaxed
candidates. This rules out overcoming the doubly active
bowtie by this smallest distinct-apex overlap in a minimal
comparison. It does not settle further overlaps, equal q=r,
or global realizability of these locally permissible assignments.

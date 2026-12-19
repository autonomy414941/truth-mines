# Recognizing stacked vertex stars from their induced dual graphs

## The one-level case

Start from K4 and expand any k=1,2,3,4 of its vertices
to a triangle with one port on each triangle vertex.
This is the link dual graph of the boundary of a tetrahedron
with k distinct original faces stacked once. Suppose it is
an induced subgraph of the facet dual of a closed combinatorial
3-manifold. Normalize one triangle to the genuine degree-three
edge link {0123,0134,0142}. The script
verify-flat-stacked-stars.mjs exhausts all possible four-set
lists by attaching each further triangle block via its marked
port: choose the single new corner on its first tetrahedron,
the pair of its degree-three edge link, its last rim vertex,
and its two additional tetrahedra in both orders. Unexpanded
nodes take only the first step. Enforce adjacency exactly.
For each k there are exactly two first-use normalized lists,
and each has a common vertex and the corresponding stacked
2-sphere as its link. It is the full link by connectedness of
the true spherical link. No homology restriction on the ambient
manifold is needed for this recognition step.

Once such a vertex star is recognized, the marked planar
dual of its spherical link identifies all corners of the
boundary by Whitney uniqueness of the sphere embedding of its
3-connected dual. Thus under the two-sided H2=0 assumption
the stacked cap with synchronized repairs removes the star of
4+2k tets in favor of at most 2k+1. This applies to the new
centers produced in the exterior of the 70-tet octahedral seed
prior to any later exterior edge saturation. On that seed the
combined checker closes using one ten-tet stacked-star
reduction, stacked degree-six reductions, degree-five prism
moves and a final four-star move.

## Nested stacking: a necessary homological filter and exact checks

For an arbitrary stacked link graph H, a comparison candidate
in an ambient mod-two homology 3-sphere must have connected
dual complement (as the known vertex star does). More
strongly, deleting any subset of H leaves a connected graph:
every surviving facet in H has one edge directly to the
connected outside. It follows that every subcomplex generated
by a subset of the H facets has zero H2. Indeed any mod-two
2-cycle is a dual cut in the ambient homology-zero manifold,
and the cut characteristic function must be constant outside
the deleted facets. Subtract that constant so that the
2-cycle is the boundary of a chain entirely in the subset.

Without this filter, nested stacking already has non-apex
four-set possibilities at k=3; they are not global
counterexamples. The exact search in
verify-nested-stacked-stars.mjs generates all stacked 2-sphere
types through k=6. Canonicalization traverses the dual from
each oriented triangular face and uses first-use vertex
names; it is invariant and complete for simplicial isomorphism.
In each dual, the true triangles give disjoint full
edge-link blocks; the other nodes are singleton blocks.
Normalize one triangle and systematically assign block tets
in an adjacent order, renaming any never-before-seen label on
first use. The four-set test enforces all graph adjacencies
and nonadjacencies. Every partial assigned tet has at least
one face not shared with another assigned tet, so the rank of
the simplicial boundary map d3 is exactly the number of tets.
Compute H2 by exact F2 elimination on the distinct primal
edges and triangles. There were 1,1,3,7,24,93 link types
through k=6; all non-apex complete possibilities had H2>0
without any budget timeout. At k=6 alone 5,584 normalized
non-apex expansions were discarded. The optional partial
H2 switches can terminate a branch early, by the subset
lemma above; that option is unnecessary for the reference run.

Thus the two-sided synchronized cap also applies to all
stacked links through sixteen star tetrahedra, not just
flat stacking. A nested ten-tet example exercises that branch
twice. The one-level auxiliary enumeration is stronger in its
small range because it requires no ambient H2 for recognition.
An arbitrary-number nested theorem is not claimed. The
closest prior result, Haase--Ziegler Proposition 1/Corollary 2
in [Examples and Counterexamples for Perles' Conjecture](https://arxiv.org/abs/math/0011170),
restricts the *ambient polytope* to a stacked one. Here the
restriction is on the link graph of a candidate region inside
an arbitrary homology 3-sphere. Doolittle's
[planar counterexample](https://arxiv.org/abs/1809.00662)
is why planarity of the candidate alone cannot replace the
stacked-link assumption.

## A concrete induction gap

Contracting a leaf triangle of the dual H would correspond
to a 3-to-2 move followed by selecting one of its two new
tetrahedra for the smaller candidate region. This works only
if the three internal ports of the leaf star all lie on the
same apex side, and if the equator permits the move. If they
mix, its interface to the remaining subcomplex is two disks
meeting in two points and has an H1 class. This class bounds
inside the leaf ball, so it must not also be killed in the
rest, otherwise the candidate has H2. The finite filter
rules out these mixed possibilities in the tested range,
but no induction yet prevents the rest of a larger candidate
from carrying that class.

At the level of a local tetrahedral gluing, merging additional
vertices and edges without identifying any further triangles
cannot decrease H2: d3 is unchanged on the existing triangle
basis, while d2 factors through the quotient of the edge
basis. This gives a possible finite-state reduction using the
three ports of each stacking-tree cut, rather than tracking
every globally recurring label, but the resulting boundary
homology states have not been closed under induction.

## Proposed finite-state closure (not yet executed)

A rooted triangular stacking tree has exactly three residual
dual ports. Normalize each port's three corner slots; ignore
additional global edge/vertex coincidences not implied by
the prescribed face gluings. Every original tet has one
unique free exterior face, so collapse each tet across that
face. The resulting 2-complex consists of its lower skeleton
and the original other triangles. Keep unused port triangles
out of the column basis, to add each exactly once at the merge
that glues it; already-glued interior triangles stay in the
basis. This avoids introducing an artificial dependence from
two copies of a glued port.

For a rooted piece, let frontier vertices be those in its
three port triangles, and frontier rows be all existing edges
between these vertices (including any chords, at most 36).
Every other edge row is private: it can never be identified
with a row from a different piece using only port gluings.
After testing for nonzero closed 2-chains, retain the subspace
W of frontier boundary vectors arising from internal
2-chains whose private boundary is zero. By absence of closed
2-chains, the boundary map on that domain is injective,
so W represents the domain with no loss of multiplicity.
At a merger of three pieces, identify frontier corners and
edge rows by the two-simplex port gluings, take the direct
sum of their W domains, and add one column for each newly
glued port. A kernel gives a nonzero actual 2-cycle. Otherwise
take the kernel of the newly private rows and project its
boundary onto the remaining frontier rows. This is exactly
the new W, by elimination of private rows first. Any further
global coincidence of edges in an actual simplicial
realization only composes d2 with a row quotient; it cannot
erase a cycle unless two distinct triangle columns also
coincide, which would violate the prescribed induced dual
adjacencies or simplicial distinctness.

For admissibility add finite metadata: the corner partition
on the frontier, the triangles on frontier labels (with their
port status), and the family of subsets of frontier labels
occurring in tetrahedra. Then internal port gluings can
reject collapsed tetra corners and extra coincident triangles,
and the tetra subsets test whether a globally surviving
corner is common. Private labels cannot be identified between
different pieces by future port gluings. At the final K4
assembly check commonality before forgetting any remaining
frontier labels. Reachable state closure over this finite
signature would prove the general statement if every
homology-admissible root state has a common apex. An
admissible non-apex state would instead give a reproducible
algebraic candidate, still requiring a genuine ambient
embedding. This is a proposed exact algorithm, not an
assertion that its closure is small or that it will be
positive. For k=7 the current explicit enumeration only
sampled a few of 434 link types, not the entire range.

## Executed frontier reduction: eight stacking operations

The detailed prototype verify-stacked-frontier-states.mjs
stores all the frontier geometry and relative boundary vectors
listed above. Gluing a trio of rooted pieces merges their three
inside ports in a triangle, leaving one outer port per piece.
There are 216 face-bijection choices. In addition to rejecting
a closed internal 2-chain, one may temporarily include the three
unused port faces and reject a dependence then, since each is
a genuine triangle in the candidate subset. At size four this
reduced the number of new detailed states from 1,709 to 647;
there were 804 distinct detailed states cumulatively and
none of the admissible rooted states with zero relative boundary
space was obtained from a nonzero child space.

There is a cheaper final test than assembling four branches
through a K4 all at once. The canonical stacked filling ball
has a dual tree, and a vertex's occurrences in this tree are
connected by the stacking construction. Re-rooting at any leaf
therefore gives one one-level triangular block, and its
complement as a rooted triangular piece. Gluing those two
pieces along all three ports recovers the whole link dual.
A link made by k>=1 stackings has a complementary piece of
rooted size k in this decomposition. The detailed two-piece
test ran through size five (5,575 distinct states, no admissible
closed root without a common corner).

### The two frontier invariants

Write A for the graph on the active vertices with all the
available edge rows. The three port triangles have linearly
independent boundaries P0,P1,P2 in Z1(A). After eliminating
private edge rows write W for the span of relative boundaries
from internal triangles, without including those ports in the
domain. In every retained state there is the identity

    W direct-sum span(P0,P1,P2) = Z1(A).             (saturation)

Also, for every admissible merge of three retained states,
W_parent=0 implies W_child=0 for all three children (no thaw).
Here is an exact test of both properties using only the
active edge graph and ordered port triangles; neither
property is assumed of a new state in advance. Under child
saturation use the full cycle-space basis Z1(A_i) instead of
tracking W_i and the three separate port vectors. Map these
through the face-induced vertex identifications into the
merged edge graph. The columns represent independent
relative chains in each child, including its ports. Three
linearly independent dependencies are forced by the three
duplicated port triangles in the direct sum. Any further
kernel gives a closed 2-chain after those duplicate triangle
columns have been accounted for: reject it. Since all
children had no closed 2-chain, no nonzero relative chain
is silently collapsed in representing the child cycle space.

The united image is exactly the space of merged boundaries
supported on the merged active edge graph, before forgetting
newly private rows. Extra private rows of a child could not
be canceled by another child, since those rows have at
least one private endpoint. Now take the cycle basis on
the new frontier graph and check that each of those vectors
lies in the united image. This tests saturation, not just its
dimension. If it passes, zero W is equivalent to cycle-space
dimension three, so the no-thaw condition tests directly.
The relaxations (not storing internal non-port triangles and
not imposing every ambient embedding condition) only admit
additional candidate states. Conversely, the required port
face identifications are mandatory in an actual realization;
any further coincidence of edge rows in the actual simplicial
complex can only add closed 2-chains, not cancel one of these
certificates. A forbidden new coincidence of triangle
columns would change the intended induced adjacency.

The optimized coarse program uses only
finite GF(2) elimination and explicit permutations. Its
optional orbit mode identifies states up to permuting the
three ports, while using every distinct port ordering when
performing a merger. Sorting the three child root sizes
(and representatives in a tie) loses no merger: permuting
children simultaneously renames their port indices and the
three parent ports. Running
STACK_COARSE_CERTIFICATE=1 node verify-stacked-frontier-coarse.mjs
through size eight checks cumulative ordered-state counts
1,4,10,22,39,195,880,2805,8510, with neither invariant
violated. The last count represents 1,522 port orbits.
The four-port geometry of the base tetrahedron is not
itself an assumption about the whole ambient sphere.

### Why these checks imply star recognition

In a final two-piece gluing, the leaf is the full star of a
degree-three edge. Its frontier graph is K4 or K5, and its
relative boundary space plus the three ports spans that
complete graph's cycle space (the four normalized one-level
states above check this directly). Therefore the complementary
piece must have W=0. Indeed any nonzero relative 2-chain of
that piece has a boundary wholly on its frontier, which
maps into the leaf's complete graph after attachment because
every one of its vertices belongs to a matched port. Its
boundary has a filling by the leaf's internal 2-faces and
the three identified ports. Adding this filling produces a
nonzero closed chain: it cannot cancel the complementary
piece's internal triangles. This contradicts connected
exterior in a homology 3-sphere.

By no thaw, every descendant of the complementary piece also
has W=0. Starting at a tetrahedron, the 216 mergers with
three zero-state K4 interfaces give only one zero-state
parent interface, again the base K4 with three ports through
its common corner. For each surviving merger the three
distinguished child corners are identified with that common
corner (checked separately in the coarse program). This
induction establishes an actual common corner throughout the
complementary piece, not just a port or homology type. Its
K4 frontier then attaches only to the homogeneous leaf
(K5 has five distinct frontier vertices, all lying on ports),
and their common port vertices agree. Hence every admissible
realization has the star apex. This upgrades the independent
size-six explicit enumeration to a size-eight recognition
certificate; the reduction script now admits these stars
with up to twenty tetrahedra, and a nested forty-tet
suspension exercises the twenty-tet star branch twice.

The state computation has not reached all-size closure. In
particular 1,007 new port orbits occurred at size eight. A
smaller attempted relaxation to just the four early
port-overlap patterns with minimal boundary edges is
not closed: it admits false transitions failing saturation
or no thaw. This confirms that active chords, or a rigorous
substitute for their constraints, cannot just be dropped.

## Why trimming to only necessary edges is not enough

An atlas of required-edge lower bounds is monotone for rejecting
a transition with too much homology: with child saturation,
every cycle of a lower edge graph already has a filling in the
actual child. Enlarging those graphs cannot remove a closed
2-chain found from this smaller set of chains. It is therefore
safe to retain only inclusion-minimal required graphs at each
ordered port partition, and to keep output lower graphs even
when the relaxation cannot prove output saturation. The
prototype optional STACK_COARSE_ATLAS mode found 4, 11, 51
antichain states after its first three rounds and was not closed.

There is a direct obstruction to proving no thaw from such lower
graphs by allowing arbitrary extra chords. The exact
verify-frontier-private-chord.mjs example fixes the homogeneous
parent ports 023,013,012, glues through 034,024,156, and has
child ports {023,034,024}, {013,034,156}, {012,024,156}.
All vertex identifications obey those actual port gluings.
With the minimum child edge sets, each child has graph-cycle
rank three and the merge has exactly the three expected
port relations. Adding just the chord 05 to the middle child
increases its cycle rank to four, keeps exactly the three
relations, and leaves the parent's frontier still K4 (5 is
private). Hence the relaxed system thaws. This is not a
reachable-state counterexample: it shows that sharpening
necessary and forbidden chord combinations, not just enlarging
a lower-bound atlas, is necessary for this proof strategy.

A useful positive simplification is available for testing
saturation under arbitrary optional edges when the lower
child edge graphs are connected. On the merged frontier,
any new permissible edge must have both endpoints in some
child's active vertex set. Replace such an edge by any path
in that child's lower graph; their difference is a cycle in
the enriched child, hence fillable under the inductive
saturation hypothesis. Check the cycle sums of these path
replacements modulo the lower merged filling space. It
suffices to choose one replacement per possible edge and
check a cycle basis of the maximal frontier graph, then
check that alternate child choices agree modulo the
filling space for every nonbridge edge. This tests all
possible optional edge sets without enumerating them.
It does not test no-thaw, since an added private chord is
invisible to every frontier cycle, as the explicit example
demonstrates. A next precise route is a symbolic closure that
keeps conditional upper as well as lower constraints on
chords (or exact edge-link states), not just an antichain
of required edges.

### Why unrestricted homology-only induction fails

The 30-tetrahedron fixture in `verify-stacked-nonorientable-chart.mjs`
has the cubic dual graph of a stacked sphere (13 triangle contractions
reduce it to K4), no common vertex, and zero mod-2 second homology.
The 27-tetrahedron rooted part has K4 frontier; the two 13-tetrahedron
children have nonzero relative frontier cycle spaces. Each such child
in this fixture already has an odd orientation holonomy, certified by
an explicit dual circuit. Thus this is a real tetrahedral chart but
**not** an induced patch in an orientable combinatorial 3-manifold.
It refutes extension of the homology-only coarse induction, not the
stacked-star recognition theorem with a manifold ambient. A valid
next compression must retain the three port orientation signs, and
may also need the planarity of partial vertex links.

### Unbounded stacked-star recognition is false, even in a 3-sphere

The certificate `verify-stacked-sphere-counterexample.py` constructs a
combinatorial 3-sphere with 85 tetrahedra and a connected induced
30-tetrahedron patch. Its complementary dual graph is connected. Every
tetrahedron of the patch has exactly one exterior neighbor, and the
induced cubic dual graph reduces to K4 by 13 elementary triangle
contractions. Hence it is the dual graph of the boundary of a stacked
3-ball. But the 30 patch tetrahedra have no common vertex. This supplies
a counterexample to the all-size stacked-star recognition conjecture
stated above, without weakening the ambient manifold hypothesis. The
finite certified range is unchanged.

Construction: a 27-tetrahedron rooted patch has three K4 ports; attach
the final three-tetrahedron leaf. Its three exceptional vertex links are
annuli, not the nonorientable links of the earlier fixture. For each
exceptional vertex, fill the two missing link disks by coning the two
boundary circuits, using fresh vertices. This gives a 55-tetrahedron
complex with 30 boundary triangles. Cone its boundary to close. The
certificate checks that every vertex link of the closed complex is a
connected triangulated 2-sphere. It checks mod-two second homology,
triviality of the fundamental group by 86 generator eliminations in the
edge-path presentation, and independently that deleting the first
facet leaves a complex that collapses to a point in 190 elementary
pairs. Together with the standard 3-dimensional Poincare/Moise
theorems (or the PL collapsible-manifold ball criterion applied after
deleting the facet), these certify the ambient 3-sphere.

This is a sharp obstruction to the proposed contraction rule, **not**
a pair of distinct manifolds with the same entire dual graph. In
particular, a local recognizer that sees only the marked induced cubic
dual and knows that its complement is connected cannot justify this
contraction. Any replacement rule must add genuinely new data from the
outside neighbors, or exhibit an isomorphism of the entire dual
graphs of two ambient triangulations.

Keeping the exterior face-corner maps fixed does not immediately turn
the example into two realizations of the same full dual graph. In the
minimal exterior vertex chart, splitting a vertex according to
connected components of its incident outside tetrahedra is mandatory.
The resulting outside boundary is a 2-sphere with 30 triangles. Its
boundary dual has three 3-cycles, whereas the induced patch dual has
seven. Additional identifications of the exterior chart preserve all
existing boundary edge adjacencies, unless they collapse a triangle or
identify two distinct interface triangles, which are not allowed in
the proposed replacement. Since both graphs would have degree three,
any valid replacement star would require these graphs to be isomorphic.
Thus a same-full-dual construction based on this patch must also change
some exterior face-corner maps.

In fact the 30 tetrahedra of the exterior's final cone suffice to force
the minimal exterior chart. If their mutual face maps are fixed, their
common apex and its whole spherical link are forced. The link is copied
without identifications: two distinct edges of that closed triangulated
surface cannot merge, since they would contribute more than two distinct
triangles to an edge, and merging vertices without merging edges would
give a disconnected vertex link in that surface.

Recover the six wedge rings in reverse attachment order. The verifier
checks that each missing ring is a cycle and each of its tetrahedra has
one prescribed neighbor in the known suffix, at that neighbor's
unique free triangle. These triangles all contain a common u, and after
taking the known suffix link of u their exposed edges form exactly the
boundary of an explicitly checked disk D. The corresponding unknown
link triangles L have a cyclic dual and have one prescribed D-boundary
edge each. Therefore D and L together form a closed pure subcomplex of
the ambient link sphere, and must exhaust that sphere by connectedness
of its facet dual. Optional additional identifications cannot merge
two edges of D: interior edges already have two incident distinct
triangles, and distinct boundary edges are prescribed to meet distinct
L triangles. If there were a vertex identification of D but no edge
identification, its image would have smaller Euler characteristic and
positive first Betti number (it is a proper subcomplex of the link
sphere). By Alexander duality its complement would be disconnected.
Yet the cyclic triangle dual of L connects all the triangles of that
complement through internal edges, a contradiction. Hence D embeds
as a disk with the specified rim.

The complementary disk L has n triangles and n boundary edges. Euler
characteristic gives exactly one interior vertex. A nonboundary
diagonal between two rim vertices would cut off a polygon without that
interior vertex. Such a triangulated polygon has an ear with two
original rim edges (at most one of its ears uses the cutting diagonal).
This contradicts every L triangle having exactly one rim edge. Hence
L is the fan from its single interior vertex. The resulting ring face
maps are forced up to the name of that new vertex. Iterate this
argument in reverse order. Any optional identifications with other
vertices of the exterior preserve the boundary-dual adjacency already
present in the minimal chart, so the 7-versus-3 obstruction still
applies. This routes any further same-full-dual attempt toward changing
the central cone's internal face maps, not merely altering its
surrounding rings.

### The full 85-vertex dual graph is rigid, even against arbitrary targets

The same witness is nevertheless reconstructed by the one-sided short-link
and all-edge taint argument from `reduction-small-links.md`. This uses
(H_2(-;\mathbb F_2)=0) for the **source sphere only**, not for its
possible target. The JavaScript marked checker reduces the dirty domain
to rank zero without any graph split or Pachner reduction. The
independent Python checker starts with dirty rank one, removes 58
modes, and reaches rank zero. Thus the example cannot be made into a
Kalai counterexample merely by choosing a different realization of
its entire dual graph, even when the target is not assumed orientable
or homology-zero. This supersedes the narrower approach via the
explicit exterior chart and homology-zero central-patch enumeration.

To reproduce both checks from the generated tetrahedron list:

```sh
python3 - <<'PY'
import runpy
s = runpy.run_path("verify-stacked-sphere-counterexample.py")
with open("/tmp/stacked-sphere-witness-tets.txt", "w") as out:
    for t in s["X"]:
        print(*t, file=out)
PY
node verify-marked-pachner-reduction.mjs /tmp/stacked-sphere-witness-tets.txt --arbitrary-target
python3 verify-taint-peel.py /tmp/stacked-sphere-witness-tets.txt
```

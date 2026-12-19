# Expanding an octahedral vertex star

An octahedral link gives a fully marked eight-port vertex star:
the two center edges in every internal ridge are both of
degree four, and their recognized pairs fix all three ridge
corners. The tetrahedral dual graph is the cube. The star
identification is valid against an arbitrary closed
combinatorial 3-manifold target: the same recognized pairs
propagate the center, the eight triangles exhaust its spherical
link, and that link has exactly six vertices.

## Two useful synchronized enlargements

If an outside tetrahedron touches two ports of the octahedral
star, it uses exactly one opposite pair of the octahedron and
one vertex from each other pair. Its two marked port triangles
determine its four vertices; it has exactly two ports. Absorb
it. The boundary changes by the diagonal flip replacing its
shared boundary edge with the opposite pair, giving the
stacked six-vertex sphere (the endpoints of the old edge now
have degree three). The resulting nine-tet patch is a ball
(the original star plus a tet along a two-face disk). Its
boundary marks agree in the comparator. The stacked cap gives
a synchronized fill of at most five tets in the two-sided
homology-zero case. On the 19-tet saturated octahedral-star
example, two such extensions (caps of size three and four),
then a four-star reduction, leave the five-tet sphere.

If degree-six vertices s,t with octahedral links are adjacent,
their shared edge tet-link is a 4-cycle L. In the link of s,
t has an opposite vertex r; in the link of t, s has an opposite
vertex q. The union of their stars is L joined with the
three-edge path r-s-t-q, or with the cycle C3 if r=q.
In the path case the boundary is the suspension of L with
apices r,q. Each star independently identifies its vertices
and internal ridges by the degree-four turns, and their shared
edge-link identifies the common four ring labels in both.
Whether r=q is graph-invariant: it is equivalent to a closed
union with no outgoing dual edges. Thus in the path case
coning the boundary to a fresh vertex gives a marked 12-to-8
reduction with no target homology assumption. A marked
isomorphism after capping extends back, since the marked ports
recover the ring and opposing apices and the original path is
ordered by its two marked stars. In the cycle case all twelve
tets already form the entire connected manifold and are
identified. The 16-tet join C4*C4 exercises the path
reduction and returns the identified C4*C3. It follows that
a smallest two-sided nontrivial marked comparison has neither
adjacent octahedral degree-six centers nor an octahedral center
with an exterior double-port tetrahedron. In particular each
edge of such a center's link has total tetrahedral degree at
least four (its exterior link path has at least two edges).

## Sharp obstruction for swallowing a full exterior edge fan

At a boundary edge uv of the octahedral star suppose the
exterior link is the path a=x_0,x_1,...,x_m=b, with all
interior path vertices outside the six octahedral vertices.
The octahedral triangles uva,uvb are its intersections with
the star. The star and all m outside uv tets form a ball;
its boundary is the octahedral sphere with uv subdivided into
this path, with 6+2m triangles. Its only internal edge
between boundary vertices is uv. Assume that every pair of
boundary vertices other than uv either is already a boundary
edge or is an exterior edge (so it is unavailable as a new
internal edge). Then the only possible all-boundary-vertex
cap tets are the original fan tets uv x_i x_{i+1}. Indeed
edge subdivision preserves flagness of the 2-sphere, so
there is no boundary four-clique, and the common boundary
neighbors of u,v induce exactly the path.

If a cap uses k>0 of these tets with r runs along the path,
they cover 2k boundary triangles. Each of the 2r exposed
uv x_i terminal faces is internal, so it requires a cap tet
with a fresh interior vertex and no boundary face, distinct
for every terminal face. Every other cap tet using an interior
vertex covers at most one boundary face. Consequently the
cap has at least 6+2m-k+2r >= 8+m tetrahedra. If k=0 it
needs at least 6+2m, again at least 8+m when m>=2. Thus
there is no shrinking cap at this enlarged boundary.

A fully finite single-fan example has 25 tetrahedra. Start
with the eight-tet star, add the two uv fan tets with u=2,
v=4 and inserted vertex 6, then cone the ten-face boundary
from 8. In that exterior cone perform the five consecutive
2-to-3 moves through faces 825,804,813,806,814. They
introduce exactly the five missing non-uv edges 01,36,
45,23,56. The script checks every move and the resulting
closed face incidence.

## Simultaneous realization for all twelve edges

The 70-tet seed in verify-octahedral-edge-fans.mjs applies
one exterior-only stellar refinement and simultaneous 2-to-3
moves at the old exterior-to-exterior faces of the 19-tet
example. All twelve fans have the required fresh interior
path vertices and length at least two. Let K be the fixed
subcomplex which is the union of the central star and the
twelve entire fans. The verifier checks that the graph of the
33 remaining tetrahedra is connected and its union reaches
all 17 used fan vertices. Paths through its tetrahedron and
ridge interiors therefore connect the exterior germs at every
pair of these vertices.

One can saturate those 17 vertices by adding each edge not
already in K as a PL arc in the common exterior component,
meeting K only at its ends, and make the arcs into
unsubdivided simplicial edges while keeping K. Here is a
relative construction to avoid relying on an unrestricted
extension theorem for arbitrary PL subcomplexes. Choose the
arcs with disjoint interiors by PL general position in the
open three-manifold, using disjoint incoming directions in
the available simplex interiors at every common end. They
may be chosen as distinct simple edge paths of a sufficiently
fine derived subdivision relative to K: away from endpoints
approximate the disjoint polygonal paths by edge paths in
their disjoint open tubes, and within each endpoint sector
start with a short radial edge. A tapered regular neighborhood
of each path is a PL ball with the two ends on its boundary,
otherwise disjoint from K and from the other balls. These
balls can be taken subcomplexes by further derived
subdivision outside K: use a thin regular neighborhood of
the truncated interior arc and the cones on disjoint end
disks in the chosen endpoint sectors. This is the relative
regular-neighborhood construction (cf. Rourke--Sanderson,
*Introduction to Piecewise-Linear Topology*, regular
neighborhood chapter; [original block-bundle
paper](https://www.maths.gla.ac.uk/~mpowell/Rourke-Sanderson-block-bundles-I.pdf)).

For endpoints x,y place an independent triangulation of each
tube as the join of the single edge xy with a triangulated
circle, a ball whose boundary contains x,y but not xy.
Take a common subdivision of the two boundary triangulations,
which have only endpoint vertices in common with K. Extend
this subdivision over the old exterior simplices by
inductively coning boundaries of changed simplices, never
subdividing K. Also extend it over the new tube
triangulation by the same process, keeping the interior
axis xy unchanged, and use this triangulation in the tube.
No two tubes share a new edge and no requested edge was in K.
This procedure preserves the underlying PL sphere and the
combinatorics of all fans (their complete original edge stars
are already in K). Saturation means that in each individual
fan patch every boundary pair not in that patch is an
exterior edge. The counting obstruction therefore holds for
all twelve full-fan enlargements at once.

The finite checker certifies the 70-tet seed, not the full
tet list constructed by these PL arc insertions. Neither
obstruction rules out a reduction of a different enlarged
patch, or supplies isomorphic dual graphs of different
spheres.

## Partial fans and several fans in the saturation model

For one edge one may also absorb a proper prefix, suffix, or
both, leaving a nonempty gap. Let k be the number of absorbed
fan tets. The boundary is obtained by k successive stackings
of the two incident triangles and has 8+2k triangles. It
retains the edge uv. Among boundary vertices its only
four-cliques are the absorbed fan tets: each new path vertex
is adjacent to u,v and its adjacent path vertices only, and
the original octahedral 1-skeleton has no four-clique.
There are no other interior edges between boundary vertices.
For any shrinking candidate, saturation means its
boundary-only tets are selected from those k. If j are
selected in r runs and delta of those runs meet a far
endpoint of the absorbed portion, then they cover
2j+delta boundary triangles and leave 2r-delta exposed
all-boundary internal triangle faces. Each such face requires
a distinct zero-port tet with an interior vertex. Since a
run reaches at most one far endpoint, delta<=r. Hence the
candidate uses at least 8+2k-j+2r-2delta >= 8+k tets.
This includes the empty selection of tets, and completes the
obstruction for every connected partial single-fan enlargement
(the whole fan is treated above).

For several full fans, verify-multiple-fan-cuts.mjs examines
all 4096 subsets in the same 70-tet seed. The saturated
example has precisely the same patches and allowed boundary
vertex pairs. All boundaries are sphere subcomplexes and
every four-clique in the allowed boundary-vertex graph is
an actual tetrahedron of the patch. Thus any cap tet on
boundary vertices belongs to this known candidate set C.
For J a selected subset of C, let B(J) count its port
triangles and I(J) count its cut faces internal to the patch.
A cap has at least
    |boundary| + |J| - B(J) + I(J)
tetrahedra: after the J tets, at most one port per new tet
with an interior vertex, and each of the I(J) all-boundary
internal triangles requires a distinct such tet with no port.
The minimum is an exact graph cut with unit cost on adjacent
candidates and linear cost 1 minus the port count plus
the number of noncandidate inside neighbors on each candidate.
The script uses integral augmenting paths. This proves
2,440 individual regions cannot shrink, including every
subset of size zero, one or two. Other masks are not classified
by that inequality alone.

There are exactly three masks of size three not excluded
by the count. Each contains 21 tets with 20 boundary faces.
A candidate shrink must therefore have 20 tets and achieve
equality in the count. There are four equality choices of
J per mask. In an equality case every remaining tet contains
one designated all-boundary triangle and one new vertex.
For these four choices the residual triangle support has
edge incidence two with spherical components. Along a residual
edge the incident remaining tets must share the same new
vertex: a path in its link must connect its two remaining
triangle ports, and there are no other remaining tets that
can meet this edge. So each component must be coned, and
two disconnected components cannot share the same new
vertex in a manifold. This lists all possible minimal port
graphs in the saturation model. For each of the three
masks, explicitly exchanging two ports of a single original
tet produces locally different port data for which no
minimal graph matches any of the four original choices.
The exact swaps are emitted by the script.

Therefore identifying the interior dual patch alone does
not synchronize its first potential multi-fan shrink.
The exchanges are checked as local port assignments, not
asserted realizable in the complete dual graph of another
sphere. The exterior triangles around each such port pair
share a new-center edge of degree three in the seed, offering
a specific larger patch or an exterior transport constraint
to test. Neither the 1,656 other masks not ruled out by the
count nor larger external regions have been exhausted.

## One step across the obstructing outer arm

For each first three-fan mask, absorb also the two exterior
tetrahedra on the degree-three edge shared by the obstructing
ports. Holding all six extra tets fixed simultaneously
leaves 27 connected exterior seed tetrahedra accessing the
previous 17 vertices and one additional old vertex w. Thus
the same relative saturation construction is available.
Each enlarged patch has 23 tetrahedra, 22 ports, and
17 candidate all-boundary tets (including the two possible
3-to-2 replacements on the completed arm). Direct subset
enumeration uses the same port/internal-face lower bound and
gets exactly 24 equality sets, all of size 22 after adding
the necessary cones, with spherical residual components.
The script checks all cap graphs on their marked ports.

The old obstructing interchange is now an interchange of the
two absorbed leaves; each leaf has two exterior ports with
independent assignment bits. Exactly one of four exchanges
permits the same cap graph in both realizations: both leaves
must reverse their two ports. If the arm equator is already
present outside, none works (all matching cases require that
triangle inside the cap). The geometric/legal witness for
the sole permitted exchange when the equator is absent in
the 70-tet seed consists of the two local 3-to-2 replacements
and coning the remaining exposed sphere. Relating those
two port reversals to actual exterior transports is a separate
issue: the three failed patterns are local obstructions,
not global marked counterexamples or a proof that the
permitted exchange always occurs.

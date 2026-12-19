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

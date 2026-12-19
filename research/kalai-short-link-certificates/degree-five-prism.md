# Intrinsic vertex-star reduction at degree five

Here degree is the number of neighboring primal vertices. A
degree-five vertex of a closed combinatorial 3-manifold has
triangular-bipyramid link and six incident tetrahedra. Their
induced dual graph is the triangular prism: two disjoint
triangles joined by a perfect matching.

Conversely, every induced prism in such a dual graph is exactly
a degree-five vertex star. Normalize one triangle to the full
degree-three edge link 0123,0134,0142 (the three-cycle lemma).
Starting from its marked matched neighbors, enumerate the other
three tetrahedra by a single vertex replacement in each,
requiring that their adjacencies form precisely the other prism
triangle and no unmatched cross edges. The two canonical
expansions verified by verify-degree-five-prism.mjs differ only
in the common endpoint 0 or 1. In either case the six tetrahedra
share that vertex and their remaining triangles give exactly the
triangular bipyramid sphere. Its link is full because its
triangle graph is connected and every ridge already has its
two link incident triangles.

Denote by u,v the bipyramid apices and abc the equator. If
abc is absent from the retained side, cap by uabc,vabc: the
three ports of each cap correspond exactly to one of the prism
triangles. If abc occurs, the three u-side ports together with
abc are a closed tetrahedral face chain and give a four-edge
cut when the ambient manifold has zero mod-two H2. Under an
identified dual graph this support is closed in the other
manifold, and the three ports mark the fourth triangle by
their mod-two boundary: it is exactly that star's equator.
In the two-sided homology-zero case detection is reversible,
so the selected cap type agrees for any comparison.

In the present-equator branch the cap uses uvab, uvbc, uvca.
The edge uv is absent from the retained side by separation:
the inherited four-cut, restricted to the retained side, has
only the triangle abc left and puts the two boundary
hemispheres on opposite sides. The two endpoint labels u,v
cannot be joined by an exterior edge without crossing that
disk. This also proves the present-equator case one-sidedly
when the source has H2 zero; the four-cut transfers to an
arbitrary closed target, irrespective of its homology. The
two ports of each cap tetrahedron in the three-tet fill are
the pair of matched prism vertices. Thus the marked reduced
graphs agree in either cap branch without any previous corner
identification.

The reduced graph marks every individual port: a cap and
an exterior tet cannot share two different faces, as they
would coincide. A marked simplicial isomorphism of the
reduced pair therefore gives the same boundary identification
and extends by coning the six marked triangles to the restored
vertex. In particular a smallest nonidentity marked comparison
of closed homology 3-spheres has no degree-five vertex (nor
degree four by the tetrahedral star reduction).

## The degree-six boundary

A stacked six-vertex link has maximum vertex degree five,
so at every internal star ridge the two edges from the
center give short rigid turns. The associated eight-port
boundary is fully marked, and the stacked-ball cap uses
at most five tets. This reduces a degree-six vertex with
stacked link in the two-sided case. For an octahedral link
the cube dual graph has true four-cycle turns, again fixing
every internal ridge and the boundary.

Unlike the stacked case, an octahedral star need not admit
a shrinking cap. To see this take two cones on the octahedral
sphere, with apices s,w and opposite boundary pairs ab,cd,pq.
In the w cone perform 2-to-3 moves at wcp, waq, wbd, adding
the edges ab, cd, pq respectively. The moves use six
different old tetrahedra and create distinct previously
absent edges, so they are legitimate. This is a 19-tet
3-sphere while the eight-tet star of s is unchanged.
Every four-element subset of the six boundary vertices
contains an opposite pair, all three of which are now
exterior edges. Thus no cap tet can consist entirely of
boundary vertices, since its edge would collide with
the retained side outside the boundary. A cap tet having
an interior vertex contains at most one boundary triangle,
so covering the eight port triangles needs at least eight
tets, even allowing fresh vertices. Any reduction here
must enlarge the patch beyond this one star.

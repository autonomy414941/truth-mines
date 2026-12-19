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

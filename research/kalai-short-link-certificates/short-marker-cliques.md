# Four-edge marker cliques and their limit

For known full edge links, form the contact relation that two
edges meet at a vertex in a common tetrahedron. The two
corresponding edges of any comparator are distinct (a whole
true edge link identifies its edge uniquely), and have the
same contact where co-occurring. Four pairwise contacting
edges must therefore share a common vertex in the comparator:
the only pairwise intersecting family of simple edges without
a common endpoint consists of the three edges of a triangle.
This identifies one marker across all their intersection
slots; overlapping cliques with two known common edges also
share the marker.

For edges of degree at most five this gives no extra marker
over local short-turn propagation. In the old vertex's
spherical link, the four other endpoints form a K4 whose
four complementary triangular regions are disks. A disk that
is not a single face gives each of its three corners at least
one interior neighbor. If three such disks were nontrivial,
their common K4 corner would have at least six neighbors,
contradicting degree at most five of its radial edge.

If at most one disk is nontrivial, each K4 edge is incident
to an unmodified triangular face, and known radial pairs
propagate the marker over the two or three neighboring
unmodified faces and across each marked ridge. If exactly
two disks are nontrivial, their common edge has endpoints
with exactly one interior neighbor in each disk. The
triangle on that edge forces the two unique neighbors to be
the same. Each disk is then a three-face cone: both endpoint
stars force all three cone triangles, and those already form
the disk on the indicated boundary. Its cone vertex has
link degree three and is another short radial edge. Local
propagation through it reaches the last shared K4 edge.
Thus all clique slots already agree by the old rules.

The 140-tet example in verify-short-marker-cliques.mjs
shows that the argument genuinely changes with recognized
six-links: with four degree-six radial pairs supplied, a
K4 joins marker slots that cannot be joined by the local rules
using those pairs alone. The current budgeted annular-star
recognizer does not certify those four pairs within its
specified budget, so the numerical separation is conditional
on those links being known. The six-port solver now also uses
induced K4 intersections, connected-hole reachability, and the
exact no-three-consecutive boundary-side word for annuli.
An induced K4 is a degree-four vertex star; any other genuine
star, including an annular impostor's candidate apex star,
meets it in zero or three tetrahedra.

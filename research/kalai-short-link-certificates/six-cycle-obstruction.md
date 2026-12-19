# Six-cycles: exact local types and failure of fixed-radius recognition

For each induced hexagon in the facet-ridge graph, read off six
distinct four-sets cyclically with adjacent overlap 3 and nonadjacent
overlap at most 2. The script verify-six-cycle-shapes.mjs enumerates
these after canonical renaming of new labels, starting with 0,1,2,3.
These are labeled expansions, not counts of isomorphism classes.

* 12 expansions have a common pair, and are the full link of this
  edge (both dual-cycle neighbors through the pair are present).
* 24 have no common vertex. Their complements in the six used
  vertices are the edges of a hexagon. The union of their six tets
  has f-vector (6,15,18,6). Its first F2 homology is zero: the only
  missing triangles are the two alternating triples, and each of
  their boundaries fills with the three triangles through any
  vertex of the opposite triple. Its third homology is zero
  (every tet has boundary triangles unique to it), hence beta2=2.
  Alexander duality in a homology 3-sphere gives exactly three
  complement components. Those complement components correspond to
  components of the surviving facet-ridge graph: by a small generic
  perturbation a path in the open complement crosses only ridge
  interiors. True edge stars are balls with connected complement.
* 360 have exactly one common vertex. In its link the six
  triangles give a compact connected surface: the script checks
  every link of a vertex is a path and each edge is used at most
  twice. It has 6 vertices, 12 edges, 6 faces. Its boundary is one
  hexagon in 192 expansions and two triangles in 168. The former
  is a Moebius band, impossible in the vertex link S2. The latter
  is an annulus. Each of its two complementary disks in the full
  link has either one triangle or at least three. A single-triangle
  cap makes an outside tet adjacent to three cycle tets, because
  the three boundary edges of either cap belong to three distinct
  cycle triangles. A true edge-link hexagon has no such outsider:
  any outside tet adjacent to a cycle tet contains exactly one
  endpoint of the fixed edge and two adjacent cycle vertices; its
  other vertices allow at most two such adjacent pairs.

## Fixed-radius obstruction

For a true cycle choose the link of any edge in the C4 factor of
the join C6 * C4. For a false cycle choose the six successive
triangles {i,i+1,i+2} modulo 6, cap the resulting annulus by a
fresh coning vertex on each alternating boundary triangle, and
suspend the resulting 2-sphere. The false hexagon consists of the
six annular triangles joined to one suspension apex. In each
example the twelve cycle-to-exterior graph edges meet twelve
distinct outside tetrahedra.

Keep the six distinguished tetrahedra fixed, and iterate stellar
subdivision of all other tetrahedra, using a distinct new vertex
for each subdivision. An original outside tetrahedron becomes
a block with four distinct boundary ports. At depth d>=1, the
internal distance between any two of its ports is at least
2^d-1. At d=1 the four port tetrahedra form K4. In the induction,
a path from one boundary port to another must leave its first
depth-(d-1) subblock through a different port, and enter its final
subblock through a port different from the target. Even a path
that revisits subblocks pays both internal distances and at least
one crossing. Port symmetries of a tetrahedron induce graph
automorphisms of every refined block.

For any prescribed radius, increase d until reaching another
port would exceed that radius. The rooted neighborhoods of the
marked cycles in the two dual graphs are isomorphic: there is the
same hexagonal core with two disjoint identical single-port block
neighborhoods at each vertex. The distinguished six simplices and
their common vertex sets do not change; their truth values differ.
Thus no fixed-radius bare dual graph test recognizes all true
six-links. This does not rule out unbounded reduction (the K4
subdivisions are deliberately removable), and is not a pair of
isomorphic full dual graphs. The implementation checks the
24-tet false example and the first four refinement depths.

A global test can use vertex-star candidates: a false six-cycle
must lie as a nonfacial induced cycle in a cubic, planar,
3-connected induced star graph with connected complement. Such a
candidate is not automatically an actual star. An actionable next
test is to rule out all nonfacial candidate stars for a particular
six-cycle, using the existing corner constraints in addition to
these graph conditions, rather than increasing the local radius.

The optional six-port checker implements a necessary combinatorial
relaxation of this global test. The two triangular holes of a false
annulus select exactly three ports apiece, one port on each cycle
tet. Their interior dual graphs are connected. Every off-cycle
tet in either hole has exactly three dual neighbors among that
hole and the marked cycle, and none in the other hole. Enumerating
the six binary port choices and the hole partition and propagating these finite constraints
can prove the absence of every hole assignment; no planarity or
sufficiency is assumed. For a known true six-link in a two-sided
homology-zero comparison the zero-apex type is already excluded
by its known connected complement, so a certified negative freezes
the edge pair. A positive answer or a budget timeout freezes
nothing. The 24-tet true/false examples give respectively no
candidate and a candidate. On the 57-tet prime example, all four
degree-six edges are certified in a 700-node budget, but the global
reconstruction already closed without them. The 112- and 240-tet
examples contain no degree-six edges; the latter obstruction to
standalone peeling is unchanged.

The six-cycle classification does not generalize by replacing
six by seven. In normalized seven-cycle 4-set enumeration, the
zero-common-vertex candidates include 360 expansions whose union
has beta2=0 (336 with 20 edges and 24 with 21 edges on seven
vertices); these are not ruled out by this complement criterion
or the elementary vertex-link graph planarity test. No realization
or classification is claimed for those candidates here.

## Degrees seven and up: connected-complement zero-apex obstruction

For every k>=7 take the boundary of the cyclic four-dimensional
polytope on k moment-curve vertices. Its facets are the unions
of two disjoint cyclic consecutive pairs. This description follows
directly by evaluating the supporting hyperplane's polynomial of
degree four along the moment curve: the four roots must leave
all unused parameter values in intervals of the same sign.
The k facets of four cyclic consecutive vertices form a chordless
k-cycle and have no common vertex.

The dual complement is connected. Write exterior facets as
ordered pairs (i,j) of cyclic edge-starts with
3 <= (j-i mod k) <= k-3, forgetting the order afterward. Moving
either start by one while retaining this gap changes only one
vertex of the facet, hence is a dual adjacency. Every pair can
reach gap 3 by decreasing the second start, and gap-3 pairs
can rotate one step by first moving the second and then the first
start forward. This uses gap 4, permitted for k>=7.

The first stellar subdivision of every outside tetrahedron assigns
distinct port facets even when several cycle-to-exterior edges
formerly landed at the same tetrahedron. Subsequent outside-only
stellar refinements give identical prescribed-radius neighborhoods
to a genuine k-link in C_k * C4, as in the six-cycle argument.
Thus even the added global requirement of connected dual
complement does not rescue fixed-radius recognition of any
degree k>=6. For k>=7 it cannot justify reducing all possible
false cycles to a common-vertex star at all. This does not rule out
more powerful global cut or transport conditions.

## Eliminate nontrivial four-cuts without losing the obstruction

The same fixed-radius obstruction exists among prime dual graphs
(no nontrivial four-edge cut). The initial examples are prime.
For the joins this follows from the absence of missing tetrahedra:
the join of two cycles of length at least four is flag, and in a
suspension of a two-sphere a missing tetrahedron could neither
contain an apex (its opposite face would already give a tet) nor
lie in the two-sphere (a tetrahedral boundary would constitute
the entire two-sphere). For the cyclic four-polytope, a triple
is a face iff it contains a consecutive pair. A four-set with
all triples faces therefore has independence number at most two
in the cyclic adjacency graph. Its induced graph is a union of
paths, necessarily a four-path or two disjoint edges. It is a
facet, so there is no missing tetrahedron.

Apply depth d outside-only stellar subdivision as above. On the
last level, flip every old triangular face between two exterior
facets, i.e. every face from before this last subdivision that
does not meet the core via a ridge. Its two incident new tets use
the distinct latest stellar centers c_i,c_j of the last-level
parents; their joining edge is absent before flipping that face.
Two such flips use disjoint tets (a last-level outside tet has
only one face without its center), and the old parent tets share
at most one face. Thus all flips are legal, preserve the marked
hexagon or longer cycle, and create no duplicate new edges.

Any all-old missing tetrahedron from earlier stellar refinement
is an exterior deleted ancestor; stellar subdivision introduces
no other missing tetrahedra. It has an old face not abutting the
core (an original exterior facet has an exterior neighbor, and
a descendant can touch the core only along inherited original
port faces). That face is flipped and gone. No all-old triangles
are added. With one last-level center, a candidate missing
tetrahedron uses three vertices of its parent, since all
old-neighbor edges of the center still lead only into that
parent. The opposite all-old triangle must be an unflipped
protected port, and gives an actual tetrahedron with the center.
With two last-level centers the centers must be those of a flipped
pair, and their two remaining covertices must belong to the old
interface, giving one of the three actual new tetrahedra.
There is no triangle of three centers. Thus the result has
no missing tetrahedron, equivalently no nontrivial four-edge cut.

Before flipping, sufficiently large neighborhoods of the outside
ports are identical not just as graphs, but as tetrahedron
patches, independently relabelled per original outside block.
They identify the protected port face and the latest stellar
centers. The simultaneous flip is local: a new tetrahedron is
supported on two neighboring preflip tetrahedra, and an adjacency
of two different replacement patches crosses an old patch-boundary
face. A radius-r path after flipping therefore visits preflip
supports at distance at most 2r+2 from the relevant port. Take
d large enough that preflip port neighborhoods of that radius
are disjoint, lie within original outside blocks, and retain
their core attachment labels. Their identifications induce the
required bare dual graph isomorphism on the flipped
radius-r neighborhoods. The proof does not claim that the
new examples resist six-edge or larger cap reductions.

## Hexagonal examples also survive all reducing six-cuts

For the two displayed hexagonal cores, both starting triangulations
are prime, every exterior tet touches at most one core tet, and
the only triangular bipyramid boundaries supported on the core
triangles already have a two- or three-tet filling in the core.
The last finite statement is checked directly (six boundaries
per core). After the final outside refinement and simultaneous
flips, every bipyramid again has a two- or three-tet filling on
one side. Here is the argument by the number of newest centers
among its five vertices.

* Zero: all its boundary triangles are old, so are core triangles.
* One center on the equator: the four other vertices belong to
  its old parent. The two all-old boundary triangles would both
  have to be core faces of this parent, impossible. A descendant
  cannot acquire new core port faces.
* One center at an apex: write abc for the equator and w for the
  other apex. The three old faces wab,wbc,wca are core faces.
  In particular a,b,c are original vertices. They lie in the
  original ancestor of the center's parent, so abc was a face in
  the original triangulation. Primal primeness now makes wabc
  an original tetrahedron, and it must be in the core because
  otherwise it touches the core along all three side faces.
  Thus abc is a protected face, and the tet of abc with the
  center is present; these are a two-tet filling.
* Two centers at the two apices: each old parent contains abc,
  so it is their exterior interface. The three tets introduced
  by flipping it constitute a filling.
* Two centers with one apex and one equatorial, or both
  equatorial: both tets of the two-tet cap are present. In the
  first case the tet with both centers uses an edge of their
  flipped interface, and the other is a surviving port tet
  from the all-old side face. In the second case all three old
  vertices lie in both parents, hence form the flipped
  interface; the two desired tets use its two appropriate edges.
* Three centers must include both apices and one equatorial
  vertex, since there is no triangle of three centers. Each
  apex center with the equatorial center occurs on their
  flipped interface, which contains the other two equatorial
  vertices. This gives both tets of the two-tet cap. More than
  three centers would force a center-only triangle.

A six-edge bond is a triangular bipyramid boundary (the small-cut
lemma in reduction-small-links.md). The fills above have exactly
its six boundary triangles and connected dual interiors, and so
constitute one full side of the bond. Consequently no ordinary
4-cut or six-cut with both sides of size at least four reduces
these examples. Fixed-radius ambiguity therefore persists even
in this reduction-normal class. This still does not show that
their full graphs are isomorphic or rule out larger cuts.

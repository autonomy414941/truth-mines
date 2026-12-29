# Marked reconstruction for bipartite four- and six-link 3-manifolds

[Solution.lean](Solution.lean) proves the claim in [Statement.lean](Statement.lean): let $S$
be a finite closed connected genuine combinatorial 3-manifold in which every edge belongs to
four or six tetrahedra and the facet-ridge graph is bipartite. Given any finite closed connected
genuine combinatorial 3-manifold $K$, every specified isomorphism from the facet-ridge graph of
$S$ to that of $K$ is induced by exactly one simplicial isomorphism $S \to K$.
There is no edge-degree, bipartiteness, shellability, orientability, or homology assumption on
the comparator.

The Lean model lists distinct tetrahedra on a finite set of used labels and takes their
downward closure. Every ridge is in two tetrahedra; edge and vertex stars have connected
facet duals, and each vertex link has Euler characteristic two. In the usual topological
interpretation the link conditions make each vertex link a connected closed triangulated
surface, and Euler characteristic two makes it a sphere. The reconstruction proof itself uses
the combinatorial properties in the record, not any topological classification as an axiom.
The marked conclusion is a unique vertex equivalence mapping every tetrahedron to its
prescribed target.

## Proof

For a source edge, call the intersection of the images of its incident tetrahedra its
*carrier*. A source edge link maps to a chordless cycle. The carrier has at most two
vertices; if it has two, the marked cycle exhausts the target edge link
([MarkedCycles.lean](MarkedCycles.lean), [EndpointPropagation.lean](EndpointPropagation.lean)).
A marked four-link edge always has a two-vertex carrier. If all edges are so recovered, the canonical
corner maps agree across ridges and yield the unique marked lift
([EdgeTransport.lean](EdgeTransport.lean), [CornerGluing.lean](CornerGluing.lean)).

* **No empty carrier.** After erasing its carrier label, a one-carrier hexagon has four
  possible local band types. Two violate cut parity, and a third has three off-band
  attachments of mixed bipartition class, contrary to the signed degree sum in a cubic
  bipartite graph. The remaining band changes its edge image at every ridge
  ([MarkedCarrierOne.lean](MarkedCarrierOne.lean)). The local corner permutations then
  force any remaining one-carrier pattern to propagate a fixed corner through a whole
  source vertex star. This maps the star onto the corresponding target star. Its source
  facial hexagon has connected complement, but the regular nonfacial target band has
  disconnected complement, a contradiction ([NoZeroCase.lean](NoZeroCase.lean)).
* **An empty carrier.** A carrier-free hexagon rolls through four consecutive labels out
  of six. The exposed faces split into three tetrahedral boundaries on the three sets
  obtained by omitting opposite pairs of labels. A cycle with a carrier crosses each
  tetrahedral boundary evenly: in the vertex link a primal even subgraph defines a dual
  cut, using complementary primal and dual trees
  ([VertexCutParity.lean](VertexCutParity.lean)). Applying parity to actual opposite
  and radial source edge links forces every tetrahedron to split two-plus-two. Each
  shared face then transposes its two majority corners; the same-group edges all recover
  ([ZeroTiles.lean](ZeroTiles.lean), [MajorityTransport.lean](MajorityTransport.lean)).
  Bipartition bits assign two consistent ordered endpoints to each recovered edge.
  At a source vertex, the images of the three same-group edges incident around an
  opposite-group neighbor form a set determined by either common ridge. Those image
  sets therefore agree throughout the vertex star
  ([BlueRings.lean](BlueRings.lean), [BlueImages.lean](BlueImages.lean),
  [BlueConnected.lean](BlueConnected.lean)). There are exactly six degree-four edges at
  that vertex, by Euler's formula in its link. They all recover and have distinct target
  edge images, contradicting the bound of three.

## Scope and comparison

The statement addresses the marked reconstruction question of Blind–Mani and Kalai,
as formulated in [Ceballos–Doolittle, Conjecture 1.2](https://doi.org/10.1007/s00454-025-00733-6).
Ceballos–Doolittle treat spherical subword complexes; [Yang](https://arxiv.org/abs/2401.04220)
treats shellable spheres by good orientations and k-systems. The source class here is
specified by link lengths and bipartiteness, not shellability. On a combinatorial 3-sphere
with all link lengths four or six, corner colors propagate without holonomy: around a
primal edge the color return permutation is trivial when its degree is even, and the
dual 2-skeleton is simply connected. Orienting the sphere and ordering the four colors
then gives the required bipartition. This explains the sphere application of the
combinatorial theorem; the unrestricted Kalai conjecture is not claimed.

The source class also contains nonspheres, relevant to Ceballos–Doolittle's Question 7.2.
For an explicit family, subdivide each unit cube in $\mathbb R^3$ into the six tetrahedra
given by the six orders of the three coordinate steps from its lower to its upper corner.
Take the periodic quotient by any three even coordinate periods at least four. This
is a genuine triangulation of the 3-torus: simplices sharing a quotient vertex can be
lifted to that vertex, and their other lifts there are unique because their coordinate
offsets are in $\{-1,0,1\}$. For an edge whose step set has size $k$, any incident
tetrahedron has a prefix consisting of some subset of the remaining steps, then the
$k$ steps of the edge, then the rest. Summing the permutations gives $k!(4-k)!$
incident tetrahedra, hence degrees $6,4,6$ for $k=1,2,3$. The parity of the cube
anchor coordinate sum plus the permutation parity is a coloring of the dual: inside
a cube the order changes by an adjacent transposition, while across cube faces the
anchor parity changes and the order changes by an even cyclic shift. This example
and the sphere specialization explain the scope; the Lean headline is the
$4/6$-link bipartite marked theorem, not a classification of manifolds with
reconstructible triangulations.

With longer edge links, an empty carrier need not have the rolling six-label form,
and a one-carrier edge need not change its image at every successive ridge. Neither
issue is decided here.

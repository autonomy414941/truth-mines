# Short edge-link transport: standalone instance certificate

Run `node verify.mjs hachimori-certificate.json`. The expected output reports
1,928 facets, 3,856 ridges and 381 reconstructed vertices. The input is the
dual graph of [Hachimori's published nonshellable 3-sphere](https://infoshako.sk.tsukuba.ac.jp/~hachi/math/library/nc_sphere_eng.html)
(the linked facet data are used only to form the graph). The auxiliary corner
order is arbitrary; reference transports are checked to give a coherent
orientation before relative permutation parities are used. No input identifies
corners as equal vertices except through subsequently verified inferences.

The checker independently enumerates induced cycles of lengths 3 through 5.
Among tetrahedra with spherical vertex links these cycles are genuine edge
links. For a pentagon, each exchange introduces one vertex, so there are at
most five nonconstant vertices. An empty common intersection would force all
five to occur in four of the five facets (creating chords). A one-vertex
intersection would make the complements of the varying triples into a
pentagon on five vertices, which forces a complete graph on five vertices in
the common vertex link, impossible by planarity. Three common vertices are
forbidden by thinness. The remaining shared edge determines the cycle.
Triangles and induced squares follow by the same short exchanges and thinness.
A turn along such a cycle identifies the corner omitted from the shared
triangle's primal edge. The initial and branch verifiers use graph adjacency
and connectivity, not the original facet labels or a shelling.

Local exclusions replay forbidden corner identifications. Branches replay
angular or orientability conflicts and exhaust the candidate lists; no
conclusion about nonorientable competitors is implied by this benchmark.
In a closed combinatorial 3-manifold all facets at a vertex are ridge-connected
through that vertex, so the complete transport data recover its complex.

This is an author-produced machine replay with a separate implementation,
not independent peer review or a general solution of Kalai's conjecture.
It is preserved as research backup, not submitted for upstream review.

## Pair consistency alternative

Run `node verify-pairs.mjs hachimori-certificate.json` for the same instance
without branch enumeration or orientability. The checker repeats the
graph-only initial phase. Then it records incompatible pairs of choices
for two shared triangles: adding their two transports to current forced
identifications must not join a forbidden corner pair. A choice is impossible
if it has no remaining compatible choice at the other face. Singleton
choices are added to the forced identifications and incompatibilities are
recomputed. In this instance the remaining 407 faces are resolved in two
passes (366 and 41); 8,020 one-face or two-face tests occur in total.
The variable lists and initial corner quotient are checked against the graph;
the branch traces in the certificate are ignored. This replay applies to
arbitrary closed combinatorial 3-manifold competitors of this specific
sphere, including nonorientable ones: the short edge-link argument uses
spherical vertex links, and pair consistency uses no orientation data.
For arbitrary inputs propagation can stop without resolving the instance.

## Individual vertex-star consistency

Run `node verify-stars.mjs hachimori-certificate.json [nc_sphere.dat]`.
This replays the same graph-only short-cycle and unit exclusions,
but then starts at the original 407 residual faces. It does not use
orientation, the proposed global branch traces, the partner degree
results, or two-face exclusions.

Each vertex of any competitor determines a set of forced corner
classes: membership means the corresponding facet corner carries
that competitor vertex. Such a set lies inside one connected
component of the union of all possible corner identifications.
Indeed the ridge link of a vertex is connected, and all mandatory
identifications already lie in a forced class. Components with no
residual face cannot create a nonidentity transport. At any
candidate face, the local membership on its two ridges must
either be empty on both, or choose exactly one related corner on
each side for some still-allowed transport. The checker allows
these local options independently per face, hence overcounts
actual vertex stars. It also excludes simultaneously selected
corner classes in each verified forbidden pair. Fixed-face
constraints are automatic since their corners were joined in the
forced quotient. The Boolean enumeration considers both values
when propagation does not fix a class; propagations only use
constraints for the candidate vertex, not guesses about other
vertices.

If a competitor's transport differs from the reference at an
edge of the dual graph, a moved corner of that ridge belongs to
an admissible membership set with different reference indices on
the two sides. In this instance the finite search has 12,426
nodes and 3,703 nonempty memberships, none with different
indices. So no transport changes in a competitor. This is a new
verification route for the same sphere, not a new instance or a
general proof. The optional datum can be obtained as `nc_sphere.dat`
from Hachimori's original page linked at the top; supplying it
verifies the reference labeling separately. Both replay modes
were run by the author, including comparison with the published
1,928 tetrahedra. As with pair consistency, applicability includes
nonorientable closed combinatorial 3-manifold competitors.

To generate verifier input independently of the original branch proof, run
`node make-star-certificate.mjs facets.dat instance.json` and then
`node verify-stars.mjs instance.json facets.dat`. The input text has one
numeric four-vertex facet per line. The generator forms the graph, corner
names, short cycles, and one-face contradiction records; all its outputs
used in the uniqueness check are replayed. It does not assert that an
arbitrary input list is a sphere. On Hachimori's original data the regenerated
certificate again has 407 residual faces and 3,703 memberships with no
changes. The search uses 24,742 nodes with this corner ordering. As an
additional check, the 125 facets of the non-locally-constructible
[Benedetti–Lutz sphere, Table 11](https://arxiv.org/abs/1303.2070) give 88
short cycles and 172 unit exclusions; they already resolve every transport.
Both reference comparisons matched all source facets.

The verifier also checks additional properties of any membership that
could move a corner. A real vertex star induces a connected cubic
graph, the dual of the triangulated vertex-link sphere, which is
3-connected. The complement in the full dual graph is connected:
removing the interior of the vertex's closed star (an embedded
3-ball) from the connected 3-manifold leaves a connected triangulated
3-manifold with sphere boundary. These are necessary tests and
reject only candidate memberships, not facet graph isomorphisms.
Use `--local-only` to omit these filters or `--report` to display
a failure to prove uniqueness without a nonzero exit.

For example, run the following from this directory:

```sh
node make-pachner-benchmark.mjs 117 44 2600 facets.dat
node make-star-certificate.mjs facets.dat instance.json
node verify-stars.mjs instance.json facets.dat
```

The start is the boundary of a 4-simplex. The generator performs
only legal 1–4, 2–3, and 3–2 bistellar moves and returns the
largest reached sphere (tie-broken by fewer short edge links).
The 44-vertex instance has 507 facets and 552 unresolved ridges
after the initial unit stage. The 960 candidate memberships
include 20 permitting a local change: 19 are disconnected
internally and one has disconnected complement. All are rejected
by the vertex-star rules, without enumerating global transports.
The author replayed the whole instance from the given seed;
failure on another input would not constitute a nonunique sphere.

## Two families with directly sufficient short links

A general sufficient condition is that in one given closed
combinatorial 3-manifold every ridge contains at least two edges with
link length at most five. Such cycles are induced in the facet graph
and are genuine edge links in any closed combinatorial 3-manifold
competitor. At each shared triangle their distinct turns fix two
different corner correspondences; the last correspondence is forced.
This is enough on its own, without the candidate star search.

The previously unfinished antipodal 600-cell quotient is covered.
`make-rp3-600-cell.mjs` enumerates the standard 120 exact coordinates
in the ring of the golden ratio, their 600 tetrahedra, and verifies
strict supporting hyperplanes by exact inequalities. The facet list
is closed along ridges, hence is the entire boundary of the convex
hull. The antipodal quotient identifies the 600 facets in pairs.
Around any vertex no two star neighbors are antipodal (their inner
product with the central vertex is the same positive number),
and every quotient facet over that vertex has a unique lift
containing it, so the quotient is simplicial with spherical links.
It has 60 vertices, 300 tetrahedra, and 360 edge links, all
pentagons. The independent graph-input replay resolves everything
from those 360 short cycles, with no unit or star tests.

The same criterion gives an infinite family of periodic A15
quotients, not just automorphism counts of particular quotients.
`make-a15-torus.mjs` independently certifies the primitive periodic
template of 46 tetrahedra via exact strict empty circumspheres.
Integer coordinates scale the period cell to side four. All
examined centers are between -4 and 8 in each coordinate and
radii at most 4, so no lattice offset outside the checked box
can be inside or on one of those spheres. Strict empty spheres
give Delaunay cells with disjoint interiors (equivalently,
supporting hyperplanes for the paraboloid lifting). Their
volume sum in a period cell is its total volume, so their
periodic locally finite union fills space. There are 54 edge
orbits, six of degree six; each of the 92 triangle orbits
contains either zero (56) or one (36) degree-six edge. In
each lifted closed vertex star the offsets of a fixed vertex
type have coordinate-wise spread at most one. Thus quotienting
by a translation sublattice with no nonzero vector of sup norm
at most one is locally injective on stars; all edge links and
the triangle count condition survive. In particular every
rectangular period with its three coordinates at least two
gives a closed 3-torus whose graph has no other closed
combinatorial 3-manifold reconstruction. The smallest such
rectangular example has 64 vertices and 368 tetrahedra, and
the independent graph replay fixes all transports from 384
short links.

Example commands (temporary paths may be supplied instead):

```sh
node make-rp3-600-cell.mjs rp.dat
node make-star-certificate.mjs rp.dat rp.json
node verify-stars.mjs rp.json rp.dat

node make-a15-torus.mjs 2 2 2 torus.dat
node make-star-certificate.mjs torus.dat torus.json
node verify-stars.mjs torus.json torus.dat
```

These are exact author-produced checks of a sufficient condition,
not proof that all simplicial spheres satisfy it.

## Perles pieces and conditional angular tests

The optional `--peripheral` filter uses a candidate star hypothetically:
if the candidate were a genuine vertex star, each induced
nonseparating cycle of its own 3-connected planar link-dual
would be facial and would give the second corner constraint
along that cycle. It enumerates such cycles up to length ten
and rejects the candidate only if their required transports
conflict with a local option or a forbidden corner pair.
The length limit only forgoes additional rejections.
Separately, [Doolittle's Section 3](https://arxiv.org/abs/1809.00662)
supplies a genuine counterexample to recognizing stars by
planarity, connectivity and complement alone. His 26-facet
Perles piece has 15 peripheral cycles (two through each edge)
but fails the ambient short-link condition. For instance the
ambient induced square ABDE–ADEH–DEGH–BDEG would contain the
candidate star's labeled corner at BDEG (both turns use other
corners), yet ADEH is outside that candidate. This checked
obstruction uses the ambient graph, not planarity of the
candidate alone.

### Mutual support of candidate stars

The optional `--mutual` filter asks that each sampled peripheral
cycle C of a candidate S have a companion candidate T: their
intersection is exactly C and their selected corners are different
there, and C is peripheral in T as well. If S is a real vertex
star, its peripheral cycle is the link of the primal edge joining
the vertex of S to a second vertex. The true star of that second
vertex is just such a T, by the spherical links at both ends.
Thus unsupported candidates can be discarded repeatedly. The
enumeration includes all moving candidates passing its local
and topological tests, and adds all vertices of the proposed
reference as candidates. Any genuine nonmoving candidate must
be one of the latter: connectedness makes the reference label
constant on its tetrahedra and each ridge containing that label
forces inclusion of the next tetrahedron. Keeping extra reference
candidates would only weaken the test. Not listing cycles longer
than ten likewise only weakens the test.

A separate replay isolates the Doolittle test without requiring the
known short links or any unit exclusion:

```sh
node verify-doolittle-star.mjs doolittle.dat
node make-star-certificate.mjs doolittle.dat trial.json --short-max=2 --unit-limit=0
node verify-stars.mjs trial.json doolittle.dat --peripheral --mutual
```

There are 76 initial residual ridges and 28 nonempty membership
candidates. Eleven moving ones have disconnected complements.
The last moving candidate is not eliminated by its own angular
conditions, but has no mutually supported companion for one of
its peripheral cycles and is removed. The direct coordinate test
also witnesses the separate ambient short-cycle obstruction.
Neither the modular test nor its use on this known example
establishes completeness of support propagation on arbitrary graphs.

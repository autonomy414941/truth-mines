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

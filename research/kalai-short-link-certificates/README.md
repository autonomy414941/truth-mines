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

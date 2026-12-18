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

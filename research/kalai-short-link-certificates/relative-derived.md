# Relative derived subdivisions with protected matchings

Let K be a closed connected combinatorial 3-manifold with H_2(K; F_2)=0. Let P be a set of edges meeting each tetrahedron in a matching. Subdivide all tetrahedra, then all triangles, then all edges outside P, by stellar subdivision in the indicated decreasing dimension. The resulting K_P is uniquely determined among closed connected combinatorial 3-manifolds by its facet-ridge dual graph.

A tetrahedron of K_P is of the form [u,e,f,t] for an endpoint u of an unprotected original edge e in face f of tetrahedron t, or [u,v,f,t] for a protected edge uv in f in t. Letters e,f,t denote new centers. Direct enumeration yields degree (number of tetrahedra on the indicated edge):

| Edge | Degree |
|---|---:|
| u-e for original e not protected | 2 deg_K(e) |
| protected u-v | 2 deg_K(uv) |
| u-t | 6 |
| u-f | 4 |
| e-f | 4 |
| e-t | 4 |
| f-t | 6 - number of protected edges in f |

For the two original-edge rows, each original tetrahedron on that edge supplies two containing faces. For u-t there are three faces of t containing u, each with two edges incident to u, and protection leaves one contribution per such edge. For u-f there are two containing original tetrahedra and two original edges through u in f. For e-f the two containing original tetrahedra each allow two endpoints; for e-t the two containing original faces each allow two endpoints. For f-t count contributions 1 or 2 from each original edge of f according as protected or not. Thus the only ridges with no short edge (degree <= 5) are [u,v,t] for protected uv.

In any reconstruction comparison, a ridge containing a short edge can change only by swapping that edge's endpoints, and its tag is untainted along the whole link. A ridge with two distinct short edges cannot change. We use the following elementary bound: any tainted old edge changes its image pair at least four times in its true link. A return makes one change impossible. Two changes force the same target ridge twice: at each event the target ridge is the union of the two consecutive distinct pairs. For three changes the three distinct pairs intersect pairwise. Either their union is a triple (again the repeated ridge), or the three pairs have a common vertex w and three distinct other endpoints. The target facets along the entire old link then all contain w. The three event ridges cut out an embedded 3-cycle in the spherical link of w. The induced closed walk of triangle adjacencies crosses this curve exactly three times, impossible since the curve separates. In particular this bound does not require target homology.

If an original tetrahedron t contains just one protected edge uv, the two long edges tu,tv can be affected in the detecting chains D_w only at the ridge [u,v,t]: all other ridges containing either have short tags. Their coefficients in each boundary partial D_w must agree at t, since other incident primal edges are short. Tagging tu or tv gives a 1-versus-0 coefficient at some target w; a 3-cycle gives distinct singleton pivot labels on those two edges. Only the identity and a swap tagged uv remain.

If t contains two opposite protected edges, take u on one of them. The six ridges on ut are one all-long ridge [u,v,t], three [u,f,t] and two [u,e,t]. Every original face f of t has a protected edge. Consequently all three [u,f,t] have two short edges (uf of degree 4 and ft of degree 5) and cannot change. Thus ut cannot be tainted by the four-event bound. It cannot be tagged at the single all-long ridge: an untainted edge must have an even number of swaps tagged by it (track either endpoint around its link), and the two other eligible ridges have short tags. A 3-cycle would taint ut. Again only the identity or a swap tagged uv remains.

Finally a protected uv occurs only in ridges [u,v,t] or [u,v,f]. The latter have two short edges, so every comparison preserves uv on its whole link. All possible changed ridges therefore use an untainted tag; the detecting-chain obstruction gives uniqueness. Stellar subdivisions preserve the PL topology and H_2, as required in applying that obstruction.

If P consists of the three edges of a nontrivial knot in a combinatorial 3-sphere, it meets each original tetrahedron in at most one edge. Indeed two of its edges in any tetrahedron would supply the missing spanning triangle, making the knot trivial. Relative subdivision leaves all three edges and their PL embedding intact. A spanning three-edge nontrivial knot obstructs constructibility (in particular shellability); the theorem therefore recovers a genuinely nonshellable family, not merely a new argument on shellable spheres. This last relevance check uses the Hachimori–Ziegler knot obstruction, not a computational nonshellability test.

## Exact checks, source, and scope

Benedetti–Lutz, [Knots in Collapsible and Non-Collapsible Balls](https://arxiv.org/abs/1303.2070), Section 5, specifies the protected edges 12, 13, 23 and gives the 125-tetrahedron sphere in Theorem 5.2 and Table 11. Its triple trefoil obstruction is stronger than nonshellability (it precludes local constructibility). The obstruction persists when those edges are left unchanged.

```sh
node research/kalai-short-link-certificates/verify-relative-derived.mjs research/kalai-short-link-certificates/lutz-18-125.json 1,2 1,3 2,3
node research/kalai-short-link-certificates/verify-relative-derived.mjs research/kalai-short-link-certificates/lutz-18-125.json 1,2 4,9
```

The first input yields 2,982 tetrahedra and nine all-long ridges; the latter, exercising a tetrahedron with two opposite protected edges, yields 2,984 and eight. The script compares the flag prescription against independent sequential stellar subdivision, then recounts every edge and ridge. It tests the subdivision consequences on the two inputs; it does not machine-certify the general topology and reconstruction argument.

A second nonshellable application uses the two three-edge link components of
Benedetti–Menara, [Constructible unshellable spheres](https://arxiv.org/abs/2611.39748), Theorem 4.6. Their six edges meet each source tetrahedron in a matching (also checked directly from the facet data). The link still has six edges, two odd components and bridge number three after the relative subdivision, so the paper's Theorem 3.2 still rules out shellability. Constructibility is preserved by stellar subdivision: induct on a constructible decomposition; restriction of the subdivision to each piece and to the intersection is either the same stellar move or the identity, so the original recursive gluing still applies. The stellar subdivision of a simplex is shellable.

The source's 61 tetrahedra give 1,428 tetrahedra, 18 all-long ridges, and an independently replayed empty dirty-edge graph. As separate unmodified tests, the same dirty-edge checker identifies the Benedetti–Menara spheres S13 and S15 against arbitrary closed combinatorial 3-manifolds. Their exact mod-two homology and local spherical links are checked from the facet tables by `verify-closed-h2.mjs`: (rank d2, rank d3) = (62,60) and (75,73) respectively. The exact check on the 2,982-tetrahedron triple-trefoil relative subdivision reports (2983,2981), also with second Betti number zero. This checks the source hypotheses on these instances rather than assuming them based on a heuristic sphere recognizer.

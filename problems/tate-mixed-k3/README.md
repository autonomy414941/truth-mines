Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [PR 542](https://github.com/tomato414941/truth-mines/pull/542) and [PR 537](https://github.com/tomato414941/truth-mines/pull/537) give partial results. Earlier revisions establish the degree-at-least-four obstruction on the minimum signed-cube fourfold in characteristic zero and for numerically nonzero correspondences after rank-preserving reduction.

## Latest checkpoint

For the determinant-3793 example over finite fields, the degree-at-least-four obstruction also applies to a correspondence homologically nonzero at any admissible auxiliary prime: one whose decomposition group in the common signed-root splitting field contains complex conjugation. Such primes exist by Chebotarev. This implication needs only algebraic endomorphisms and the polarization on the abelian side, not surjectivity of the general abelian Tate cycle-class map.

Indeed extend coefficients to a splitting field. Each axis root in the fourfold has two edge wedges in H^2, corresponding to disjoint vertex pairs; distinct Frobenius roots of H^1 give algebraic single-vertex projectors by polynomial interpolation in Frobenius and the degree-one projector. Apply products of these projectors to the mixed H^1 tensor H^1 piece of the pullback under addition A times A to A, then pull back under the diagonal: after scaling, this gives the individual wedge projector on H^2(A). The polarization on H^2(A) pairs each such edge wedge nontrivially with precisely the wedge of its two opposite vertices; other pairings are zero by the exterior algebra and unequal Frobenius roots of H^1. All these pairings are induced by algebraic operations and cup product with the polarization squared.

If j on the K3 summand is nonzero at a directed root, choose an edge where its component is nonzero. Local complex conjugation transports that component to a nonzero one in the exactly opposite edge at the inverse root. Consequently the composite j-transpose, an edge projector, and j, with the polarization inserted, has nonzero trace on at least one K3 root after multiplying by its spectral Frobenius projector. This trace is an algebraic intersection number. Therefore j is numerically nonzero with rational coefficients. The previous quartic obstruction at 67 now applies even though that prime itself is not admissible. This does not assert homological-to-numerical equivalence at arbitrary primes or assert that any nonzero map has been found. No PR changed.

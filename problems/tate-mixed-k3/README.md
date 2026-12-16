Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

The dimension-n+1 minimum realization B times C, with B the axial CM n-fold and C supersingular elliptic, cannot supply the missing correspondence via factorwise characteristic-zero lifting with the axial endomorphisms. On the finite field the matching K3 eigenvalues occur only in H^1(B) tensor H^1(C). On a compatible complex lift that mixed factor has no rank-2n CM sub-Hodge structure.

For a non-CM elliptic lift the joint Mumford–Tate derived group acts trivially on B and surjects onto SL2 on the elliptic factor, so it has no CM summand there. For a CM elliptic lift its imaginary quadratic field is disjoint from the full-signed directed-axis field E. The mixed tensor is rank one over the compositum, with all embedding pairs a single Galois orbit. Its distinct torus characters can be checked using all conjugates of the Hodge cocharacter: on the same elliptic embedding equality would contradict the distinct characters of the simple rank-one CM Hodge structure of B. On opposite elliptic embeddings it would force equal Hodge degrees always to be 1, contradicted by a conjugate making both embeddings holomorphic, available by disjointness. Thus the mixed factor is simple of rank 4n, not 2n. This is an obstruction to the factorwise lifting route, not to special-fiber cycles. The draft was updated and passed the static gate.

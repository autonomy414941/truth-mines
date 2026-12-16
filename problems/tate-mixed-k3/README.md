Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

There is a sharp factorwise CM-lifting threshold for the finite-field branch where the minimum spectral dimension is n+1. Let T be the rank-2n full signed K3 CM lift and B the axial CM n-fold. A nonzero Hodge map T to H^1(B) tensor H^1(C) requires dim C at least n for any auxiliary complex abelian variety C, not just for CM elliptic lifts. Over a splitting field inspect the candidate characters t_i-b_j of Hom(H^1(B),T). The weight-one condition across all conjugates forces j to be i or its inverse, with exactly one orientation permitted: on different axes a stabilizer sign flip makes the degree invalid at the Hodge extreme. The 2n eligible characters are distinct under all conjugates and form one Galois orbit. Hence a nonzero abelian Hodge quotient has rank at least 2n.

For the index-one full-axis Weil shift, choose B's rank-one CM type using its local Frobenius slope counts and the distinguished holomorphic K3 embedding. The complementary CM type c_i=t_i-b_i defines a rank-one CM n-fold C. The Shimura–Taniyama slope counts subtract, giving slope 1/2 at every place above p for C. Thus C reduces to a supersingular n-fold, and T occurs as a Hodge structure in the mixed tensor of total dimension 2n, attaining that threshold while preserving the finite-field realization. This does not produce an algebraic K3-to-abelian map; the smaller n+1 finite-field realization remains available for possible intrinsic correspondences. Draft PR 569 was updated and the static gate passed.

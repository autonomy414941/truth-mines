Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. In the Picard-rank-16 primitive sextic case, a remaining case is two distinct surfaces with the same stable Frobenius spectrum and no known polarized correspondence.

Public progress: [PR 542](https://github.com/tomato414941/truth-mines/pull/542) proves the mixed Tate result in several high-Picard cases, including separated stable spectra and certain repeated-spectrum similarities. [PR 537](https://github.com/tomato414941/truth-mines/pull/537) treats the distinction between polarized and unpolarized correspondences.

Current question: in characteristic 5, can wild order-5 quotients supply scalar-multiplier-5 correspondences outside the known quadratic locus? Keep this separate from the general mixed-CM correspondence problem.

## Latest checkpoint

Matsumoto, "On μ_n-actions on K3 surfaces in positive characteristic", Corollary 6.4 and Theorem 7.1, gives four A4 singularities on the K3 quotient of a maximal symplectic μ5 model. Matsumoto, "μ_p- and α_p-actions on K3 surfaces in characteristic p" (arXiv:1812.03466v5), Table 6, gives two E8 singularities for each of the α5 and constant cyclic order-five K3 quotient types. In every case the resolution has 16 independent negative exceptional directions and one positive ample direction. Purely inseparable quotient maps preserve the rational transcendental rank, up to the algebraic exceptional summands. In the constant cyclic case the action on a primitive sextic multiplicity-one transcendental motive is trivial: its numerical endomorphism field has degree six and cannot contain a primitive fifth root of unity. The rational transcendental realization of the quotient resolution is the corresponding invariant summand. Thus none of these three quotient constructions gives a degree-five bridge between rank-16 primitive sextic K3 surfaces. This does not exclude non-Galois separable maps, rational inseparable maps without the stated model, or general algebraic correspondences.

The current public PRs are unchanged. The same-spectrum primitive Witt-index-one case outside the known multiplier classes remains open.

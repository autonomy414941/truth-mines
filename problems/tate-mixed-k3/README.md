Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [PR 542](https://github.com/tomato414941/truth-mines/pull/542) gives mixed high-Picard results, and [draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum abelian realizations and cycle-degree obstructions.

## Latest checkpoint

A new obstruction concerns mixed K3 products directly. If an irreducible correspondence has separable projection degree two onto both K3 factors, its common model has two deck involutions s,t. With j the map on transcendental classes, j-adjoint times j becomes (2+st+(st)^-1) on the s-invariant transcendental summand, by the two invariant projectors and degree-two pull-push. The product st has finite-order action there: in characteristic zero this holds on the integral transcendental lattice by the positive Hodge metric; over finite fields use the smooth minimal model (nonnegative Kodaira dimension by separable pullback of the K3 two-form) and Esnault–Srinivas Theorem 1.1. Thus the adjoint product has real cyclotomic eigenvalues in [0,4]. If the source real endomorphism field has no nontrivial abelian subextension, it follows that a nonzero map is a similarity of multiplier 1, 2, 3 or 4. The finite-field conclusion is for numerically nonzero maps between simple multiplicity-one summands, with the square Tate identification.

Apply this to the primitive sextic determinant-3793 pair with the same CM type and cup forms differing by 5. At the ramified 3793 branch, 2 and 3 are squares but 5 is a nonsquare unit, so none of the four allowed multipliers differs from 5 by a norm. This excludes all common double covers on the complex pair and numerically nonzero separable degree-(2,2) correspondences on matched-spectrum good reductions away from 3793. Higher projection degrees and the desired correspondence remain open. PR 542 was updated and the static gate passed.

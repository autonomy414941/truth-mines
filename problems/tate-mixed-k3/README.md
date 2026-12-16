Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

The maximal height-ten, Picard-two full signed case is realized on infinitely many actual K3 reductions, with sharp minimum abelian dimension eleven. The novelty relative to the earlier rank-eight example is the codimension-two arithmetic period embedding.

Choose a totally real S10 polynomial by CRT (irreducible mod 3, a nine-cycle mod 5, a transposition mod 13), with ten simple roots mod 17 and f(0)=17 mod 17 squared. Roots can be made real by a bounded coefficient change of a sufficiently spaced real-root polynomial. With d=c-theta for large c divisible by 17 squared, one odd valuation of d at a split local prime gives a single inertia sign flip and hence the full signed CM normal closure.

For lambda_0=-1/f'(theta), inverse-derivative trace identities give two totally isotropic spaces of dimensions five and four in the two trace blocks with coefficients lambda_0 and d*lambda_0. This high finite local Witt index is preserved while changing four real coefficient signs: a quaternion algebra ramified precisely at the four selected real places splits over the CM field and represents a cyclic norm class (E/F,r). Thus r is a norm at every finite place. The new trace form has signature (2,18) and finite Witt indices at least nine. The rational K3 lattice is hyperbolic at finite places; binary local complements and the real signature (1,1) assemble globally by Hasse–Minkowski. The resulting projective Picard-two CM period reduces with height ten at positive-product 10-cycles, a sufficient rational-prime set of density 1/20 by Chebotarev. The stable signed group remains full by independence detected by the conjugate valuations.

Draft PR 569 was updated and the static gate passed. A first algebraic correspondence has not been constructed.

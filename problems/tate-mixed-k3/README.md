Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

For full signed multiplicity-one rank 2n with n at least five, when the minimum abelian dimension is 2n rather than n+1, the projection-degree obstruction now holds on every minimum-dimensional abelian realization. Any separable projection of a single irreducible cycle inducing a numerically nonzero transcendental map has degree at least 2n.

To extend the previous result, project the normalized H^1 weights equivariantly to the standard signed representation. All non-axial orbits are strictly larger than 4n. There are either two axial orbits counted with multiplicity, or one axial orbit and n neutral pairs. In the first case the sum or difference of the two positive projection coefficients can equal 1 in at most one way, making each axial H^2 weight a single wedge line. In the second, subtract the unique lifted axial orbit from the original axial representation; the difference must be nonzero, else the minimum dimension is n+1. Its image is another copy of the standard representation and exhausts the neutral slots, again giving precisely one wedge line per directed axis. In either case these lines use disjoint H^1 slot pairs, so their top trace polynomial is a product of independent linear forms. The repeated-index argument then excludes all smaller degrees. In n=4 a non-axial orbit of size 16 can fit (the signed cube), so that case is not included in the universal result.

Draft PR 569 was updated and the static gate passed. No existence at the bound is asserted.

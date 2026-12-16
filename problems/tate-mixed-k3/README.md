Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [PR 542](https://github.com/tomato414941/truth-mines/pull/542) and [PR 537](https://github.com/tomato414941/truth-mines/pull/537) give partial results. Earlier revisions describe the minimum signed-cube CM fourfold A and the local obstruction at 67 for the determinant-3793 example.

## Latest checkpoint

For the complex primitive-sextic determinant-3793 example, any single irreducible cycle giving the first nonzero map to H^2(A) must have projection degree at least four over A. This strengthens the prior degree-two exclusion and does not depend on the Galois group or singularities of the cover.

Indeed let Z be a cycle component with projection degree d, and let P:Y to A be a smooth resolved Galois closure with the d maps f_i to X. If j is the trace correspondence on T, then P^*j(x)=sum f_i^*x: this equality holds away from a divisor by the finite etale trace formula, and the difference maps T to the algebraic kernel of H^2(Y) restriction, hence vanishes by Hodge simplicity and absence of such quotients. If d is at most 3, every term in the fourth power of the sum has two insertions from the same f_i. Since x squared is q_T(x) times the point class, the polynomial integral of j(x)^4 on A is divisible by q_T. It is not identically zero: the rank-four image of the holomorphic K3 two-form was verified in the preceding card revisions. On the other hand, the parity decomposition over its imaginary quadratic subfield K factors this quartic as the product of the two wedge-square quadratics pulled back from four-spaces. Irreducibility of the rank-six q_T forces one of those factors to be its scalar multiple; this forces q_T to be hyperbolic over K. For the explicit target K splits at 67 but the form over Q_67 has Witt index one, contradiction.

The trace and polynomial divisibility argument also works for separable cycles over finite fields after taking a smooth projective alteration of the Galois closure, using purity and Frobenius (normalized Tate eigenvalue one on divisor classes, none on T). The parity-factor contradiction there requires the quartic of the map to be nonzero. Arbitrary nonzero finite-field algebraic correspondences have not been proved to satisfy that property. No exclusion of degree at least four is claimed. No PR changed pending independent verification.

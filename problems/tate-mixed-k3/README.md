Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

There is a restriction in positive characteristic on the smaller minimum model B times the supersingular elliptic curve C. A numerically nonzero first map cannot come from projection degree one. A separable degree-two support, if it exists, must give a divisor in X times X dominating both factors as the joint image of the two sheets, and this divisor cannot be smooth and ample.

Each signed-axis component of a numerically nonzero map is b_i tensor w_i with w_i nonzero in H^1(C). If all w_i had one common span, algebraically contract two copies of the map through the K3 cup pairing and the B polarization, inserting any source Frobenius-field element. This would give algebraic elliptic endomorphisms of rank at most one; at least one is nonzero, as an individual interpolated source idempotent over splitting coefficients isolates a nonzero paired component. That contradicts the rational endomorphism division algebra of C. Thus the square of the trace is nonzero, though the cube is necessarily zero since the elliptic H^1 has dimension two.

In degree two, if the two maps jointly dominate X times X, the trace fourth power pulls back six times q_T squared times the nonzero point-class pullback, contradicting its cubic vanishing. If their image is a surface, their trace square comes from its top cohomology on an alteration, so its quadratic coefficient is Frobenius invariant on T and vanishes on vectors supported on non-opposite axes. This forces the corresponding w_i lines to coincide, and connectivity forces them all to coincide, contradiction. The same surface argument excludes degree one. If their image is a smooth ample divisor, weak Lefschetz and Poincare duality imply the mixed products of transcendental classes restrict to zero, again forcing coincidence. Singular or nonample divisor images and the general algebraic existence problem remain open.

Draft PR 569 was updated and the static gate passed.

Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 542](https://github.com/tomato414941/truth-mines/pull/542) covers mixed high-Picard products, including the following repeated-spectrum obstruction.

## Latest checkpoint

For the primitive sextic pair with field F(sqrt(-(12-theta))), where theta satisfies t^3-t^2-3t+1, and trace coefficient ratio r=(theta-62)^2+67, a nonzero irreducible correspondence has product of projection degrees at least 79 over the complex numbers. The finite-field conclusion is for both projections separable Galois, numerically nonzero on the simple multiplicity-one summands, and reduction away from 67 and 881.

The adjoint product is a totally positive integer lambda of F, all conjugates at most the degree product by the two orthogonal projections. Over the complex numbers this uses the integral cohomology graph actions and Hodge metric. In the finite-field Galois case, the two deck groups act on the transcendental part of a common minimal model; every word acts with finite order by Esnault–Srinivas, so Schur's theorem makes the generated linear group finite. Integral group-ring actions and a group-invariant positive metric then give integrality and the same bound.

Norm valuation parity at the degree-one nonsplit branches theta=62 modulo 67 and theta=582 modulo 881 forces lambda divisible on both, since r has valuation one on each. If the projection product is at most 78, Lagrange interpolation bounds the integer coefficients of lambda=a+b theta+c theta^2 by |a|,|b|<=390 and |c|<=78. CRT with exact rational interval evaluation finds zero possible candidates. The independent checker was added to PR 542 and passed, as did the static gate. The first nonzero correspondence and arbitrary non-Galois projections in finite characteristic remain open.

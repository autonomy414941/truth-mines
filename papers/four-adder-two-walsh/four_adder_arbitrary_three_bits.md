The target is the three-dimensional case at order 3/2, four iid
summands, of Gu's Conjecture 5.4. No claim is made for other orders,
dimensions, or arities. The reduction uses the scalar and quadratic
parts of the companion reflection-symmetric four-adder note.

In the scalar bound use coefficients 51/2000 instead of 13/500 on
s_1^2 and C_4/9 instead of C_4/36 on s_2^2. Re-run the same interval
proof with upper allowance 23/12500 and threshold 51/2000. The
additional even allowance is still globally nonnegative since
s_2^2 <= 272 ((u-1/16)^2+(v-1/4)^2). Thus it suffices to get
E s_4 >= -(4/36) E s_2^2, equivalently K_lambda+4 T_lambda*T_lambda
positive semidefinite for lambda=mu*mu. The arbitrary-prefix quadratic
bound E s_2 <= (3/8) E s_1^2 is unchanged, and 51/2000>(3/8)C_2.

Any positive prefix law can be parameterized by unnormalized weights
(1,x,y,t^2 x y), and reflecting one coordinate sends t to 1/t and
keeps x,y arbitrary positive after reparameterization. Thus work at
0<t<=1. Divide each of the nine matrix rows/columns by the same
fixed normalization if desired; the implementation instead works
directly with the polynomial entries. For a sum cell with coordinates
(k,l), its contribution factors (x^l y^k)^(3/2), leaving only t in
the matrix coefficient. Before scaling each entry by a common factor
12, that coefficient is (4 U_i U_j+ Q V_ij)/sqrt(Q), where U and V
are the unnormalized one-pair and two-pair marginals on the cell,
and V_ij is zero unless i+j is the cell. The ordinary 9 leading
minors thus have polynomial dependence on x^(3/2),y^(3/2).

Extract the least t exponent from each coefficient during the
determinant subset recurrence (the Laplace sign is (-1)^(r-j)
for expansion in the final row). When adding two values with different
exponents, only inflate the larger exponent's factored interval by
the nonnegative power of t. Computing the minimum exponent among
formal terms suffices, even if some leading terms were to cancel.
The remaining coefficient functions are analytic in the region used
below: each Q after valuation is a positive constant times one of
1, t^2+3, 1+3t^2, 1+t^2, t^4+4t^2+1. All roots have absolute imaginary
part greater than 1/2. The positive square roots on the real axis
therefore define analytic branches on the strip |Im t|<1/2.

Cover [0,1] by 8 equal closed panels. On the circle of radius 3/8
about a panel midpoint c, each normalized radicand is bounded below
in absolute value by its constant term divided by 256. This follows
by grouping each pair of opposite imaginary roots: each factor
|t +/- ia| >= a-|Im t| >= a/4, and there are at most four factors.
Thus for a matrix coefficient use 192 times its positive numerator
polynomial at |t|<=c+3/8 divided by sqrt(Q's constant term) as a
majorant (including entry scaling 12). The unsigned subset recurrence
using this bound and the same valuation factors bounds the analytic
absolute value of every normalized minor coefficient on that circle.

Interpolate each coefficient at 33 equally spaced rational nodes
on its panel. Cauchy's interpolation remainder bounds the error by
the preceding majorant times
(6/5)*(2/5)^33*(32!)/(32^32).
Indeed the contour denominator is at least 5/16, and the product
of distances to grid nodes on a panel is at most
(1/8)^33 * (32!)/(32^33), so the used bound even drops a factor 32.
At the exact rational nodes, the signed recurrence uses outward
fixed-point BigInt arithmetic, with integer-square-root bounds.
Use the rational Newton interpolation formula to convert node
intervals to Bernstein coefficient intervals. Subtract the Cauchy
bound from the lower side of each Bernstein coefficient, then use
de Casteljau subdivision with downward rounding to prove positivity
on the whole panel. The resulting strictly positive leading minors
prove the matrix inequality for positive prefix masses, extending
to the boundary by continuity. The arbitrary two-bit fair bound
then completes the three-bit comparison.

This is an arithmetic certificate plus an analytic reduction,
not a machine formalization. Independent review is required.

Conclusion: the uniform cube is a global maximizer at order 3/2 for
four iid summands in dimension three, with no restrictions on the
input distribution. All eight panels certified 1,329 coefficients per
panel, with no failures and no subdivision required after the
Bernstein conversion. The scalar factor-four verifier checked 15,557
nodes to depth 22. Both checks were run with exact integer arithmetic.

Reproduce with:
- node verify_four_adder_arbitrary_prefix_lower.js
- node verify_four_adder_scalar_compensation_factor_four.js
- node verify_four_adder_prefix_quadratic.js

The first verifier is the substantial check; it evaluates 33 rational
nodes per panel. The required analytic reduction and both arithmetic
implementations still await independent review.

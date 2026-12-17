# Five iid adders in dimension three at order 3/2

This is a finite case of Gu's Renyi cube-sum conjecture. It concerns
arbitrary iid input laws in dimension three, only at order 3/2 and
with five summands.

## Scalar bound

In a cell of the first two column sums, let s_j be the expectation
of the jth elementary symmetric polynomial of the five row biases.
Thus the conditional pmf has generating polynomial
2^-5 sum_j s_j (z-1)^j(z+1)^(5-j), s_0=1. Let b be the fair
Bin(5,1/2) pmf and F=sum p_k^(3/2). Its tangent at b has even
coefficients -C2 s_2+C4 s_4, where C2 and C4 are obtained by
dotting (3/2)sqrt(b) against the two corresponding coefficient
vectors, and satisfy C2=0.05118492993... and C4=0.01021467764....
The scalar verifier proves
F >= F(b)-C2 s_2+C4 s_4+(41/2000)s_1^2+(C4/10)s_2^2.

For its derivation, put u,v,w for the averages of the three
reversal pairs in p, so u+v+w=1/2. Let d_i denote half the
difference in each pair and a_i=5,3,1 their respective weights.
Then s_1=2 sum a_i d_i up to global sign, s_2=24u+8v-2
and s_1^2<=Z=min((1+8u+4v)^2,5+2s_2). The first bound is
the maximum variation in the three pairs and the second is
nonnegative conditional variance. For each pair the exact
odd-displacement excess of x^(3/2) is bounded below by the
positive Taylor terms of degrees k=2,4,6,8, with coefficients
3/4,3/64,7/512,99/16384 on d_i^k u_i^(3/2-k).
Weighted Holder bounds their sum below by c_k (s_1^2)^(k/2),
where c_k equals the kth coefficient divided by
2^k (sum a_i^(k/(k-1)) u_i^((k-3/2)/(k-1)))^(k-1).

The even Bregman excess for a pair average u_i with fair average
b_i is bounded below by
(3/2)(u_i-b_i)^2 [ (3/8)/sqrt((7b_i+2u_i)/9)
                          +(1/8)/sqrt((b_i+2u_i)/3) ],
using Jensen in the integral remainder on the two half-intervals
of t, where the weight 1-t has barycenters 2/9 and 2/3.
Subtract (1022/10^6)s_2^2, which exceeds the required C4/10
allowance. This remaining even budget E is nonnegative: ordinary
curvature yields at least (21/20)sum (u_i-b_i)^2, and
s_2^2<=640 sum (u_i-b_i)^2. To finish, for 0<=z<=Z verify
E+(c_2-41/2000)z+c_4 z^2+c_6 z^3+c_8 z^4>=0.
Outward bounds in (u,v), exact integer roots for the Holder
coefficients, and a supporting tangent to the convex polynomial
in z provide the finite scalar certificate.

## Prefix inequalities

In the first two coordinates let mu be the input law and Q the
law of their five-row sum; all expectations below use the Q^(3/2)
escort. The one-row operator and two-distinct-row bilinear form
are T and K. The first matrix certificate is
K <= (1001/1000) T*T.
Therefore E s_2 <= (2/5)(1001/1000) E s_1^2, and
(2/5)(1001/1000)C2 < 41/2000.

Group rows as two pairs and one spare. Set lambda=mu*mu,
nu=mu*r and r'=(nu*nu)/lambda wherever lambda is positive.
For the sum of the five rows let T_pair observe one pair mean,
and K_pair the correlation between the two disjoint pairs.
Then E s_2^2=100 ||T_pair r'||^2 and E s_4=5 K_pair(r',r').
The second matrix certificate is K_pair+2 T_pair*T_pair >=0.
It gives E s_4 >= -(1/10) E s_2^2, exactly the scalar allowance.

## Full parameter certificate

Use prefix weights (1,x,y,t^2 x y) and reflect one bit if required
to take 0<t<=1. In each prefix sum cell, the common factor in
all ordered five-row configurations depends only on the cell,
so the two matrices are polynomial in x^(3/2), y^(3/2) with
coefficients depending only on t. For the first matrix use integer
coefficients 1001 and -1000 and check all four leading minors;
the constant direction cannot simply be removed. For the second
check all nine leading minors, with cell numerator 2 U_i U_j+Q V_ij.
The normalized cell coefficients are the corresponding numerators
divided by sqrt Q on the cell. Common positive factors of 12
in the implementation do not affect the sign.

The determinant calculation and the interpolation certificate
follow the four-adder arbitrary-prefix note. Here the Q residual
polynomials after removing their t valuations have all roots
on the imaginary axis and at distance >2/5 from the real axis:
besides constants they are multiples of 4+t^2, 1+4t^2,
3+2t^2, 2+3t^2, 3+6t^2+t^4, 1+6t^2+3t^4.
On a circle of radius 5/16 centered at a panel midpoint, each
linear factor has norm >=1/5 of its norm at zero, so each
reciprocal square root is bounded by 25/sqrt(Q_residual(0)).
For a panel of width 1/16 and radius 5/16, the contour denominator
is >=9/32, and with 33 equispaced rational nodes the interpolation
remainder is bounded by the permanent majorant times
(10/9)*(2/9)^33*(32!)/(32^32).
The verifiers extract the minimum t exponent during the subset
recurrence, use outward BigInt bounds at the rational nodes,
and certify the Bernstein coefficients after subtracting this
analytic interpolation remainder.

The scalar inequality now proves that making the third bit
independently fair does not reduce entropy; the known two-bit
case completes the comparison. Zero prefix masses follow by
continuity. This is an arithmetic and analytic proof, not a
machine formalization; independent review remains pending.

Both prefix certificates passed on all 16 panels without further
Bernstein subdivision: 564 coefficients per panel for the full
4-by-4 matrix and 2844 for the 9-by-9 matrix. The scalar certificate
visited 9211 intervals to depth 22. The uniform cube thus is a global
maximizer for the asserted finite case. The statement does not cover
other Renyi orders or dimensions at this arity.

Reproduce:
- node verify_five_adder_arbitrary_prefix_second.js
- node verify_five_adder_arbitrary_prefix_fourth.js
- node verify_five_adder_scalar_compensation_factor_two.js

The first two scripts accept optional panel numbers 0..15 to run a
verified piece independently. The fourth-moment run is substantial.

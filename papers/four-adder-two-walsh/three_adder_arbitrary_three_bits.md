# Three iid adders: arbitrary three-bit input at order 3/2

The uniform input maximizes output Renyi entropy for coordinatewise
integer addition of three iid unrestricted vectors in {0,1}^3 at
order 3/2. This is a finite case of Gu
[Conjecture 5.4](https://arxiv.org/abs/1809.07364), not its all-orders
or all-arities assertion. No novelty or independent-review claim.

Let mu be the law of the first two bits, and r the third-bit mean
in sign convention, conditional on the first two. Given the sum s
of the first two coordinates, write s_j for the conditional
expectation of the jth elementary symmetric function of the three
row means. In particular s_1=3 E[r(X_1)|s] and
s_2=3 E[r(X_1)r(X_2)|s]. The conditional third-column distribution
is averaged over row-prefix configurations. Its endpoint average is
u=(1+s_2)/8, inner average v=(3-s_2)/8 and odd differences are
(s_1+s_3)/8 and (s_1-3s_3)/8, with opposing signs within each pair.
Thus the pointwise bound in
[the product-prefix note](product_prefix_one_conditional_coordinate.md),
F >= F_fair - C s_2 + (3/92) s_1^2 with C<9/92, applies here as well:
that argument depends only on the actual cell probabilities and
|s_1|<=3, not on the conditional row law being product.

For each prefix-sum cell put Q_s=mu^{*3}(s). Put
U_s(i)=Pr(X_1=i,S=s), V_s(i,j)=Pr(X_1=i,X_2=j,S=s).
The sufficient inequality E_escort s_2 <= E_escort s_1^2/3 is
equivalent to positive semidefiniteness of the symmetric matrix
sum_s (U_s U_s^T - Q_s V_s)/sqrt(Q_s). Zero cells may be omitted.
The constant vector is in its kernel; set the coordinate at 11
to zero and use the order 00, 01, 10 for the remaining three.

For positive mu write its unnormalized four weights as
(1,x,y,gamma*x*y), using row types 00,01,10,11. With prefix sum
(k,l) all triple weights have the factor x^l y^k. Each reduced
matrix entry is therefore polynomial in X=x^(3/2),Y=y^(3/2)
with coefficient depending only on gamma. The verifier enumerates
64 ordered triples using (1,1,1,gamma) for this coefficient.
Put gamma=t^2. On a cell that contributes a nonzero matrix
coefficient, Q_s at x=y=1 is 3 t^(2m) times one of
1, t^2+2, 1+2t^2, as also checked by the verifier. Clearing
the common positive factor sqrt(3)*sqrt(t^2+2)*sqrt(1+2t^2)
leaves the coefficient basis (1,u,v,uv) with u=sqrt(t^2+2),
v=sqrt(1+2t^2). That naming is separate from the probability
averages above.

Compute the three leading minors symbolically in this ring, reducing
u^2 and v^2 as listed. Their respective numbers of nonzero
coefficients are 8, 20 and 36. For the first two, all coefficients
are polynomials/radical combinations with nonnegative integer
components, with at least one positive term. For the last, 20
coefficients are checked similarly. For the other 16, divide out
the smallest common t power and prove strict positivity on
[0,1] with dyadic interval arithmetic. Handle t>=1 by reciprocation
before the same check, swapping the two radicals with the exact
degree correction. The verifier uses BigInt, outward rounding at
mesh 2^-40 and integer square roots. It visits 496 nodes, maximum
subdivision depth 4. Thus all three leading minors are strictly
positive at x,y,gamma>0. Sylvester's criterion proves the required
inequality, with arbitrary nonnegative weights by continuity.

Run: node verify_three_adder_arbitrary_three_bits.js

Averaging the cellwise power bound now proves that fairing the
third bit at fixed two-bit prefix does not reduce entropy; the
two-bit bound for arbitrary iid laws in
[the Poisson-binomial note](poisson_binomial_global_stationarity.md)
finishes the comparison. The finite arithmetic check is reproducible;
the reduction and implementation still await independent review.

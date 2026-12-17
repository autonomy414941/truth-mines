# Four adders in dimension three with a reflection-symmetric two-bit prefix

At Renyi order 3/2, four iid three-bit rows maximize the output
entropy at the uniform cube among the inputs whose first two
bits have some centrally reflection-symmetric distribution
(a,b,b,a). Their last bit may depend arbitrarily on both others.
This does not cover arbitrary three-bit inputs. The statement is
a finite restricted case of Gu's
[Conjecture 5.4](https://arxiv.org/abs/1809.07364).

For any prefix sum let s_j be the conditional expectation of the
jth elementary symmetric polynomial of the four row biases.
The third-column probabilities, in increasing order of the integer
sum k, are the coefficients of
2^-4 sum_{j=0}^4 s_j (z-1)^j (z+1)^(4-j), with s_0=1.
Put u=(p_0+p_4)/2, v=(p_1+p_3)/2, w=p_2. Then
s_2=16u+4v-2, s_4=1-4v and
s_1^2 <= min((8u+4v)^2,4+2s_2), by the first moment and variance
of 2k-4. Put F=sum p_k^(3/2), F_0 its value on the fair
binomial, C_2=3(sqrt(6)-1)/64 and C_4=3(6sqrt(6)-14)/128.
Then
F >= F_0-C_2 s_2+C_4 s_4+(13/500)s_1^2+(C_4/36)s_2^2.

Here is the scalar certification. At the symmetric distribution with
averages u,v,w, its tangent is F_0-C_2 s_2+C_4 s_4.
The excess over that tangent is bounded below by
(21/20)((u-1/16)^2+(v-1/4)^2)+(3/8)(w-3/8)^2
using the curvature of p^(3/2) and u,v<=1/2.
For the odd displacements, curvature averaged across opposite
arguments is at least (3/4)/sqrt(the pair average) by Jensen.
The two displacements have magnitudes |s_1+s_3|/16 and
|2(s_1-s_3)|/16; Cauchy-Schwarz yields additional excess
at least 3 s_1^2/(256(sqrt(u)+sqrt(v)/4)).
Subtract the allowance (23/50000)s_2^2 (greater than C_4 s_2^2/36).
The remaining even allowance is nonnegative everywhere: write
s_2=16(u-1/16)+4(v-1/4) and apply Cauchy-Schwarz.
If the odd coefficient is below 13/500, use the remaining even
allowance to pay the difference times the upper bound on s_1^2.
The scalar verifier checks this last statement on the closed
triangle using exact outward BigInt intervals. Zero masses follow
by continuity.

Now let mu be the prefix law and nu=mu*r where r is the conditional
bias. On prefix sums put Q=mu^{*4}. The escort expectation weights
are proportional to Q^(3/2). With T r=E[r(X_1)|S] and K the
row-pair bilinear form under the escort, the first condition needed
is K(r,r)<=||T r||^2. This is equivalent to E s_2<=(3/8)E s_1^2.
The quadratic verifier proves it for any two-bit prefix mu, not
just symmetric ones. Enumerate the four ordered prefix rows; use
weights (1,x,y,gamma*x*y), and factor each cell's monomial
x^l y^k in the prefix sum (k,l). The remaining 3-by-3 matrix
after removing the constant kernel is polynomial in
X=x^(3/2),Y=y^(3/2). Clearing the common cell radicals, its three
leading minors have 15, 42 and 81 nonzero coefficients. The first
two are nonnegative termwise in their radical basis. In the third,
the interval checks on sqrt(gamma) and its reciprocal give
nonnegative coefficients everywhere, with positive terms in each
minor. This gives positivity by Sylvester, followed by continuity.

For the second condition group the four rows into two pairs.
Let lambda=mu*mu and r'=nu*nu/lambda, on the support of lambda.
Then E s_4=K_lambda(r',r') and E s_2^2=36||T_lambda r'||^2.
It suffices that T_lambda*T_lambda+K_lambda is positive semidefinite.
For mu=(a,b,b,a) the 9-by-9 matrix on the ternary square commutes
with simultaneous reflection and coordinate exchange, with
joint eigenspaces of dimensions 4,2,1,2. Set mu proportional to
(1,t^2,t^2,1); reflecting one coordinate lets us assume 0<t<=1.
The lower verifier forms the four blocks by a basis congruence,
clears the common positive square-root denominator, and certifies
the leading determinants in each block by exact interval arithmetic
after dividing their common t powers. All are strictly positive
at t>0; take continuity at endpoints.

The scalar bound averaged over the prefix escort now improves
when the last bit is made independently fair, since 13/500>
(3/8)C_2. The arbitrary two-bit iid bound at this arity and order
follows from the [Poisson-binomial note](poisson_binomial_global_stationarity.md).

Run these three reproducible arithmetic checks:
- node verify_four_adder_scalar_compensation.js
- node verify_four_adder_prefix_quadratic.js
- node verify_four_adder_reflection_symmetric_prefix_lower.js

The arithmetic checks are exact; independent review of the
reductions and implementation is pending. No claim covers the
remaining nonsymmetric two-bit prefix laws.

# Local parity projection at large support size

Fix epsilon in (0,1/2). For four iid input vectors and Rényi order 3/2, in all sufficiently large dimensions n uniformly for epsilon <= |delta| <= 1-epsilon, the input density
`1+delta product_i x_i` relative to fair has a **strict local** entropy maximum among input laws with the same parity mean delta. The neighborhood can depend on n and delta. This concerns directions transverse to the parity family, not the global comparison to pure parity at fixed parity mean. It is a local statement in the setting of Gu's [Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21), not an unrestricted entropy inequality. The earlier fair-input local estimates concern the delta=0 point, while the external-field comparisons cover special directions, possibly globally. Here every direction preserving the parity mean is included, away from the degenerate endpoints and in sufficiently large dimensions.

## Hessian blocks

Use the product fair escort. The conditional moments of j specified row signs in one column are a_j, j=0,...,4, as in the parity notes. For complementary nonempty sets of coordinates A and B put L_A=product_A a_1, M_A=product_A a_2, P_A=product_A a_4, and use the analogous B notation. Let a,b be the sizes, xi=P_A P_B, and d=delta^2. The base output density ratio is
`R=1+delta^4 xi+6d M_A M_B+4 delta L_A L_B(1+d xi)`.
The normalized power is E R^(3/2).

Coordinate sign changes with even total parity fix the base law. The characters of that group identify precisely pairs of complementary Walsh supports. Consequently the gradient in any nonconstant direction other than parity is zero, and the Hessian on the fixed-parity tangent space splits into 2 by 2 blocks on (A,B). For a direction with Walsh coefficients x,y on A,B define
```
D_A = L_A(1+3d P_A M_B) + L_B(3 delta M_A + delta^3 xi)
H_AA = M_A + 2 delta L_A P_A L_B + d P_A M_B
H_AB = L_A L_B (1+d xi) + 2 delta M_A M_B.
```
The remaining formulas exchange A and B. Differentiating the fourfold convolution gives the block quadratic form
```
12 E[(x D_A+y D_B)^2/sqrt(R)]
 + 18 E[sqrt(R)(x^2 H_AA+2xy H_AB+y^2 H_BB)].
```
These formulas follow by selecting one or two perturbed rows in the product of four input densities, using a_3=a_1 a_4. For delta in the stated compact range, R>=(1-|delta|)^4 by the product-density formula. All square-root operations and reciprocal square roots used below are therefore uniformly Lipschitz on the relevant intervals.

## Both supports tend to infinity

Let alpha0=E a_1^2=6/D, beta0=E a_2=(2-2 sqrt(6))/D, D=18+6 sqrt(6), and R0=1+delta^4 xi. In this case the quadratic form differs from
```
12 E[( L_A (x+delta^3 xi y)+L_B(y+delta^3 xi x) )^2/sqrt(R0)]
```
by o((alpha0^a+alpha0^b)(x^2+y^2)), uniformly in the specified delta range. Here are details of the error estimate. The square norm of every discarded D term is bounded by constants times alpha0^a (E a_2^2)^b or alpha0^b (E a_2^2)^a, using P_A^2=P_B^2=1. Replacing R by R0 costs at most a constant times |M_A M_B|+|L_A L_B|, multiplied by the retained squared terms. For the L_A^2 contribution, the resulting factorizations use (E a_1^2 |a_2|)^a or (E |a_1|^3)^a; those single-column moments are 2/D and 4/D, both below alpha0. The L_B^2 term is identical with labels exchanged; the mixed term is bounded by the sum of squared terms.

For the H terms, first replace sqrt(R) by sqrt(R0). Each term odd in L_A or L_B cancels by sign symmetry at this base. For terms involving M on a support, its corresponding P is 1 whenever M is nonzero. Hence after integrating the remaining P values, signed terms are bounded by constants times |beta0|^a, |beta0|^b, or |beta0|^(a+b). The replacement errors for H are products of single-column moments. A factor M times the M_A M_B error contributes E a_2^2 on that support; times the L_A L_B error it contributes E |a_2 a_1|=2/D. A factor L_A L_B contributes powers of E |a_2 a_1| or alpha0^(a+b). Since E a_2^2=(2+2 sqrt(6)/3)/D<alpha0 and |beta0|<alpha0, these are the required small errors.

In the retained quadratic form the L_A L_B cross term vanishes. In the L_A^2 term xi is asymptotically an unbiased sign: the ratio E[L_A^2 xi]/E L_A^2 equals (-1/3)^a (E a_4)^b, which tends uniformly to zero, and likewise for the L_B^2 term. Since R0<=2, averaging the two xi values yields a positive multiple of alpha0^a(x^2+delta^6 y^2)+alpha0^b(y^2+delta^6 x^2). On the specified delta range this dominates the error.

## One side bounded

For a tending to infinity with b fixed, the products L_A,M_A tend to zero in probability, and P_A tends to a fair sign. Substitute these limits in the bounded integrands above; the convergence is uniform on the compact delta range by their uniform Lipschitz bounds. Then xi is fair and independent of the B data. In this limit D_A=delta^3 xi L_B, D_B=L_B, H_AA=d xi M_B (using P_B=1 when M_B is nonzero), H_BB=M_B, and H_AB=0.

Scale the first variable by delta^3 and divide by the positive factor 12 alpha0^b E(1+delta^4 xi)^(-1/2). Writing z=(beta0/alpha0)^b and rho=sqrt(1-delta^8), the resulting matrix is
```
[ 1+(3/2)z rho/(1+rho),   -delta^4/(1+rho) ]
[ -delta^4/(1+rho),       1+(3/2)z rho      ].
```
If z>=0 it is positive definite by its diagonal additions to the positive definite z=0 matrix. For z<0 put k=-(3/2)z<1, since |beta0/alpha0|<2/3. Its determinant is rho(1-k)(2-k rho)/(1+rho)>0, and both diagonals are positive. This yields uniform positivity for each fixed b. A subsequence argument completes the proof for all complementary supports: any failing sequence of dimensions either has both sizes tending to infinity along a subsequence, or one size fixed. Neither is possible. Positive definiteness and vanishing tangent gradient imply the strict finite-dimensional local maximum.

This is an analytic result. The problem at delta approaching 0 or either deterministic-parity endpoint with n, the neighborhood size, and global parity projection are not covered. Neither the argument nor a uniform dimension cutoff has been independently verified.

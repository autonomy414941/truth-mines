# Global projection within a long parity-tail family

Fix a core of d binary sign coordinates and append m tail coordinates. Consider input densities relative to fair of the form
```
1 + parity(tail) g(core),   |g|<=1,
```
and prescribe delta=E_fair[g(core) parity(core)]. For h independent identically distributed inputs, any fixed integer h>=2, and Rényi order 1<alpha<=2, the limiting normalized output power as m tends to infinity is minimized, strictly, by g=delta parity(core). If d,h,alpha are fixed and epsilon<=|delta|<=1-epsilon for some epsilon>0, the same comparison is valid for all sufficiently large *finite* m uniformly over g and over delta in this compact range. In this finite statement the dimension threshold can depend on d,h,alpha,epsilon. The result is a constrained global comparison in the setting of [Gu Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21). In particular for h=4, alpha=3/2 the pure-parity law has already been compared to fair in this draft, so the finite conclusion gives the fair bound on this family. The theorem does not cover arbitrary inputs or a growing core.

## Limit of the power functional

Let Q be the fair h-adder output and use its alpha-power escort. In a tail coordinate let a_j be the conditional moment of the product of j specified input signs given the count, with a_0=1. Put T_j=product over the tail of a_j. The density ratio of the h-adder output to Q is
```
R_m = 1 + sum_{j=1}^h binom(h,j) T_j B_j ,
```
where B_j is the conditional expectation of the product of g on j specified core rows given the core counts. For j<h, some nonextreme count has |a_j|<1, so E|T_j| decays exponentially in m. The last T_h is a sign, and tends in law to a fair sign since one-column a_h has both signs with positive escort probability. Since |B_j|<=1 and 0<=R_m<=2^h, it follows uniformly over g that the normalized power E R_m^alpha tends to
```
W_infty(g)=E_core G_alpha(B_h),   G_alpha(t)=[(1+t)^alpha+(1-t)^alpha]/2.
```

## Sharp second moment via a circular radius law

Let P(z)=2^(-d) sum_x g(x) product_i z_i^((1-x_i)/2); thus P(-1,...,-1)=delta. For integer count vector k, the coefficient of z^k in P^h is the signed unnormalized h-adder output, and B_h is that coefficient divided by the fair output mass. Write D_h=sum_k binom(h,k)^alpha over one column. With independent circular complex variables Z_i whose radial second powers have moments
```
E |Z_i|^(2k) = binom(h,k)^(-(alpha-1)),  0<=k<=h,
```
coefficient orthogonality gives exactly
```
E_core B_h^2=(2^(2h)/D_h)^d E |P(Z)|^(2h).
```

To construct the radius, set s=alpha-1>0. For a>0 take a real variable L_a with moment generating function [Gamma(a+t)/Gamma(a)]^s for t>-a. For completeness Euler's gamma product gives it as s psi(a) plus the sum of centered independent variables s/(a+j)-G_j, j>=0, with G_j gamma of shape s and rate a+j. The series converges in L2. Multiplying the transforms of partial sums gives the gamma ratio by Euler's product; uniform integrability follows by taking a slightly higher absolute moment of exp(t times the partial sum), with the exponent still in t>-a. This is also the usual infinite divisibility of the log-gamma law (cf. Nikeghbali–Yor, [Barnes G-function and generalized Gamma variables](https://projecteuclid.org/journals/electronic-communications-in-probability/volume-14/issue-none/The-Barnes-G-function-and-its-relations-with-sums-and/10.1214/ECP.v14-1488.full)). For independent L_1 and L_(h+1), take |Z_i|^2=exp(L_1-L_(h+1)) and an independent uniform angle. The moment formula follows from Gamma(1+k)Gamma(h+1-k)/Gamma(h+1)=1/binom(h,k).

For complex coefficients a,b, the functional E|a+bZ|^(2h) is convex and is unchanged by (a,b)->(-b,-a): angular integration leaves the symmetric coefficient weights binom(h,k)^2 E|Z|^(2k). Averaging the two coefficient pairs yields
```
E|a+bZ|^(2h) >= (D_h/2^(2h)) |a-b|^(2h).
```
Equality requires a=-b by strict convexity, since the circular law has positive radius. Iterate on the coordinates of the multiaffine P; the evaluation a-b is substitution z_i=-1. This gives E_core B_h^2>=delta^(2h), with equality only for P(z)=delta product_i(1-z_i)/2. Indeed equality at each averaging step forces the corresponding coefficient sum identically zero in the remaining variables (a nonzero polynomial cannot vanish almost everywhere on a product of positive-radius circles); continue on the evaluated polynomial. For zero delta, equality of the norm requires the zero polynomial.

For 1<alpha<=2 the even-power coefficients of G_alpha on [-1,1] are nonnegative, and its quadratic coefficient is positive. Jensen gives E B_h^(2j)>=(E B_h^2)^j>=delta^(2hj). Monotone convergence of the nonnegative series also covers the endpoints +/-1. Therefore W_infty(g)>=G_alpha(delta^h), strictly except at g=delta parity(core). At this pure parity law B_h=delta^h times a sign, giving equality.

## Returning to finite tails

Fix epsilon<=|delta|<=1-epsilon. On the compact family of core tables |g|<=1 with this constraint, uniform convergence and strictness give a uniform separation away from any fixed neighborhood of the pure parity tables. In a small uniform neighborhood of those tables, |g|<=1-epsilon/2, so every finite output R_m and its limiting counterparts are uniformly bounded away from zero. The preceding exponentially small moment error then gives C2 convergence in the fixed-dimensional space of core tables: differentiate R_m^alpha twice, use the positive lower bound, and use that derivatives of B_j are bounded multilinear polynomials. The limit has positive definite constrained Hessian at the pure parity table. Indeed its gap dominates the positive quadratic coefficient of G_alpha times E B_h^2-delta^(2h), because each remaining Jensen comparison is nonnegative. The latter deficit is a positive constant times the gap of E|P(Z)|^(2h). Its second derivative on any nonzero direction Q is bounded below by 2h E[|P(Z)|^(2h-2)|Q(Z)|^2]>0. Uniformity follows by compactness of the pure parity tables and directions on the unit sphere in the fixed core space.

Finally the finite power has zero gradient along the fixed-parity tangent space at the pure parity table: even sign reflections of the entire cube leave the power invariant and, because one tail coordinate can be reflected along with any one core coordinate, the induced action on core g fixes only its parity component. Thus on a uniform small neighborhood the finite Hessian and stationarity give strict optimality; outside it the uniform separation applies. This proves the finite comparison. The mathematical proof has not been independently reviewed or Lean-checked.

## Uniform finite-tail result at four rows and order 3/2

For h=4 and alpha=3/2 with fixed core dimension d, the finite-tail cutoff can be chosen **uniformly over every delta in [-1,1]**. The compact-interior argument above covers the middle range; here we address its two missing endpoint regimes. The conclusion remains a comparison only within the common-tail family, not over all inputs.

### A small core table, including the vanishing-parity regime

Write phi(r)=r^(3/2), A=6/D, B=(2-2 sqrt(6))/D, and C=(6 sqrt(6)-14)/D, where D=18+6 sqrt(6). On a fixed small norm ball of core tables (use the Euclidean norm with the uniform measure, shrinking the ball so that the sup norm is small also), set
```
b=1+T4 B4,  u=4T1 B1+6T2 B2+4T3 B3.
```
In this subsection B_j denotes the conditional core polynomial, while B without index denotes the single-column moment. All derivatives below are in the fixed finite-dimensional space of core tables. We claim, uniformly on a ball of radius r small enough, that the finite functional minus its limiting functional has the expansion, in C2 norm,
```
W_m-W_infty = 6 A^m E_core B1^2 + E_m,
||E_m||_{C2} <= C_d ( A^m r^2 + lambda^m ),  lambda < A.
```
The constants are independent of the tail length. To see this, take the Taylor expansion of phi(b+u) to second order about b. The base term differs from W_infty by O(C^m) in C2. For the linear term T1 and T3 cancel by tail reflection; T2 is zero unless T4=1, so its contribution is O(|B|^m), including derivatives. For the squared term, T2 cross products with T1 or T3 cancel; the T2 squared moment is [(2+2 sqrt(6)/3)/D]^m. The remaining squared moments of T1,T3 equal A^m. Replacing phi''(b) by phi''(1) changes each term of this group by O(A^m r^2) in C2: B4 has degree four, and the products B1^2, B1 B3, B3^2 have degree at least two. The mixed T1 T3 term with constant phi'' is (-A/3)^m. The T3 square has degree six in g and has size O(A^m r^4) in C2. The T1 squared term with phi''(1)=3/4 gives the displayed 6 A^m term. The third-order Taylor remainder and its two derivatives are bounded by a constant times (|T1|+|T2|+|T3|)^3 pointwise, since b and b+u are uniformly positive and all the core coefficient polynomials and their derivatives are bounded there. The three absolute third moments are at most [(4/D)]^m, [(2+2 sqrt(6)/9)/D]^m, and [(4/D)]^m respectively. All the exponential bases listed for the errors are strictly below A, apart from the terms already carrying r^2.

The quadratic form E_core B1^2 is positive definite on all core tables: its Walsh diagonal entries are powers of A, also allowing the constant mode. Hence for a sufficiently small fixed r, and then all sufficiently long tails, W_m-W_infty is strictly convex on that ball. Its restricted gradient at the parity table vanishes by the same symmetry as for W_m. Because W_infty is globally minimized by the parity table, strict convexity gives the comparison on the ball. The compact set of larger tables with sufficiently small |delta| is separated from their parity tables, so uniform convergence and the strict limiting comparison give the result off the ball.

### Near a deterministic parity face

For |delta| near 1 the constraint |g|<=1 implies sup_x |g(x)-sgn(delta) parity(x)| <= 2^d(1-|delta|). Work near either of these two corner tables. At finite m, on the interior of the table cube the Hessian in direction v is the escort average of
```
(3/4) (R'_m[v])^2 / sqrt(R_m) + (3/2) sqrt(R_m) R''_m[v,v].
```
Lower bound it by replacing the reciprocal in the nonnegative first term with min(K,1/sqrt(R_m)), smoothly interpreted only as a continuous capped function at R_m=0. For each fixed K the clipped quadratic form converges uniformly on the whole table cube and the unit sphere in core directions to its limiting two-sign average. Indeed R_m and its differentiated core polynomials differ from their leading T4 expressions by uniformly bounded multiples of sum_{j<4}|T_j|, and all scalar functions in the clipped formula are uniformly continuous on a compact range. T4 itself tends to an unbiased sign.

At a corner table the limiting B4 is a sign at every core count. On the half of the tail signs giving R_infty=0 the positive term contributes (3/8) K E_core (B4'[v])^2. This is a positive definite quadratic form times K. In polynomial form B4'[v] consists of the coefficients of 4 P^3 Q_v divided by positive fair output masses, and multiplication by the nonzero P^3 is injective. The second term is bounded on the unit sphere independently of K. Choose K large enough that the clipped limit is positive definite at both corners. By continuity and uniform convergence the finite Hessian is strictly positive on fixed neighborhoods of the corners throughout the interior of the cube, for all large m. Extend the convexity inequality to the closed cube by continuity. For |delta|<1 the parity table is stationary in the fixed-parity slice and lies in the interior. At |delta|=1 the constraint allows only the corner table itself. This proves the uniform finite extension. The mathematical proof has not been independently reviewed or Lean-checked.

## Arbitrary core baseline: remove the dependence for a linearly long tail

For h=4 and alpha=3/2, let the input density be
```
r(core) + parity(tail) g(core),   E_fair r=1, |g|<=r.
```
The core has d coordinates, with arbitrary marginal density r, and the tail has m>=14d+4 coordinates. Replacing this density by r(core) strictly increases output entropy unless g=0. Thus the comparison removes dependence of the tail on the core, without imposing uniformity, log-concavity or a fixed parity mean on the core. If the core itself is known to satisfy the fair adder bound, this implies the fair bound for the entire input. It also permits d to grow linearly with m. That conclusion is different from the fixed-parity comparison above, which preserves delta.

Let R_c be the core-only output density ratio to its fair adder output. Under the product fair escort, the full output ratio is R_c+u where
```
u = 4 T1 B1 + 6 T2 B2 + 4 T3 B3 + T4 B4.
```
Now B_j is the conditional expectation of a product of j core factors g and 4-j factors r. Let D=18+6 sqrt(6), A=6/D, B=(2-2 sqrt(6))/D, C=(6 sqrt(6)-14)/D. Per tail column E a_1^2=E a_3^2=A, E a_1 a_3=-A/3, E a_2=B, and E a_4=C. Reflection of a tail coordinate cancels the odd terms in E u, and prevents the odd part of u from interacting with its even part in E u^2. Therefore
```
E_tail u = 6 B^m B2 + C^m B4,
E_tail u^2 >= 16 (A^m-(A/3)^m)(B1^2+B3^2).
```
Both R_c+u and R_c lie in [0,2^(4(d+1))], because r<=2^d and |g|<=r. The tangent lower bound for phi(x)=x^(3/2), with a uniform quadratic correction, is
```
phi(R_c+u)-phi(R_c) >= (3/2) sqrt(R_c) u
                          + (3/8) 2^(-2(d+1)) u^2 .
```
Also sqrt(R_c)<=2^(2d) and |B2|,|B4|<=2^(3d)||g||_2^2, where the norm is for the fair core input: bound two g factors by ||g||_infinity<=2^(d/2)||g||_2 and all remaining factors by 2^d. Thus the absolute possible loss from the tangent term is at most (21/2) 2^(5d-m) A^m ||g||_2^2, using |B|,C<A/2.

To lower bound the gain let P_r,P_g be the signed core coefficient polynomials with the usual fair input normalization 2^(-d). Then B1, multiplied by the fair core output mass, is the coefficient table of P_r^3 P_g. As in the second-moment calculation above, the coefficient-square weights are at least 6^(-d/2) after extracting (256/D)^d. If M denotes the multiplicative Mahler measure (geometric mean of absolute value over the product of unit circles), its value on a multiaffine polynomial is at least the magnitude of each coefficient: for each variable the geometric mean of |a+bz| on the circle is max(|a|,|b|), so choose a coefficient and integrate one variable at a time. The coefficient L2 norm of any polynomial is at least its Mahler measure by Parseval and Jensen. It follows that
```
||coeff(P_r^3 P_g)||_2 >= M(P_r)^3 M(P_g) >= 2^(-4d)||g||_2,
E_core B1^2 >= (D sqrt(6))^(-d)||g||_2^2 >= 2^(-7d)||g||_2^2.
```
Here P_r has nonnegative coefficients of sum one, and its largest coefficient is at least 2^(-d); the largest coefficient of P_g has magnitude at least 2^(-d)||g||_2. The uniform quadratic gain is consequently at least 2^(-9d) A^m ||g||_2^2 for m>=1. For m>=14d+4 it strictly dominates the tangent loss as soon as g!=0. This proof is analytical; it has not been independently reviewed or Lean-checked.

## Removing near-full tail Walsh modes with no common intersection

The tail removal comparison has a multi-mode version. Let the nonnegative input density be r(core)+q(core,tail), where the conditional fair average of q on the m tail bits is zero, and each tail Walsh support of q omits at most k tail coordinates. No tail bit need occur in all the supports. Let N be the number of distinct nonzero tail supports (or use the upper bound sum_{j<=k} binom(m,j)). Set L=ceil(log_2(N+1)). For four inputs and order 3/2, if
```
m >= 16d+24k+5L+6,
```
replacing the tail by independent fair bits strictly improves the output entropy whenever q is nonzero. This permits both d and k to be positive sufficiently small fractions of m. There is no separate density or pointwise bound on q beyond nonnegativity of the input density. Lower or intermediate tail Fourier modes are not included.

Write q(x,z)=sum_S g_S(x) chi_S(z). The conditional expectation of the input density against chi_S implies |g_S(x)|<=r(x), since the input density is nonnegative. In particular r<=2^d and the input density is at most (N+1)2^d. Write U_j for the conditional product term with j input factors q and 4-j factors r, and u=4 U1+6 U2+4 U3+U4, in the previous comparison. The terms belonging to a tail support tuple S1,...,Sj have the output sign-reflection character S1 xor ... xor Sj. If j is odd this character omits at most jk bits; if j is even it contains at most jk bits. Since m>7k, odd terms have zero mean and are orthogonal to even terms in the tail fair escort. Thus E u^2>=16(E U1^2+2 E U1 U3).

Each distinct label in U1 is orthogonal in the tail to the others and contributes the scalar factor A^|S| >= A^m. Its core factor is the signed convolution P_r^3 P_(g_S) divided by the fair masses. The preceding Mahler bound therefore gives E U1^2>=2^(-7d) A^m ||q||_2^2, where the squared norm equals sum_S ||g_S||_2^2. In E U1 U3, each ordered tuple of four labels has at least m-4k common coordinates, each contributing E a1 a3=-A/3; all other moment factors have absolute value at most one. The product of core factors is bounded in absolute value by 2^(7d)||g_(S1)||_2||g_(S2)||_2: use the sup norm <=2^(d/2) times the fair L2 norm for one chosen g in each factor, and the bound 2^d for the other six entries. Cauchy–Schwarz over the labels gives
```
|E U1 U3| <= 2^(7d) N^3 (A/3)^(m-4k) ||q||_2^2.
```
Similarly in the weighted means E sqrt(R_c) U2 and E sqrt(R_c) U4, the column factors on the common support are B and C, respectively. Bounding two chosen g factors by their core L2 norms times 2^(d/2), the other two factors by 2^d and sqrt(R_c) by 2^(2d), gives
```
|E sqrt(R_c) U2| <= 2^(5d) N |B|^(m-2k) ||q||_2^2,
|E sqrt(R_c) U4| <= 2^(5d) N^3 C^(m-4k) ||q||_2^2 .
```

The numerical constants satisfy |B|,C<A/2, |B|>1/16, C>1/64, A/3>1/32. Hence the ratio of 2|E U1 U3| to the lower bound for E U1^2 is at most 2^(14d+1+3L-m+20k)<1/2 under the stated condition. The lower curvature bound from phi(x)=x^(3/2) on [0,2^(4d)(N+1)^4] gives a quadratic gain at least 3*2^(-9d-2L) A^m||q||_2^2. The cost of the tangent term is at most (21/2)2^(5d+3L+24k-m) A^m||q||_2^2. Our sufficient condition makes the former strictly larger. This is an analytic comparison, not independently reviewed or Lean-checked.

## Removing arbitrary sparse high-degree tail spectra

A further variant drops the near-full support condition. Keep the same arbitrary core baseline r and the nonnegative input r+q with no constant tail Fourier mode in q. Let s be the minimum degree of a nonzero tail Walsh mode, N their number, and L=ceil(log_2(N+1)). At four rows and order 3/2, independent fair replacement of the tail strictly improves the entropy when q is nonzero and
```
s >= 32d+10L+20.
```
This imposes no intersection, degree-band, affine-hyperplane or absence-of-relations hypothesis on the supports. It gives an alternative sufficient bound, not necessarily sharper than the preceding specialized bound.

Write T=sum_S A^|S| ||g_S||_2^2. The first-row term still satisfies E U1^2>=2^(-7d) T by tail orthogonality and the core Mahler bound. To control every cross term E U1 Uj, j=2,3,4, and every weighted mean E sqrt(R_c) Uj, a tuple of labels must have xor zero by tail reflection. At each coordinate its multiplicity l is 0, 2 or 4 (the total number of labels is at most five). A cross-term column moment with multiplicity 2 is A or B; with multiplicity 4 it is -A/3 or C. The corresponding mean moments are B and C. Thus the absolute moment bound at multiplicity 2 is A, and at multiplicity 4 it is A/2. Charge the first two tail labels selected for L2 estimates to this column. If v of those two labels occur there, the bound is at most
```
A^(v/2) 2^(-(l-v)/2)
```
because A<1/2. The product over columns charges A^(|S1|/2+|S2|/2) to the selected labels and a factor at most 2^(-s/2) to each remaining label. This argument includes repeated labels and is the reason a short additive relation need not be excluded. The j=1 weighted mean vanishes by its nonconstant tail character.

Use the same core sup bounds as above, selecting one g in each factor for cross terms, or two in the single factor for mean terms. Apply Cauchy–Schwarz to the selected label sums after the A charges. Each E U1 Uj is bounded by 2^(7d) N^j 2^(-s/2) T, and each weighted mean for j>=3 by 2^(5d) N^(j-1) 2^(-s/2) T. For j=2 in the mean, the labels must coincide, and |B|^|S|<=A^|S| 2^(-s), giving the stronger bound 2^(5d-s) T. In particular the common conservative bounds with N replaced by 2^L and exponents 4L (for cross) and 3L (for means) suffice.

The full squared increment can be bounded by retaining 16 E U1^2 and its cross terms with the rest; the square of the rest is nonnegative. Under the threshold, the total possible cross loss is less than half the first squared term, since its ratio is bounded by (11/2) 2^(14d+4L-s/2). As above the lower curvature correction is then at least 3*2^(-9d-2L) T. The tangent loss is at most (33/2)2^(5d+3L-s/2) T and strictly smaller. This proves the comparison with no odd/even split for the full square. The mathematical proof is analytical and not independently reviewed.

## Dense high-degree tails via a conditional atom bound

The spectral count N can be eliminated. A concrete sufficient condition for the same strict tail removal is
```
m>=1000,  d<=m/100,  s>=4m/5.
```
In particular, arbitrarily many tail Fourier modes are allowed. This is still a high-degree condition, not a statement about a generic input.

Given the core, the tail has fair marginals on every set of fewer than s coordinates. For t=floor((s-1)/2), the characters of degree at most t are orthonormal in its conditional law. At any target vertex z0 the square of their reproducing sum K(z)=sum_{|S|<=t} chi_S(z0) chi_S(z) has expectation J=sum_{j<=t} binom(m,j), and K(z0)=J. Nonnegativity therefore bounds the mass of that vertex by 1/J. This is a weighted atom form of the elementary orthogonal-array dimension argument, not an assumption of a uniform distribution on an array. For t>=.398m, the usual binomial entropy bound gives J>=2^(m H_2(.398))/(m+1)>=2^(.955m), since H_2(.398)>.965 and log_2(m+1)<=.01m for m>=1000. Hence the input density is bounded by kappa r, for kappa=2^(.045m), and Parseval gives ||q||_2^2<=kappa E r^2<=2^d kappa.

In the column moment charge from the previous subsection replace the leftover 2 by 3: at multiplicity two its moment is <=A and at multiplicity four it is <=A/3, with A<1/3. For l=2 or 4 and v<=2 selected occurrences, the bound is at most A^(v/2) 3^(-(l-v)/2). Define sequences on the tail cube's character group
```
a_S=A^(|S|/2)||g_S||_2,   b_S=3^(-|S|/2)||g_S||_2,
T=||a||_2^2,              beta=||b||_1 .
```
The xor-zero sum over tuples with two selected labels and l-2 other labels is bounded by ||a*a||_infinity beta^(l-2)<=T beta^(l-2), where the convolution is on this finite group. As before the core bound is 2^(7d) for cross terms and 2^(5d) for means: bound every remaining function by its core sup norm <=2^(d/2) times its own core L2 norm instead of replacing it by a uniform pointwise cap. The weighted U2 mean is bounded separately by 2^(5d-s) T using the coincident pair estimate. Consequently if beta<=1, the absolute cross loss in E u^2 is at most 88*2^(7d) beta T, and the tangent loss is at most (33/2)2^(5d) max(beta,2^(-s)) T.

From Cauchy–Schwarz in the label sum and the preceding density bound,
```
beta <= [2^d kappa sum_{j>=s} binom(m,j) 3^(-j)]^(1/2)
     <= 2^(-.243m),
```
where H_2(4/5)<.723 and log_2 3>1.58 were used. Thus the cross loss is less than half of 16 E U1^2. Since output ratios are at most (2^d kappa)^4, the positive curvature correction is at least 3*2^(-9d) kappa^(-2) T. It strictly exceeds the tangent loss: their ratio in the adverse direction is at most (11/2)2^(14d+.09m-.243m)<1 at the stated parameters. This proves the claim without a bound on N. The argument is analytic and not independently reviewed.

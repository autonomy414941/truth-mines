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

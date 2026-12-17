# Nine iid summands at order four thirds, all dimensions

For nine iid inputs with arbitrary common law on the binary n-cube, the coordinatewise integer sum has order-4/3 Rényi entropy at most that achieved by the independent fair cube. This is a slice of Gu's Conjecture 5.4. It also holds on a non-explicit open interval of orders containing 4/3. The result uses a zero-plus-four-phase complex evaluation and exact directional certification. Independent review is pending.

## Mean matching

Use b_k, pi_k, Z, c, K_l(k) and the normalized mean mu_k=c*b_k^(1/3) as in the companion six/seven-summand note, now with h=9. For j=1,...,4 put m_j=(-1)^j E_pi[K_(2j)]/binom(h,2j), and m_0=1. To obtain a nonnegative X with these moments, use a two-point quadrature for its size-biased law: its first three moments are m2/m1,m3/m1,m4/m1. Apply the quadratic-node construction from the companion note to these three numbers, getting nodes L<H and mass p at L. Undo size bias: let u=m1*p/L, v=m1*(1-p)/H, w=1-u-v. Put mass u,v,w at L,H,0 respectively. The verifier checks all masses strictly positive and 0<L<H<1. This reproduces m1,...,m4 and hence exactly the desired mean for phi_k(±i sqrt(X)). Weights pi_k are proportional to mu_k^4.

Let a_L,a_H,b_L,b_H be real and imaginary evaluation rows at i sqrt(L),i sqrt(H), interpreted entrywise on k. The two normalized even contrast directions are
sqrt(w*(u+v))*(1-(u*a_L+v*a_H)/(u+v))/mu,
sqrt(u*v/(u+v))*(a_L-a_H)/mu.
The odd directions are (sqrt(u)*b_L,sqrt(v)*b_H)/mu. Together with the normalized mean row these are obtained by an orthogonal coordinate change from the real Gram rows. Their pi-means vanish by the same binomial identity as in the six/seven note. Reflection fixes the even pair and reverses the odd pair.

## Directional quartic certificate

For unit directions in the even and odd planes let V,W denote the projected contrast variables. Reflection gives E[V^j W^k]=0 for odd k. Write Y,R for the even and odd magnitudes of a dual vector, with x its mean component. The deficit (x²+Y²+R²)²-E[(x+YV+RW)^4] is bounded below by
A*x²Y²+B*x²R²+C*Y⁴+D*Y²R²+E*R⁴-U*|x|Y³-V0*|xY|R²,
where A=2-6E[V²], B=2-6E[W²], C=1-E[V⁴], D=2-6E[V²W²], E=1-E[W⁴], U=4*|E[V³]|, V0=12*|E[VW²]|. The certificate checks C,D,E>0, A'=A-U²/(4C)>0, B>0, and V0<2*sqrt(BD)+2*sqrt(A'E). These suffice: first pay U|x|Y³ using C Y⁴+(U²/(4C))x²Y²; then B x²R²+D Y²R² and A' x²Y²+E R⁴ together pay V0|xY|R² by AM–GM. With strict inequalities the original deficit is strictly positive off the two mean poles on the real unit sphere.

The certificate fixes a floor B>=0.0008 from the strict directional odd second-moment bound 0.3332 via the two-by-two covariance matrix. The even second moments are below 0.08, also certified. For every other directional bound it covers the projective directions in each plane by (1,t)/sqrt(1+t²) and (t,1)/sqrt(1+t²) for -1<=t<=1. Independent sign reversals of each full vector do not affect the absolute-moment conditions. The resulting four two-parameter charts pass 1195, 107, 25717, 259 outward-integer interval boxes (total 27278). All roots are enclosed by integer arithmetic; printed decimals are summaries only.

The complex Gram is real by conjugation invariance, so the scalar dual bound extends to complex rows and tensorizes just as in the five and six/seven notes. For F=P^{*9} the evaluation is G^9 and E G=1. Jensen then yields the fair output power-sum lower bound (Z/2^12)^n, which at order 4/3 is the claimed entropy upper bound. The covariance bounds give strictly positive pole Hessian; away from the poles the strict gap and continuous quadrature parameters give the open interval by the same compactness argument as the companion notes.

## Why the same mean matching cannot cover eight summands at this order

For h=8 and order 4/3, compute m1,...,m4 by the identical Krawtchouk formula. A nonnegative X (indeed any real X with these moments) would give the positive semidefinite Hankel moment matrix (m_(i+j))_(0<=i,j<=2), because it is the Gram matrix of 1,X,X². The exact interval verifier gives determinant strictly below -2.1569e-9, ruling out every purely imaginary radius law that matches the required mean, not just the Radau construction. This is an obstruction to this particular proof method, not to the entropy conjecture for eight inputs; neither arity monotonicity nor a counterexample is claimed.

Reproduce the nine-row chart proof and eight-row determinant obstruction with node verify_nine_adder_four_thirds.js. This is an arithmetic certificate and analytic reduction, not a Lean proof.

# Fivefold binary adder: all dimensions on the order interval [4/3, 11/8]

Let P be any law on the binary n-cube, with arbitrary dependence between bits in a row. For five iid rows, their coordinatewise integer sum has Rényi entropy at most n times that of Bin(5,1/2) for every alpha in [4/3,11/8]. The uniform cube attains equality. This is a partial case of Gu's Conjecture 5.4; Gu's Remark 5.5 and Proposition 3.8 cover the endpoints 1 and 2, not this interval. TruthMines.ManyAdder treats orders below one, TruthMines.AdderCube handles three iid rows above one, and the separate four-row milestone on the shared board does not include five rows. The mechanism builds on the three-row complex-evaluation proof.

## The five-count kernel

Set q=alpha/(alpha-1), A=5^(alpha-1), B=10^(alpha-1), Z=2+10A+20B, and c=32/Z. Let
m2=c(2B-A-1)/16, m4=c(B-A)/4-m2, r^2=m4/m2 and rho=m2^2/m4.
Take u=0 with probability 1-rho and u=+/- ir with probability rho/2 each. The verifier checks that this distribution is well-defined. Define phi_k(u)=(1-u)^(5-k)(1+u)^k. For k=0,1,2, the real values a_k at ir are (1-10r^2+5r^4,1-2r^2-3r^4,(1+r^2)^2) and the imaginary values b_k, up to common sign, are r*(5-10r^2+r^4,(1+r^2)(3-r^2),(1+r^2)^2). Reflection gives the other three. The mean mu_k=(1-rho)+rho*a_k equals c*binom(5,k)^(alpha-1): the differences mu_2-mu_1=4(m2+m4), mu_2-mu_0=12m2-4m4 match the desired ones, and the binomial-weighted sum is 32 by the binomial theorem.

The real Gram rows for T f=sum f_k phi_k(u) are sqrt(1-rho)*1,sqrt(rho)*a,sqrt(rho)*b. An orthogonal change of basis gives the dual row mu_k*(x+y v_k+z w_k), with v_k=sqrt(rho(1-rho))*(a_k-1)/mu_k and w_k=sqrt(rho)*b_k/mu_k. Let pi_k=binom(5,k)^alpha/Z. It is proportional to mu_k^q. With this measure the means of v and w vanish: pi_k/mu_k is proportional to binom(5,k), and the same binomial sum of the evaluation vectors is constant. Moments odd in w vanish by reflection. It suffices to show E_pi|x+yv+zw|^q <= (x^2+y^2+z^2)^(q/2).

## An interval certificate for the scalar inequality

For a unit direction (Y,W) in the y,z-plane put L=Y v+W w, and let m_jk=E_pi[v^j w^k]. Compare both sides along (x,sY,sW). Values and first s-derivatives match at s=0. Their second-derivative comparison, after scaling by homogeneity to x^2+s^2=1, reduces to
E[L^2*|x+sL|^(q-2)] <= x^2/(q-1)+s^2.
Write lambda=(q-2)/2 in [0,1]. Weighted Lyapunov (or Hölder) and weighted AM–GM give the upper bound (1-lambda)E L^2 + lambda E[L^2(x+sL)^2]. Thus it suffices that the two diagonals and determinant of a 2x2 symmetric matrix be nonnegative. With t=Y^2, put
M2=m20*t+m02*(1-t),
M4=m40*t^2+6*m22*t*(1-t)+m04*(1-t)^2,
M3hat=m30*t+3*m12*(1-t).
The diagonal polynomials are D1=1/(q-1)-M2, D2=1-(1-lambda)*M2-lambda*M4, and the determinant is D1*D2-lambda^2*t*M3hat^2. The factor t uses E L^3=Y*M3hat. These formulae follow from x^2+s^2=1 and the vanishing odd moments. They also handle x=0 or s=0 by continuity. Nonnegativity of the second derivative difference now integrates twice to give the dual inequality.

The verifier encloses all seven moments on dyadic alpha intervals with 64-bit fixed-point and repeated integer roots. It asserts positivity of all three polynomials in t in Bernstein form, with exact downward-rounded de Casteljau subdivisions when needed. Both loops cover closed intervals, and every acceptance decision is integer. All 2,459 alpha boxes passed (maximum split depth 11). The dyadic starting box slightly overcovers alpha=4/3; the Lyapunov inference is only invoked on the claimed interval.

A secondary check at exactly 4/3 uses seven simple rational moment bounds and a direct quartic proof. The bounds are m20<1/20,m02<33/100,|m30|<1/25,|m12|<1/8,m40<1/25,m22<1/9,m04<21/50. In the quartic difference, the only terms needing compensation are at most (4/25)|x*y^3|+(3/2)|x*y*z^2|. These are bounded respectively by (2/25)(x^2*y^2+y^4) and (9/8)x^2*y^2+z^4/2, smaller than the corresponding diagonal terms. This is a separate author check of the overlap point, not an independent review.

## Sharp tensorization

The scalar dual inequality gives ||T||_(ell^alpha->L2)<=C=(sum_k mu_k^q)^(1/q). The complex Gram matrix is real by conjugation invariance. The bound extends from real to complex rows because the squared L2 norm splits into the real- and imaginary-part contributions, and ||Re f||_alpha^2+||Im f||_alpha^2<=||f||_alpha^2 follows from the triangle inequality in ell^(2/alpha). Tensorize over coordinates by the triangle inequality in L^(2/alpha), exchanging the L2 and ell^alpha mixed norms in the required direction. This yields ||T^(tensor n)F||_2<=C^n||F||_alpha.

For F=P^{*5}, the evaluation factors multiplicatively, so T^(tensor n)F=G^5 where G is the multilinear evaluation of P using (1-u_j,1+u_j) and iid u_j. Then E G=1 by symmetry, so Jensen gives (E|G|^10)^(1/2)>=1. Thus sum F^alpha>=C^(-n alpha)=(Z/32^alpha)^n, exactly the power sum for fair iid columns. This proves the stated entropy inequality.

Reproduce with node verify_five_adder_closed_interval.js and node verify_five_adder_four_thirds_moments.js. These are arithmetic checks accompanying an analytic proof; independent review is pending.

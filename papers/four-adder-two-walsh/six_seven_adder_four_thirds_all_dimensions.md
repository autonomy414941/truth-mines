# Six and seven summands: four-thirds Rényi entropy in all dimensions

For h=6 or h=7, any dimension n, and any iid law P on the binary n-cube, the coordinatewise integer sum of h rows has Rényi entropy at order 4/3 at most n times that of Bin(h,1/2). Equality is attained by uniform P. This proves these two slices of Gu's Conjecture 5.4. The argument extends the complex-evaluation route used in TruthMines.AdderCube and the companion five-summand note, but uses four nonzero phases, not a zero-plus-two-phase kernel. The small proof certificate is exact integer arithmetic; independent review is pending.

## Moment matching by a two-atom quadrature

Let b_k=binom(h,k), Z=sum b_k^(4/3), pi_k=b_k^(4/3)/Z, c=2^h/Z. Define K_l(k) as the coefficient of u^l in (1-u)^(h-k)(1+u)^k. Under k~Bin(h,1/2), these polynomials have inner products E[K_l K_j]=1[l=j]*binom(h,l): write K_l as the sum of products of l distinct independent fair signs, then average products. In particular they form a basis.

The prescribed mean vector mu_k=c*b_k^(1/3) has coefficients E_pi[K_l]/binom(h,l) in that basis. Odd l vanish by reflection. Set m_j=(-1)^j*E_pi[K_(2j)]/binom(h,2j) for j=1,2,3, and m_0=1. We seek u=+/-i sqrt(X), with signs fair and independent of a nonnegative X with these moments. Put
s=(m3-m1*m2)/(m2-m1^2), t=s*m1-m2.
Let L,H be the roots of x^2-s*x+t, L<H. An X on {L,H} with probability rho=(H-m1)/(H-L) at L has mean m1, and its pointwise quadratic relation gives second and third moments m2,m3 by the definitions of s,t. The verifier checks distinct roots, 0<L<H<1 and 0<rho<1. Since h is six or seven, these are all required even moments. Thus E phi_k(u)=mu_k for phi_k(u)=(1-u)^(h-k)*(1+u)^k.

## Four-phase dual comparison

Let a_k(X), b_k(X) be the real and imaginary parts of phi_k(i sqrt(X)). The real Gram rows for T f=sum f_k phi_k(u) are the real and imaginary rows for each of L and H, scaled by sqrt(rho) and sqrt(1-rho), respectively. An orthogonal change of basis in the two-dimensional real part selects the mean row mu and an orthogonal line. The dual normalized linear form is x+y v_k+z·w_k, z in R^2, with
v_k=sqrt(rho(1-rho))*(a_k(L)-a_k(H))/mu_k,
w_k=(sqrt(rho)*b_k(L),sqrt(1-rho)*b_k(H))/mu_k.
Weights for the dual fourth-power average are pi. Both means vanish: pi_k/mu_k is proportional to b_k, and the binomial sum of phi_k is the constant 2^h. Reflection makes v even and w odd, so odd products in w also vanish.

For any unit z direction write w=z·w_k (scalar). Uniformly in this direction, the verifier checks
E[v²]<7/100, |E[v³]|<3/50, E[v⁴]<1/10,
E[w²]<333/1000, |E[v w²]|<31/200, E[v² w²]<19/100, E[w⁴]<12/25.
For the quadratic directional bounds it checks the two-by-two matrices via exact interval determinants. For the fourth it covers the projective directions (1,t),(t,1), -1<=t<=1, proving positivity of (12/25)(1+t²)²-E[(w_1+t w_2)^4] and its reciprocal chart. The successful adaptive chart counts were (13,1,1,1) for six and (25,1,1,1) for seven. The coefficients are computed with outward scaled integers and integer roots.

Let R=||z||. The fourth-power deficit, (x²+y²+R²)²-E[(x+yv+z·w)^4], is at least
1.58*x²*y²+.002*x²*R²+.9*y⁴+.86*y²*R²+.52*R⁴
-.24*|x*y³|-1.86*|x*y|*R².
These decimal constants are exact rationals. The cubic term .24*|x*y³| is at most .04*x²*y²+.36*y⁴. The two terms .002*x²*R²+.86*y²*R² pay at least .08*|x*y|*R² by AM–GM. The remaining 1.78*|x*y|*R² is paid by 1.54*x²*y²+.52*R⁴ since 1.78²<4*1.54*.52. This proves the dual inequality, with a strict gap off the two mean poles on the real unit sphere. Hence ||T||_(ell^(4/3)->L2)<=||mu||_4.

## Tensor and scope

As in the five-summand proof, conjugation invariance makes the Gram matrix real; the norm bound extends from real to complex rows by the ell^(2/alpha) triangle inequality for real and imaginary parts. The L^(2/alpha) mixed-norm inequality then tensorizes the one-coordinate norm. For F=P^{*h} the evaluated convolution is the h-th power of the multilinear evaluation of P, whose expectation is one. Jensen gives L2 norm at least one and hence sum F^(4/3)>=(Z/2^(4h/3))^n, precisely the fair binomial value. Since alpha>1 this yields the asserted upper entropy bound.

The strict pole Hessian (the second moment of every non-mean direction is strictly less than 1/3), strict gap away from the poles, and continuous quadrature parameters also extend to some open order interval around 4/3 by the same compactness and second-derivative argument. No explicit width or assertion for h>=8 is made here. Gu's Shannon and collision endpoints and the broader below-one theorem in TruthMines.ManyAdder do not supply these slices.

Reproduce with node verify_six_seven_adder_four_thirds.js. Printed chart counts are summaries; acceptance uses exact integers. The argument is not Lean-verified.

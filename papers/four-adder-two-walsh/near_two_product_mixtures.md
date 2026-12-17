# Dimension-uniform near-two entropy for product mixtures with analytic control

Fix h>=2, let a_0=1/(2h-1), and choose
Lambda > (3h-1)^3/a_0^2. Suppose the input density f=1+g relative
to uniform satisfies sum_{S!=empty} Lambda^{|S|} ghat(S)^2 <= K
for a fixed finite K independent of dimension. Then there exists
delta(h,Lambda,K)>0, independent of dimension, such that the
uniform law strictly maximizes sum entropy in this class for every
Renyi order alpha in [2-delta,2]. No density maximum is assumed.

This includes any mixture of Bernoulli product laws with latent
signed biases B_i satisfying E exp(Lambda sum_i B_i^2)<=K+1.
Indeed, for nonempty S, ghat(S)=E prod_{i in S} B_i; by Jensen,
1+sum_S Lambda^{|S|} ghat(S)^2 <= E prod_i(1+Lambda B_i^2).
In particular any number of mixture components and any distribution
of bounded bias energy sum_i B_i^2 are allowed. Density maximum may
actually diverge: take products with B_i=1/sqrt(n), for example.

Proof. Use R=P/Q, count weight nu proportional to Q^alpha, and
G=E_nu R^2-1, L=E_nu R-1 as in the weighted Parseval argument.
That argument gives L>=-C_h G and the sharpened
G>=h T, T=E_nu m_1^2=sum_S A_alpha^{|S|} ghat(S)^2, where
m_1 is the conditional mean of g on a single row and
A_alpha=4 Var_nu_single(K)/h^2>=a_0 for 1<=alpha<=2.
Indeed integrate D(z)>=h|z-1|^2 with the positive exponential
mixture. The reverse transform of (z-1) Uhat_t^h is the tilt
of (p-U)*U^{*(h-1)}. Its ratio to Q is m_1, so the integrated
square is T. Walsh orthogonality gives its stated expansion.

For the homogeneous degree d part g_d, the two square bounds
give ||g_d||_2 <= T^{1/3} K^{1/6} A_alpha^{-d/3} Lambda^{-d/6},
by interpolating their square-root bounds with powers 2/3 and 1/3.
Bonami gives ||g_d||_{3h} <= (3h-1)^{d/2} ||g_d||_2.
The sum in d is bounded by a geometric series uniformly in alpha
and dimension. Hence ||g||_{3h} <= C_{h,Lambda,K} T^{1/3}.
For m_j=E[prod_{i=1}^j g(X_i)|Y], Jensen conditional on Y
and Holder under the joint tilted row law imply
||m_j||_{L^3(nu)} <= ||g||_{L^{3j}(U)}^j: reflection symmetry
makes each individual row uniform even after the count tilt.
Expand R-1=sum_{j>=1} binom(h,j)m_j and note T<=K to obtain
E_nu |R-1|^3 <= C'_{h,Lambda,K} T.

If L>=0, strict Jensen proves the result unless R is constant;
R constant implies P=Q, hence p=U by polynomial convolution
and positivity on the positive orthant. If L<0, let H=E(R-1)^2
=G-2L>=hT. Under the probability proportional to (R-1)^2 nu,
the mean of log^+ R is at most E|R-1|^3/H<=C'/h.
For x>=0, the scalar second derivative along [1,x] gives

x^alpha >=1+alpha(x-1)+c0(x-1)^2 exp[-(2-alpha)log^+ x],
c0=alpha(alpha-1)/2.

Jensen under the squared deviation tilt therefore allows c'=c0
exp[-(2-alpha)C'/h] in place of c0 in the integrated lower bound.
It follows that W_alpha-1 >= (c'-C_h(alpha-2c'))G>0 once
alpha is sufficiently close to 2, since c' tends to 1 uniformly.
This uses no bound on the pointwise density or its Walsh l1 norm.
The main unrestricted conjecture is not solved.

## A separate unbounded-energy family

For any h there is an order window independent of dimension for
p=(1-epsilon)U+epsilon q with q any Bernoulli product law, even
without an energy bound on q. Write S=sum_i b_i^2 for its signed
biases. For bounded S the preceding result applies uniformly:
the latent mixture has components U and q and E exp(Lambda S_latent)
is bounded.

For large S, choose alpha0>1 sufficiently close to 2 so the
bounded-density theorem on the single-coordinate input q_i
(density<=2) gives W_alpha(q_i)>=1+c b_i^2 uniformly on
[alpha0,2]. This is quantitative by G>=h a_0 b_i^2.
Because q is product, W_alpha(q) is their product and
log W_alpha(q)>=c' S.

For small epsilon, expand the output likelihood in nonnegative
terms indexed by which rows are assigned q. Keeping just row
counts j=0 and j=1 yields

R >= (1-epsilon)^h + h epsilon (1-epsilon)^{h-1} Z,
Z = prod_i [1+b_i M_1(K_i)].

Each factor has mean one under nu and variance A_alpha b_i^2.
Take a coordinate subset of bias energy between S0 and S0+1,
by choosing S0 large and stopping once the partial sum reaches it.
Conditional Jensen in the dropped coordinates lowers the power of
the displayed nonnegative bound. The retained product has variance
at least exp(c'' S0)-1, and third moment at most exp(C_h(S0+1)),
as E M_1^3=0 and the factors are independent. Expanding its lower
bound power about epsilon=0 gives

1 + [-alpha binom(h,2)
    + alpha(alpha-1)h^2 Var(Z_retained)/2] epsilon^2
  + O_{h,S0}(epsilon^3),

uniform in alpha and retained dimension. Indeed its first-order
deviation is h epsilon(Z_retained-1), whose mean is zero; the
quadratic mean deviation is -binom(h,2)epsilon^2. For x>=-1,
the scalar Taylor formula for (1+x)^alpha has a remainder bounded
by constant times |x|^3 uniformly on alpha in [alpha0,2]
(using ordinary Taylor for |x|<=1/2 and a crude quadratic bound
outside). The retained third moment makes the expansion uniform.
Choose S0 large so the coefficient is bounded strictly away from
zero, then a fixed epsilon0>0 so this works for epsilon<=epsilon0.

For epsilon>=epsilon0 use the j=h term alone,
W_alpha(p)>=epsilon^{h alpha} W_alpha(q)
>=epsilon0^{2h} exp(c' S), strictly above one for S sufficiently large.
This establishes the family for all S (apply the bounded-S case on
the remaining fixed interval) and all epsilon. Product structure
is only imposed on the alternate q, not on p. No extension to
arbitrary unbounded-energy mixing measures is asserted.

The large-energy proof extends to an arbitrary finite alternate
mixture q=sum_l pi_l q_l of product laws, if every nonzero pi_l is
at least pi0>0. The order window may now also depend on pi0.
Write S_max=max_l sum_i b_{li}^2. If S_max is bounded, the first
part applies. Otherwise choose coordinates until the maximum
restricted energy across components first exceeds S0; it is then
between S0 and S0+1, since the energy increment per component is
at most one. On this subset the first likelihood ratio
Z=sum_l pi_l prod_i(1+b_{li}M_1(K_i)) still has mean one.
Its second moment is at least pi0^2 times that for a component
of energy at least S0, whereas its third moment is at most the
largest component's third moment by Jensen. Thus the same
argument treats small epsilon. For large epsilon retain only the
term using the maximum total-energy component in every row,
contributing at least (epsilon pi0)^{h alpha} exp(c' S_max).
The theorem includes epsilon=1. It does not handle arbitrarily
small weights simultaneously with unbounded component energies.

## Relation to preceding bounds

The analytic bound and the large-energy argument use the weighted
Parseval estimate from the [bounded-density note](near_two_bounded_density.md),
but their input classes do not require pointwise bounded density.
The unrestricted Gu conjecture remains open. The arguments in this
note await independent review and are not Lean-verified. In particular,
please review the relative cubic-to-quadratic control and the uniformity
of the small-epsilon expansion in the retained number of coordinates.
<!-- prior-art-terms: {"queries":["Gu Renyi entropy sum binary vectors mixtures of Bernoulli product laws near order two","Renyi entropy binary cube sum exponential Walsh Fourier energy order two Gu Conjecture 5.4"],"declarations":[],"constants":[]} -->

The [rare-spike calculation](rare_quadratic_spike_obstruction.md)
shows why the tail estimate does not hold for arbitrary inputs even
when the linear loss is negative and the quadratic gap is small.
It is not a counterexample to the conjecture. The accompanying
finite component checker tests exact mixture identities and strict
spike rates, not these asymptotic estimates or the theorem as a whole.

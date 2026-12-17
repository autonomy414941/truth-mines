# The Gaussian weight limit and a necessary shape for exchangeable counterexamples

Work at four summands and order alpha=3/2. The Gaussian exchangeable
weight functional is minimized uniquely by the standard Gaussian
weight law, **among all probability measures**, without log-concavity,
reflection symmetry, or a Gaussian-mixture assumption. Consequently,
if a sequence of exchangeable binary inputs of increasing dimension
violates the finite entropy conjecture, its standardized Hamming-weight
laws must converge weakly to the standard Gaussian. The finite conjecture
does not follow from this statement: a weak Gaussian limit allows
oscillations on the microscopic lattice and gives no strict limiting
gap.

## Definition and sharp Gaussian inequality

Write h=4, let A=1-sqrt(2/3), B=(hA-1)/(h-1), tau=1-B, and let Q be
the centered h-dimensional Gaussian with diagonal covariance 1 and
off-diagonal B. In particular S=sum of its coordinates has variance
h^2 A. Write phi_v for the one-dimensional centered Gaussian density
of variance v. For a target probability measure mu on the line let

    g(dx) = [phi_tau(x)/phi_1(x)] mu(dx),      F = g^{*h}.

With the value infinity if F is not locally finite or has a singular part, define

    W(mu) = int (F(s)/phi_(h tau)(s))^alpha phi_(h^2 A)(s) ds,

where F(s) is the density whenever it exists. This is exactly the
Gaussian weight functional in the companion exchangeable note:
the reference density of Q is the product of phi_tau on the h inputs
times phi_(h^2 A)(S)/phi_(h tau)(S). In particular W(gamma_1)=1.

We prove W(mu)>=1 by sharp Hausdorff–Young on the line, not by an
OU score argument. Put d=alpha/(2h tau)-1/(2h^2 A)>0.
Indeed the count relation gives
B+(alpha-1)A=(11A-2)/6>0, equivalent to 2/3<(9/11)^2.
Thus W is a fixed positive constant times
int F(s)^alpha exp(d s^2) ds. The weight is E exp(alpha T s)
for T Gaussian of variance 2d/alpha^2. For the derivation one can
first truncate g to compact support, allowing it to have mass
less than its original mass.

Let q=alpha/(alpha-1), p=h alpha, and define
G(z)=int exp(z x) g(dx), G0(z)=exp(tau z^2/2),
H(z)=G(z)/G0(z). For real t the transform of exp(t s) F(ds)
at Fourier frequency u is G(t+iu)^h.
[Beckner's sharp Hausdorff–Young inequality](https://doi.org/10.1073/pnas.72.2.638),
with equality for Gaussians, applies for every t. Divide this
inequality by the exact equality for g0=phi_tau and absorb its
positive t-tilt amplification into the outer Gaussian density.
The resulting normalized bound is

    W(mu) >= E_T' ( E_U |H(T'+iU)|^(h q) )^(alpha/q),

where T',U are independent centered Gaussians of variances

    v_T = (alpha h A-tau)/(alpha h tau^2),
    v_U = 1/(h q tau).

For clarity, the Gaussian Fourier factor before outer averaging is
exp(h alpha tau t^2/2) times the constant at t=0; multiplying it by
the density of T normalizes exactly to T'. The Gaussian Fourier
measure in u is proportional to exp(-h q tau u^2/2).
Consequently these constants are the same as for W(gamma_1)=1.

The complex Gaussian Z=T'+iU satisfies
v_T-v_U=-(tau-1)/tau^2. Computing the two real Gaussian integrals gives

    E exp(Z x-tau Z^2/2)
          = sqrt(tau) exp(-(tau-1)x^2/(2 tau)).

By the definition of g this implies E H(Z)=1 for the untruncated
probability measure. For compact truncations the right side is
instead the mass of the truncated mu. The exchanges of integration
are valid for compact truncations, since tau v_U<1. The mixed-norm
bound controls E|H|^p uniformly for truncations: h q>=p and apply
Lyapunov inside the expectation. If W is finite, F has finite
exponential moments of every real order by Hölder against the
strictly growing Gaussian weight, and then so does g. Hence G is
entire and compact truncations converge pointwise. Their uniform
Lp bound for p>2 justifies passage in the complex mean; the power
integrals converge monotonically. If W is infinite the conclusion
is immediate.

Lyapunov in U and Jensen in T' now give the useful quantitative bound

    W(mu) >= (E|H(Z)|^2)^(p/2)
          = (1+E|H(Z)-1|^2)^(p/2) >= 1.

If W=1 then H=1 almost everywhere for a measure of full support
on the complex plane; continuity makes this identity everywhere.
Thus G=G0, whose Fourier restriction identifies g=phi_tau and
mu=gamma_1. The same Gaussian inequality holds for any number of
summands and 1<alpha<=2 when alpha h A>tau, with the appropriate
A,B, and the proof works in higher fixed Euclidean dimension
by the corresponding Gaussian and Fourier products.

## A moment form of the Gaussian stability bound

Let ell=tau^2(v_T+v_U)=A-tau/12>0 at the stated parameters,
and let He_j be the probabilists' Hermite polynomial. The previous
L2 deficit lower-bounds the explicitly weighted moment deficit:

    E|H(Z)-1|^2 >= sum_{j>=1} ell^j |int He_j d mu|^2 / j!.

Indeed define polynomials P_j by
exp(t tau z+(tau-1)t^2/2)=sum_j P_j(z)t^j/j!.
The complex Gaussian mean calculation gives
E[P_j(Z) conjugate(P_k(Z))]=delta_(j,k) j! ell^j.
To compute the Fourier coefficient of H in this family, insert
the Gaussian generating function with conjugated z into the
integration defining H. For a point x of mu, the two real
Gaussian integrals give exp(ell t x-ell^2 t^2/2).
Equivalently, under the quadratic exponential tilt
exp(-tau Z^2/2) the complex covariance entries for
(Z,conjugate Z) are
d_c/(1+tau d_c), c_c/(1+tau d_c), and
d_c-tau c_c^2/(1+tau d_c), respectively, with
d_c=v_T-v_U and c_c=v_T+v_U; substitution cancels the
x^2 weight and yields the stated generating identity.
Hence E[H(Z) conjugate(P_j(Z))]=ell^j int He_j d mu.
Apply Bessel's inequality to H-1. Compact truncation justifies
the calculations first; for finite W the uniform L^p bound
with p>2 permits passage against these Gaussian polynomials
by Holder, and g has all real exponential moments as above.

## Transfer for arbitrary weak limits of exchangeable weight laws

For an exchangeable input in dimension n, let mu_n be the law of
X=(2K-n)/sqrt(n) when K is its input Hamming weight. Suppose mu_n
converges weakly to mu. Under the fair count escort T_0, write K_i
for the four row weights and put X_i=(2K_i-n)/sqrt(n). Let nu_n be
the T_0 law of sum_i X_i, and define finite measures l_n on
that sum by

    int psi d l_n
      = E_(k_i independent with the input weight law)
          [ psi(sum_i (2k_i-n)/sqrt(n))
            Pr_T0(K_i=k_i for all i) / prod_i Pr_fair(K_i=k_i) ].

Independent fair rows conditioned on the full count output have
the same conditional law as T_0. Thus the conditional expectation
of the four-adder likelihood ratio given the total is
d l_n/d nu_n. Conditional Jensen plus Holder means that its true
normalized power W_n obeys, for each nonnegative compactly supported
continuous psi,

    W_n^(1/alpha) >= int psi d l_n / (int psi^q d nu_n)^(1/q).

On compact sets of the standardized h-vector, the ratio in l_n
converges uniformly to phi_Q(x)/prod_i phi_1(x_i) by the usual
multivariate lattice local limit computation. The single-column
escort puts positive mass on the full binary cube, whose support
differences generate the full lattice. Fourier inversion near zero
scales to its nondegenerate Gaussian characteristic function with
the uniform shifted phase; away from zero the contribution is
exponentially small. The same calculation for independent fair
rows supplies the denominator and cancels the common lattice-cell
factor (2/sqrt(n))^h. This is the compact shifted version of the
local estimate in the Hamming-layer proof. Also nu_n converges
weakly to phi_(h^2 A) ds by the ordinary CLT.

First insert compact cutoffs on the h-vector in the nonnegative
numerator of the test bound. Weak convergence of mu_n^tensor(h),
the compact uniform ratio convergence, and then monotone removal
of the cutoffs yield a limit infimum numerator at least int psi
against the sum pushforward of

    [phi_Q(x)/prod_i phi_1(x_i)] mu^tensor(h)(dx).

That sum pushforward is exactly (phi_(h^2 A)/phi_(h tau)) F as a
measure. Supremizing the Holder tests therefore gives
liminf W_n >= W(mu), also when singular measures make this
infinite. In particular every nonstandard weak limit forces
the finite strict entropy comparison eventually.

## Tightness for hypothetical counterexamples

Use the [mixed Hamming-layer bound](constant_weight_four_adder.md).
In its notation put a_t=p_t exp(-n(F(1/2)-F(theta_t))). It gives
W_n>=sum_t v(t)^alpha a_t^(1-alpha), where v is the input total
layer weight law. For an event E of total weights Holder gives
v(E)<=W_n^(1/alpha) a(E)^((alpha-1)/alpha).
The uniform quadratic F gap and the local bound p_t<=C/sqrt(n)
when theta_t stays in a fixed interior interval imply

    sum_{|t-hn/2|>=R sqrt(n)} a_t <= C exp(-c R^2)

with uniform positive constants. In the interior this follows
by summing a Gaussian tail on the scaled lattice; off the
interior use p_t<=1 and the fixed linear-in-n rate gap. Outside
the support there is nothing to estimate, so the latter bound
also has the stated R form.

If W_n<=1, the standardized sum is therefore tight with
uniform Gaussian tail bounds. Since the input weights are
independently sampled with the same law, the event that all h
standardized weights exceed R forces their sum to exceed hR;
use the analogous one-sided event at -R. Taking the hth root
bounds each standardized input tail uniformly, hence mu_n
is tight. Every subsequential limit must be the standard
Gaussian by the sharp functional inequality and the liminf
transfer above. Consequently the whole hypothetical
counterexample sequence has that weak limit. This does not
resolve sequences with a Gaussian weak limit; an additional
microscopic or quantitative finite argument is required.

## Scope and prior work

[Gu](https://arxiv.org/abs/1809.07364), Conjecture 5.4, concerns
the full finite binary problem, not the above Gaussian limit.
The previous [log-concave exchangeable argument](gaussian_logconcave_exchangeable.md)
assumed a monotone score; neither it nor the weak product-mixture
result covers arbitrary probability measures in the weight
limit. The Fourier ingredient here is Beckner's classical
sharp result. The new steps are the exact complex Gaussian
calibration and the finite weak-limit reduction for all
hypothetical exchangeable counterexamples. The argument is
analytic and awaits independent review, not Lean verification.

<!-- prior-art-terms: {"queries":["Gu four-adder Gaussian exchangeable Hamming weight Renyi sharp Hausdorff Young complex Gaussian weighted convolution limit"],"declarations":[],"constants":[]} -->

## Lattice phases of a hypothetical counterexample

The weak-limit reduction can exclude all persistent lattice
frequencies, not just non-Gaussian macroscopic weight shapes.
Suppose W_n<=1 along an exchangeable sequence as above. Let K_n
have its actual input layer law and X_n=(2K_n-n)/sqrt(n).
If theta_n are angles with

    sqrt(n) dist(theta_n,2 pi Z) -> infinity,

then for every bounded continuous test psi on the line,

    E[psi(X_n) exp(i theta_n K_n)] -> 0.                     (2)

In particular for each fixed modulus m the joint law of
(X_n, K_n mod m) converges to standard Gaussian times independent
uniform residues. Also the unscaled input characteristic
function approaches the fair binomial characteristic function
uniformly on the whole torus.

### The weighted output actually converges in variation

Use the measures l_n and nu_n from the weak-limit argument, and
write F_n=d l_n/d nu_n. Conditional Jensen gives
int F_n^alpha d nu_n<=1. Using constant test and positive compact
cutoffs in the local limit computation, the Gaussian weak limit
of the input implies liminf l_n(total)>=1, since the limiting
Gaussian likelihood is one. Holder gives l_n(total)<=1, so
l_n(total)->1. Consequently

    int [F_n^alpha - 1 - alpha (F_n-1)] d nu_n -> 0.

The integrand is nonnegative. On |F_n-1|>=epsilon it
dominates c_epsilon |F_n-1|^alpha by scalar strict convexity
and its asymptotic ratio at infinity. On the complementary set
the desired integral is at most epsilon^alpha. Hence F_n->1
in relative L^alpha and in particular l_n-nu_n tends to zero
in total variation.

Under the fair total law nu_n, tests
psi((2t-hn)/sqrt(n)) exp(i theta_n t) tend to zero at the
frequencies in (2). For an exponential psi of the scaled
variable this follows directly from the per-column
characteristic function raised to the nth power: its modulus
is bounded by exp(-c dist(theta,2 pi Z)^2) by full integer
support. A fixed scaled frequency changes theta_n by O(1/sqrt n).
For smooth compactly supported psi its integrable Fourier transform
allows dominated convergence in the Fourier inversion integral.
Gaussian tightness then extends this to bounded continuous psi.
The variation bound transfers the result to l_n.

### Recover the input phase from the sum

Along any subsequence choose a further weak limit of
(X_n, exp(i theta_n K_n)) on the line times the unit circle.
The first marginal is already standard Gaussian. Let eta(dx)
be the complex first-phase-moment measure of this limit.
Its absolute variation is bounded by standard Gaussian.
On a compact standardized h-row set, the same uniform local
limit ratio as in the previous section tends to
phi_Q/prod phi_1. The complement has arbitrarily small l_n
mass after a sufficiently large cutoff, because l_n(total)->1
and the limiting compact-cutoff masses increase to 1.
With such cutoffs, weak convergence in the extended space
therefore allows passage to any bounded continuous sum test
multiplied by the product of the phases.

The preceding weighted-output oscillation bound says that
this complex sum pushforward is zero. But its explicit
formula is the positive Gaussian ratio
phi_(h^2 A)/phi_(h tau) times the h-fold convolution of the
finite complex measure [phi_tau/phi_1] eta. The latter is
finite because |eta|<=gamma_1. Taking its characteristic
function shows its hth power is zero at every frequency,
so the measure itself and hence eta vanish. This proves (2)
along every subsequence.

Fixed residues now follow from the finite character
decomposition. For the uniform characteristic comparison,
any failure would provide a sequence of testing angles. On
subsequences with bounded scaled distance from zero, weak
Gaussian convergence and tightness give comparison with
the fair binomial after removing the common centering phase.
On subsequences with scaled distance tending to infinity,
both characteristic functions vanish. This contradiction
proves the supremum comparison.

This does not show variation convergence of the input layer
probabilities: uniformly vanishing Fourier errors can coexist
with many small oscillations. For example multiplying each
fair mass by either 1+delta or 1-delta independently with equal probability, and normalizing, gives examples with total variation
tending to delta/2 but uniform characteristic error
O(n^(-1/4) sqrt(log n)). The latter follows from the
Rademacher exponential tail bound, sum of squared fair masses
O(n^(-1/2)), and a polynomial-size angle net using the
O(n) derivative bound. Such examples exhibit a limitation
of the necessary condition, not entropy counterexamples.
The analytic phase argument above is not an independent
review or a proof for arbitrary finite exchangeable inputs.

<!-- prior-art-terms: {"queries":["Gu four-adder Renyi exchangeable counterexample lattice Fourier phase weight modular on Hamming layers Gaussian limit"],"declarations":[],"constants":[]} -->

## Transverse weights and integrated lattice rigidity

The scalar mixed-layer argument can retain a strictly positive
transverse contribution. In combination with the Gaussian-limit
equality condition this yields integrated, not just pointwise,
lattice control for a hypothetical exchangeable counterexample.
As above, no finite counterexample is constructed.

### A finite transverse gain in the stable capacity bound

Use the setup of the [mixed-layer bound](constant_weight_four_adder.md)
and the same a_j=sqrt(binom(4,j)). Write p_i=z_i/(1+z_i),
and overbars for the arithmetic mean of row biases. Let delta0=3-sqrt(6).
The sequence a_j+(delta0/2) j^2 is concave (check its three
second differences). Hoeffding's fixed-mean binomial comparison
therefore strengthens the expected coefficient inequality to

    E a_(Poisson-binomial(p_i)) - E a_(Bin(h,p_bar))
          >= (delta0/2) sum_i (p_i-p_bar)^2.

The second-moment difference is exactly the sum on the right
without delta0/2. Since both expectations are <=sqrt(6), the
difference of logarithms is at least
c_p sum_i (p_i-p_bar)^2 with c_p=delta0/(2sqrt(6)).

The KL Jensen difference
J=sum_i D_KL(theta_i||p_i)-h D_KL(theta_bar||p_bar)
has the exact decomposition into h theta_bar times the
divergence of the row distribution proportional to theta_i
against that proportional to p_i, plus h(1-theta_bar) times
the analogous complementary divergence. If p_bar<=1/2,
take e_i=(1-theta_i)-(1-theta_bar)(1-p_i)/(1-p_bar).
Pinsker on the complementary term gives J>=sum_i e_i^2/(2h),
and the coefficient (1-theta_bar)/(1-p_bar) is at most 2.
Thus sum_i(theta_i-theta_bar)^2 <=
2 sum_i e_i^2+8 sum_i(p_i-p_bar)^2.
For p_bar>=1/2, use the affirmative term instead with coefficient
theta_bar/p_bar <=2. The theta_bar endpoints have no transverse
deviation. Thus the joint gain above the scalar bound is at
least c_* sum_i(theta_i-theta_bar)^2, with
c_*=min(1/(4h),c_p/8)>0.

The same infimum and stable extraction proof in the companion
note carries this factor unchanged into the exact mixed row
coefficient. With x_i=(2k_i-n)/sqrt(n), s=sum x_i,
it is exp[(c_*/4)(sum_i x_i^2-s^2/h)]. For every
beta in (0,c_*/4] write g_(beta,n)(x)=tau^(-1/2) exp(beta x^2) mu_n(x),
a nonnegative measure on the lattice of step Delta=2/sqrt(n).
Repeating conditional Jensen gives

    W_n >= tau^(h alpha/2) sum_s (g_(beta,n)^{*h}(s))^alpha p_t^(1-alpha)
       exp[(alpha-1)n(F(1/2)-F(t/(hn))) - alpha beta s^2/h],

where t=(s sqrt(n)+hn)/2 and p_t is the same tilted central
mass as in the companion note. For all sufficiently small
absolute beta>0 the exponential is at least the exponential
with half the original rate gap: use
n(F(1/2)-F(t/(hn))) >= c s^2/(4h^2).
Hence, uniformly in n and all inputs with W_n<=1,

    Delta^(1-alpha) sum_s (g_(beta,n)^{*h}(s))^alpha <= C.

In the central interval for t/(hn) the local upper bound
p_t<=C/sqrt(n) supplies the scale, and outside it the
remaining fixed rate gap supplies the scale.

### Strong locally reweighted convolution and Fourier convergence

Suppose W_n<=1 in an exchangeable sequence of increasing dimension.
Then mu_n tends to the standard Gaussian, l_n has mass tending to 1,
and d l_n/d nu_n tends to 1 in L^alpha(nu_n), as proved above.
Put a=(tau-1)/(2tau). Choose R_n growing sufficiently slowly to
infinity that the compact local limit estimates are relative
1+o(1) uniformly both for the joint row-weight coefficient ratio
on |x_i|<=R_n and for nu_n(s)/[Delta phi_(h^2 A)(s)]
on |s|<=h R_n. This follows by diagonal selection from positive
Gaussian densities and uniform convergence on each compact.
Let l_(n,R_n) be the restriction of the l_n construction to such
row tuples, and let g_(a,n,R_n) be g_(a,n) restricted to this interval.
Uniformly on its sum support,

    l_(n,R_n)(s) = (1+o(1)) [phi_(h^2 A)(s)/phi_(h tau)(s)]
                                  (g_(a,n,R_n)^{*h})(s).

Because the limiting compact-cutoff masses increase to 1, the
difference l_n-l_(n,R_n) has mass o(1). Its relative density
G_n is nonnegative and bounded by d l_n/d nu_n. It tends to
zero in L^alpha: on d l_n/d nu_n<=2 use G_n^alpha<=2^(alpha-1)G_n;
on its complement use G_n^alpha<=2^alpha |d l_n/d nu_n-1|^alpha.
Thus the restricted relative density still tends to 1.

It follows that g_(a,n,R_n)^{*h} converges in normalized
l^alpha to the sampled Gaussian Delta phi_(h tau). Here the
normalization is the scale Delta^(1-alpha) in the sum of
alpha powers of mass differences. Indeed multiplying back by
phi_(h tau)/phi_(h^2 A), the normalized l^alpha cost relative
to L^alpha(nu_n) is bounded above by a constant times

    phi_(h tau)(s)^alpha / phi_(h^2 A)(s).

More precisely the ratio of weights is
(phi_(h tau)/phi_(h^2 A))^alpha (nu_n/Delta)^(alpha-1),
which tends uniformly to the displayed quantity on the selected
range. This quantity need only be bounded above. Its Gaussian
exponent is -alpha/(2h tau)+1/(2h^2 A)=-d<0
at h=4, alpha=3/2. Outside the growing output range the sampled
Gaussian contribution itself tends to zero. This proves the
strong normalized convolution comparison.

Use characteristic functions in the scaled variable, with
frequency interval [-pi/Delta,pi/Delta] and usual Lebesgue
measure there. Discrete Hausdorff–Young from l^(3/2) to
L^3 on the torus, after this frequency rescaling, and Poisson
summation for the sampled Gaussian now imply

    int |hat g_(a,n,R_n)(xi)^4 - exp(-h tau xi^2/2)|^3 d xi -> 0

on these expanding intervals. Lattice offsets contribute only
unit-modulus factors to the Gaussian aliases, which are
exponentially small there. On each bounded frequency interval,
g_(a,n,R_n) can also be chosen to converge weakly to gamma_tau
by the same sufficiently slow choice of cutoffs. The last
display controls the high-frequency L^12 tail of hat g, so
the functions hat g_(a,n,R_n) themselves converge to the
Gaussian characteristic function in L^12 on those intervals.

Finally fix sufficiently small 0<beta<beta'<a, with beta'
also obeying the finite transverse bound. Multiplication
of the restricted masses by exp(-(a-beta)x^2) is convolution
of their characteristic functions with an integrable Gaussian
kernel. Minkowski on a period (absolute values are periodic
even with the lattice offset) transfers the strong L^12 result
to the restricted g_(beta,n), relative to the Gaussian
comparison measure tau^(-1/2) exp(beta x^2) gamma_1(dx).
For the omitted g_(beta,n) tail, its h-fold convolution
is bounded pointwise by
exp(-(beta'-beta) R_n^2) g_(beta',n)^{*h}.
The finite norm bound and Hausdorff–Young thus make the
tail characteristic function negligible in L^12 on the
expanding interval. This proves the strong integrated
Fourier comparison for the untruncated weak exponential
reweighting g_(beta,n). For example, its normalized
six-fold convolution has strong scaled l^2 convergence by
Parseval and Holder. It also implies
sum_x g_(beta,n)(x)^2 = o(n^(-1/12)) by splitting off the
Gaussian Fourier comparison and using Holder on one period.

These are necessary conditions for a hypothetical counterexample,
not a proof of the conjecture. In particular weak oscillations
can remain in the input lattice probabilities even when these
higher convolution and frequency norms are small. No analytic
comparison near enough to the exact finite fair value to
determine the remaining sign is claimed.

<!-- prior-art-terms: {"queries":["Gu exchangeable four-adder Renyi transverse Hamming layer capacity Fourier strong local limit lattice"],"declarations":[],"constants":[]} -->


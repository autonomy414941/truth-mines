# Finite exchangeable consequences of the sharp Gaussian limit

Throughout, use four integer coordinatewise summands and Rényi
order alpha=3/2. For an exchangeable input in dimension n let
p_k be its layer weights, b_k the fair binomial masses, and
x_k=(2k-n)/sqrt(n). Then:

1. For every fixed c<1/2, all sufficiently large n satisfy the
   uniform entropy bound simultaneously for all inputs for which
   (p_k/b_k) exp(-c x_k^2/2) is discrete log-concave with
   interval support. In particular this holds for all
   ultra-log-concave layer laws, including Poisson-binomial
   weight laws. The permitted N depends on c, not on the law.
2. Along any hypothetical exchangeable counterexample sequence,
   for each fixed j>=1 the probabilists' Hermite moment of the
   standardized input weight is O_j(log(n)/sqrt(n)).
   This is a quantitative necessary condition, not a sign
   assertion for tiny perturbations of the finite uniform law.

## Curvature control removes microscopic escape

It is enough to consider c in [0,1/2); the smaller conditions
are included. If the first assertion failed, take dimensions
tending to infinity and nonuniform laws with normalized power
at most 1. The [sharp Gaussian weight theorem](gaussian_exchangeable_all_weights.md)
shows that the standardized weight laws converge weakly to the
standard Gaussian. Write f_n(x_k)=p_k/b_k,
g_n(x_k)=f_n(x_k) exp(-c x_k^2/2).
Interpolate log g_n linearly between adjacent positive sites
and take value -infinity off the interval support.

On any fixed compact interval the g_n are eventually bounded
above and away from zero on every slightly smaller compact.
Here are details. On two fixed outer intervals on opposite
sides of the compact, the input laws have masses bounded below
by weak convergence, so each interval contains a lattice site
where f_n, and hence g_n, is bounded below. Log-concavity
interpolates this lower bound between the sites. If some
g_n at an interior point were unbounded, interpolating by the
logarithmic chord from that point to one of the outer sites
would force a quantity tending to infinity on a lattice
interval of length bounded below. The fair local CLT assigns
that interval a mass bounded below uniformly in its location
inside the fixed outer compact. This would contradict total
input mass one. Bounded concave logarithms on a larger
compact have uniformly bounded slope on a smaller compact,
by the secant inequalities. Arzelà–Ascoli and the fair local
CLT now identify the unique local limit:
g_n(x) -> exp(-c x^2/2) locally uniformly, since the weak
limit of f_n times the fair weight law is standard Gaussian.
Thus f_n tends locally uniformly to 1.

On both tails, use secants of log g_n in two fixed bounded
intervals to upper-bound the extrapolated concave function.
The local bounds just proved give the global envelope
f_n(x)<=exp(c x^2/2+C(1+|x|)) on the lattice, with C uniform
along the sequence, and the inequality is automatic off its
support. The fair standardized weights have Gaussian
Chernoff tails P(|X|>t)<=2 exp(-t^2/2), by their exact
Rademacher mgf. Since c<1/2, the squares of the envelope are
uniformly integrable under these fair laws. Consequently
the fair L^2 norm of f_n-1 tends to zero. The existing
[unrestricted L2-neighborhood theorem](README.md#uniform-l2-neighborhood-with-no-density-or-marginal-bound)
then gives strict finite uniform optimality for all sufficiently
large members of the sequence, a contradiction. The
Poisson-binomial example follows from Newton's inequalities
for its real-rooted generating polynomial, dividing the
coefficients by the appropriate degree-n binomials (with
deterministic successes or failures handled as zero roots or
limits). No claim is made here for unimodal, but non-log-concave,
relative weights without the curvature condition.

## A moderate lattice estimate with a relative error

Use the full-support, centered sign column law under the fair
order-alpha escort, its scalar sum law, or the one-row fair
law. Each is symmetric about zero. In fixed dimension d (d=4
for the full column), with covariance Sigma, for an attainable
standardized sum x and 1<=R=O(sqrt(log n)) one has uniformly on
|x|<=R

    Pr(n^(-1/2) sum_{i=1}^n X_i = x)
       = Delta^d phi_Sigma(x) [1+O((1+R^4)/n)],
       Delta=2/sqrt(n).

For the scalar sum the single-column support differences
generate the same span-two lattice. To prove the estimate,
tilt the column by the real parameter lambda satisfying
grad K(lambda)=x/sqrt(n), where K is the log mgf. Such a tilt
exists uniformly by the inverse function theorem since Sigma
is positive definite. Symmetry implies
K(lambda)=lambda^T Sigma lambda/2+O(|lambda|^4), so
lambda=Sigma^(-1)x/sqrt(n)+O(|x|^3/n^(3/2)).
The exponential likelihood factor at the target is
exp(-x^T Sigma^(-1)x/2+O(R^4/n)), and the tilted covariance
changes by O(R^2/n). For completeness the tilted local
probability at its exact mean has a relative error O(1/n)
uniformly for these lambda: Fourier inversion on a lattice
fundamental box has exponentially small contribution away
from zero, uniformly in the tilt. On |u|<=n^(-2/5), use the
centered log characteristic expansion with quadratic,
imaginary cubic, and O(|u|^4) terms. Taking the real part
cancels the linear-in-cubic term. The remaining integration
error relative to the Gaussian is bounded by integrating
O(n |u|^4+n^2 |u|^6) against a Gaussian envelope, giving
O(1/n). The intermediate-frequency contribution is bounded
by exp(-c0 n^(1/5)). This proves the relative estimate at the
stated lattice spacing and on the indicated growing range.

## Transfer with symmetric jitter

For a hypothetical counterexample W_n<=1, truncate its
standardized input weight law to [-R,R] and normalize it to
a probability mu_R. The earlier mixed-layer tail bound
gives uniform Gaussian tails along this sequence; choose
R=sqrt(C_j log n) with C_j large enough that both omitted
mass and omitted j-th absolute polynomial moment are O(n^-2).
Reweight the truncated lattice masses by
g(x)=[phi_tau(x)/phi_1(x)] mu_R(x), with tau=1-B as before,
and write F=g^{*4}. By the relative lattice estimates,
the true normalized power is at least

    (1-O((1+R^4)/n)) Delta^(1-alpha)
       sum_s F(s)^alpha phi_(h^2 A)(s)/phi_(h tau)(s)^alpha.   (1)

Indeed use the conditional Jensen bound on total count,
discard the positive contributions from truncated-away input
tuples, and apply the relative ratio estimate for the joint
row weights divided by their single-row fair binomial masses.
The common lattice-cell factors in that ratio cancel, and
the total count reference has mass Delta phi_(h^2 A)(s)
times the stated relative factor. The omitted input
normalization is raised to h alpha and is 1-O(n^-2).
All sums in (1) lie in |s|<=hR.

Let J be uniform on [-Delta/2,Delta/2], and replace g by g*J.
Let kappa be the density of the sum of h independent copies
of J. Its translates on the sum lattice satisfy
sum_s Delta kappa(x-s)=1 almost everywhere, since this is true
for the uniform one-jitter density and convolution with a
probability preserves periodization. Hence Jensen gives

    [(F*kappa)(x)]^alpha
        <= Delta^(1-alpha) sum_s F(s)^alpha kappa(x-s).

The weight in (1) is a fixed constant times exp(d x^2) with
d>0 from the Gaussian proof. Symmetry and boundedness of
the jitter sum give
E exp(d (s+sum J_i)^2) <= exp(d s^2) exp(O((1+R^2)/n))
uniformly on the sum support: first bound the square term
in the jitters by O(Delta^2), then use the centered
Hoeffding bound for the linear term. Integrating Jensen
under this weight shows that the continuous power of
the jittered convolution is at most 1+O((1+R^4)/n) when
W_n<=1.

To regard the jittered g as a weight law, multiply it by
phi_1/phi_tau and normalize. Before normalization its mass
and every fixed j-th Hermite moment equal the corresponding
integrals under mu_R up to O_j(1/n). Indeed for a polynomial
test H this operation sends its integral to

    E_{X~mu_R,J} H(X+J) exp[-a(2XJ+J^2)],
    a=(tau-1)/(2tau).

Taylor in J at zero cancels the linear term by symmetry;
the second derivative on the jitter interval is bounded
by a constant times (1+|X|^(deg(H)+2)) exp(O((1+|X|)Delta)).
Its mean is uniformly bounded by the input tail bound.
Apply this also to H=1 to control normalization. The
normalized jitter law therefore has Gaussian functional value
at most 1+O_j(log(n)^2/n). The sharp Gaussian Hermite deficit
then bounds each fixed moment by O_j(log(n)/sqrt(n)),
and restoring the truncation and jitter errors proves the claim.
The same argument bounds the complex Gaussian L^2 deficit of
the normalized jitter law by O_j(log(n)^2/n).

The finite curvature theorem uses no quantitative approximation;
it follows from the qualitative rigidity and the exact local
comparison. The quantitative statement addresses the lattice
comparison in the broader arbitrary exchangeable class, but
does not control the remaining sign below its error scale.
Both are analytic and await independent review.

The ultra-log-concave terminology is as in
[Liggett, Ultra Logconcave Sequences and Negative Dependence](https://doi.org/10.1006/jcta.1997.2790).
The entropy comparison here concerns the integer four-adder and
[Gu's Conjecture 5.4](https://arxiv.org/abs/1809.07364), not the
ordinary Shannon entropy or the convolution closure of a class.

<!-- prior-art-terms: {"queries":["Gu four-adder Renyi entropy ultra log concave exchangeable Poisson binomial input finite Hamming weight Gaussian"],"declarations":[],"constants":[]} -->


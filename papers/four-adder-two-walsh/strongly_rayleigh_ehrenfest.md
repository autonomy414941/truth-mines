# Strongly Rayleigh inputs and full Ehrenfest monotonicity

For every finite n and every strongly Rayleigh law p on the
binary cube, the order-3/2 Rényi entropy of the coordinatewise
integer sum of four iid copies of p is at most its value for
the uniform input, strictly unless p is uniform. No exchangeability
or bound on the density is assumed. In fact:

**Theorem.** Let q be any real-stable count law on {0,1,2,3,4}^n,
meaning that its multivariate probability generating polynomial
is real stable. Run independent rate-one bit-flip Ehrenfest
chains of size four on the count coordinates. Then the Rényi-3/2
entropy increases along the chain, strictly for every finite
positive time interval unless q is the product of fair size-four
binomials. This theorem does not require q to be a fourfold sum.

## Exact one-coordinate dissipation

The generator on law vectors p=(p_0,...,p_4) is

    (L p)_i = (i+1)p_(i+1)+(5-i)p_(i-1)-4p_i,

where out-of-range terms vanish. If p_i>0 and
p_i / binom(4,i) is log-concave in i, then

    -sum_i sqrt(p_i) (L p)_i >= 0,

strictly unless the law is proportional to binom(4,i).
The order-3/2 power derivative is minus 3/2 times this quantity.

Here is a finite certificate for the scalar inequality. Write
p_i=binom(4,i) X_i^2 and scale X_0 to 1 (the sign is homogeneous).
The four positive ratios r_i=X_(i+1)/X_i are nonincreasing.
Choose k so that the first k ratios are at least 1 and the
remaining ratios at most 1. Reflection i->4-i reduces to k=0,1,2;
ratios equal to 1 may be assigned to either side. Introduce four
nonnegative variables u_i. For i<k put
r_i=1+sum_(j=i)^(k-1) u_j, and for i>=k put
1/r_i=1+sum_(j=k)^i u_j. These parameterize exactly the
indicated order regions. Substitute in the claimed sign
and clear positive denominators by multiplying by the cube
of each right-side inverse ratio. Expand as a polynomial
over Q(sqrt(6)) in the u_i.

The companion verifier constructs this polynomial by expansion
of the generator, without using precomputed coefficients.
It absorbs every negative term -c u^a by two positive
terms (c/2) u^b and (c/2) u^e with b+e=2a using AM–GM.
It checks the 61 allocations without reusing spent
positive coefficients and checks the remaining coefficients
are nonnegative. In each chamber and for each variable at
least one remaining positive pure power is verified.
Thus the result is strictly positive if any u_i>0, and zero
for the fair binomial. Run
`node verify_ulc_ehrenfest.js`. All coefficient and sign
arithmetic is exact, including comparisons in Q(sqrt(6)).

## From stability to every conditional slice

Apply the bit flip independently to the four bits in one count
coordinate; if the transition has flip probability t<1/2,
its action on the generating polynomial Q in n variables is

    Q_t(z) = prod_i (1-t+t z_i)^4
             Q( (t+(1-t) z_i)/(1-t+t z_i) for each i ).

The determinant 1-2t of the real fractional linear map is
positive, so it maps the upper half-plane to itself, and the
multiplying factors are nonzero there. Hence Q_t remains
real stable. This polynomial expression extends the chain
continuously to fair binomials at t=1/2. At every positive
finite chain time (corresponding to t>0 and t<1/2), the count
law has full support because the transitions between all
single-coordinate counts are positive.

For each coordinate i and every fixed value of the other
coordinates, extract those other monomial coefficients in
Q_t. Repeated partial differentiation and specialization at
zero preserve real stability; the resulting polynomial is
nonzero by full support and univariate with real coefficients.
It therefore has only real negative roots, and its coefficient
sequence is ultra-log-concave relative to binom(4,j) by Newton's
inequalities. These are precisely the conditional count masses
up to a common factor. For the directional generator on
coordinate i, differentiating the total power sum is the sum
of the one-coordinate derivatives on all such slices; each
normalized slice has nonpositive power derivative, and its
unnormalized derivative is multiplied by its current mass to
the power 3/2. Summing over i proves monotonicity.

If every directional derivative vanishes, all conditional
slices are fair binomials, which by ratios between adjacent
states forces the full law to be the stationary product.
The finite-time linear semigroup is invertible, so a
nonstationary input cannot reach that product at a positive
finite time. Consequently its derivative is strict at all
positive times, and continuity at time zero gives the strict
finite comparison including laws with zeros.

For a binary strongly Rayleigh input, the generating polynomial
of its ordinary fourfold output is P(z)^4, real stable since
P is real stable. Thus the theorem gives the input assertion.
If P^4 equals the fair output polynomial, equality on all
positive real arguments gives P equal to the fair input
polynomial, hence p is uniform.

## Scope and prior work

Strongly Rayleigh is the stability condition of [Borcea,
Branden and Liggett](https://arxiv.org/abs/0707.2340).
The result concerns integer addition and the order 3/2
power sum, rather than an entropy assertion about the
boolean input alone. It complements [Gu, Proposition 3.8
and Conjecture 5.4](https://arxiv.org/abs/1809.07364):
Gu's unrestricted finite endpoint is order two; the
present theorem is for one interior order and stable inputs
(or stable count laws). For exchangeable inputs with
Poisson-binomial weights, this sharpens the preceding
large-dimension log-concave theorem to all dimensions.
The proof does not assert that all ultra-log-concave
exchangeable laws are strongly Rayleigh, nor that arbitrary
input noise is monotone. The 61 scalar AM–GM checks were
reproduced; the generator reduction awaits independent
mathematical review and is not Lean-verified.

<!-- prior-art-terms: {"queries":["Gu four adder Renyi entropy strongly Rayleigh Ehrenfest binomial ultra log concave dissipation 3/2 integer sum"],"declarations":[],"constants":[]} -->

## Every summand count at orders near one and two

Fix any integer h>=2. There exist eps_h,delta_h>0 such that
for alpha in [1,1+eps_h] or [2-delta_h,2], the preceding
strongly Rayleigh theorem holds with h copies rather than four.
More precisely, for real-stable count laws on {0,...,h}^n,
the corresponding product size-h Ehrenfest chain strictly
increases Rényi-alpha entropy unless stationary, uniformly over
n. The widths may depend on h. This theorem is not a claim of a
full order interval for every h, and does not recover unrestricted
finite input laws.

### The collision endpoint

For any order-h ultra-log-concave probability p with interval
support, [Liggett's convolution theorem](https://doi.org/10.1006/jcta.1997.2790)
makes the convolution of p with its reflection ultra-log-concave
of order 2h. This convolution is symmetric around h. Its
normalized coefficients are therefore largest at h, giving

    sum_k p_k p_(k+1) <= h/(h+1) sum_k p_k^2.

But the derivative of the squared power is exactly
2[(h+1) sum p_k p_(k+1) - h sum p_k^2] under the size-h
Ehrenfest generator. If p is Poisson-binomial this is strict
unless fair: the reflected convolution is Poisson-binomial
with complementary pairs of parameters, and equality of
adjacent normalized coefficients at the symmetry center forces
equality in Newton's inequality, hence all its odds equal.
If p has some deterministic Bernoulli factors, remove them from
the reflected convolution: its effective binomial degree is
2m with m<h, which improves the ratio to m/(m+1) (or zero
if m=0). In the full-degree equality case all complemented
parameters are 1/2.

This also gives nonincreasing squared power for the ULC-root
count forests of the companion note at every h, without
real stability of the slice. Strict monotonicity at order
two in that class follows if not stationary: the count-law
vector is polynomial in the retention r=exp(-2t), and its
squared Euclidean norm is nonconstant whenever the vector
is nonconstant, by the positive squared norm of its highest
nonconstant coefficient. A nonconstant monotone polynomial
cannot be constant on any time interval.

### The Shannon endpoint and the fair neighborhood

Put epsilon_i=2 p_i-1 for the h independent Bernoulli
parameters defining a Poisson-binomial slice. The Ehrenfest
flow replaces epsilon by r epsilon. The Shannon entropy
is concave in the Bernoulli parameters by
[Hillion–Johnson's Shepp–Olkin theorem](https://arxiv.org/abs/1503.01570),
and invariant under global reversal. The following local
calculation at the fair center makes the strict derivative
and the extension in order transparent.

Let W_alpha(epsilon) be the normalized alpha-power relative
to the fair binomial, nu_alpha the fair count escort, and
A_alpha=E M_1^2, B_alpha=E M_2=(h A_alpha-1)/(h-1) its
first square and second conditional sign moments. The
quadratic term at epsilon=0 is

    (alpha/2) [(B_alpha+(alpha-1)A_alpha)(sum epsilon_i)^2
                    - B_alpha sum epsilon_i^2].

Indeed the first two orders of the count likelihood from
fair are M_1 sum epsilon_i and M_2 sum_{i<j} epsilon_i epsilon_j,
and expansion of the power gives this expression. Odd
total degrees vanish by simultaneous reflection and the
radial derivative has a uniform order-four remainder in
any compact neighborhood of order two, since all fair
masses are positive. At alpha=2 the escort is the
hypergeometric count for h successes among 2h sites, so
A_2=-B_2=1/(2h-1) and the displayed form is positive
definite. Therefore fairization strictly decreases power
locally at all orders in a small interval below two.

At order one use (W_alpha-1)/(alpha-1), which extends smoothly
near fair to the Shannon deficit H(fair)-H(p).
Now A_1=1/h and B_1=0, so the limiting quadratic form has
coefficient -B'_1>0 on the sum-zero directions and a positive
coefficient on the all-ones direction if A_1+A'_1>0.
For the latter, direct conditioning of the first two
fair signs on the other count J~Bin(h-2,1/2) gives

    A'_1 = -(h-1)/(2h) E log(1+1/(J+1)).

To check it, use M_1^2=h^(-2)(h+2 sum_{i<j} conditional
sign products) in the covariance derivative. Conditional
on J the two-sign product isolates one fourth of the
second difference of log binom(h,J). That difference is
-log(1+1/(J+1))-log(1+1/(h-J-1)); symmetry makes the
two expectations equal. Now log(1+x)<x and the exact
binomial identity E[1/(J+1)]=2(1-2^(-(h-1)))/(h-1)
give A_1+A'_1>2^(-(h-1))/h>0. The normalized power
quadratic form near one is therefore also positive
definite with a uniform radial remainder. In particular
strict radial Shannon monotonicity near fair, plus
concavity along the reflection-symmetric line, gives a
strict Shannon derivative away from fair when all masses
are positive: its radial slope is bounded by the strictly
negative secant from the fair center.

### Extend from the endpoints and tensorize

Away from a fixed fair neighborhood in the compact cube
of Bernoulli parameters, strict order-two dissipation
and continuity give a uniform interval of nearby orders.
For order one use the normalized power derivative
sum_i u_alpha(p_i)(L p)_i, where
u_alpha(x)=(x^(alpha-1)-1)/(alpha-1), and the positive
factor alpha is irrelevant. If a sequence violated
the sign as alpha decreases to one, take a convergent
subsequence of its parameter vectors away from fair.
At a limit with full count support the derivative
converges to the strictly negative Shannon-deficit
derivative. At a limit with a proper support, choose a
zero count adjacent to a positive mass. Along the sequence,
its generator influx stays positive and
u_alpha(p_i) tends to minus infinity. Other vanishing
counts cannot create a compensating positive divergence:
(L p)_i>=-h p_i and
p_i |u_alpha(p_i)|<=-p_i log(p_i) -> 0.
This also covers coordinates which are zero along the
sequence by the continuous alpha>1 conventions.
Thus no violating sequence exists. Combining with the
fair-neighborhood estimates proves the two scalar windows.

Finally the stable generating-polynomial and conditioning
argument of the size-four theorem works verbatim with size
h. The conditional count slices are Poisson-binomial and
the rate formula uses the size-h generator; summing the
scalar signs proves the full stable-count assertion. For
the forest order-two case the companion log-concave
message proof likewise works with arbitrary h.

The endpoint inputs are classical (Liggett and Shepp–Olkin).
The extensions in order use the exact endpoint
dissipation, the fair quadratic forms, and compactness
in the h Bernoulli parameters before tensorization.
They concern the entropy along the finite chain,
not general concavity in the independent Bernoulli parameters
at every Rényi order. They are distinct from Gu's
unrestricted order-two comparison, and from the size-four
fixed-order 3/2 certificate. Independent review is pending.

<!-- prior-art-terms: {"queries":["Ehrenfest entropy monotonicity Poisson binomial Renyi near Shannon collision strongly Rayleigh Gu all binary adder summands"],"declarations":[],"constants":[]} -->


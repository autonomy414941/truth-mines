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


# The sharp entropy--influence constant for symmetric signs

Proof draft with an analytic large-dimension proof and exact
finite certificates. **Every symmetric Boolean sign satisfies
H <= 4 I, and the universal constant four is optimal.**
The [finite-gap proof](closing-finite-gap.md) covers n>=4096
analytically and certifies smaller dimensions. No bound for
merely transitive signs or for general Boolean signs is proved.
The [fixed-dimension comparison](point-flip-maximizer.md) also
shows that the only maximizers, up to sign and reflection, are
one-point flips.

The comparison is with the treatment of symmetric functions by
[O'Donnell, Wright and Zhou](https://www.cs.cmu.edu/~odonnell/papers/fei.pdf)
and the sharp within-level constant 2/ln 2 in
[Shmalo's within-level work](https://doi.org/10.5281/zenodo.24435309).
We use an independent logarithmic derivative bound coupled with
the bias entropy of the same boundary. Joining independent
worst-case level and within-level constants would not give four.

Write b_j=2^-n binom(n,j), j=0,...,n, and let I_j=2(n-j)b_j
for each index j at which the sign changes between levels j
and j+1. Thus I=sum I_j. Write W_k for the Fourier mass of level
k, and V=sum_{k>=1} W_k. In bits,
```
H = H(W) + sum W_k log_2 binom(n,k),
H(W) <= h_2(V)+V log_2 n .
```

## A boundary-position majorant

Delete the first coordinate and let g be the derivative of f.
As a function of Hamming weight on N=n-1 coordinates, g is an
alternating signed sum of the boundary layer indicators e_j.
Its squared norm is I/n; the squared norm of e_j is I_j/n.
If the g-Fourier law selects degree K', then K=1+K' has the
f-Fourier degree law biased by degree, kW_k/I. Put p=K/n.
The within-level entropy divided by I is at most
E[h_2(p)/p], using log_2 binom(n,k)<=n h_2(k/n).

In natural logarithms,
```
h(p)/p = -ln p + U(p),
U(p)=1-sum_{m>=1} p^m/[m(m+1)] .
```
U is decreasing and concave on [0,1]. If A is normalized
adjacency on the N-cube, the g-law mean of p is
1/n + (N/(2n))(1-<g,Ag>/||g||_2^2).
The adjacency inner product is nonpositive: only consecutive
boundary levels can interact, and their signs are opposite.
Thus the mean is at least 1/2 and E U(p)<=U(1/2)=ln 2.

For the logarithmic term use
```
-ln p = integral_0^infty (exp(-tp)-exp(-t)) dt/t,
exp(-tp) = exp(-t/n) T_{exp(-t/n)} .
```
For fixed starting weight on the N-cube, the probabilities of
the target weights under T_s, s in [0,1], form a unimodal
Poisson-binomial sequence (convolution of Bernoulli laws).
The subsequence at boundary weights is still unimodal.
Its alternating sum has absolute value at most its maximum:
each superlevel set of a nonnegative unimodal sequence is a
contiguous interval, so its alternating indicator sum is at
most one in absolute value; integrate the superlevel sets.
Pointwise this gives
```
(T_s g)^2 <= sum_j (T_s e_j)^2 .
```
After integrating and choosing s=exp(-t/(2n)), the constant
exp(-t) term cancels by disjointness of the boundary supports.
Consequently, writing L_n(j) for E[-log_2 p] under the
normalized Fourier law of e_j, we have the unconditional
boundary-position bound
```
within/I <= 1 + sum_j (I_j/I) L_n(j).                    (1)
```

Uniformly in j, with a=min(j/N,1-j/N),
```
L_n(j) = 1-log_2(1-a)+o(1).                            (2)
```
Here is a proof of the uniformity, including a=1/2. On normalized
radial layer indicators the adjacency A is tridiagonal with
off-diagonal entry sqrt((j+1)(N-j))/N. Along any sequence
j/N -> a0, its spectral measure at layer j converges in every
fixed moment to the law of 2 sqrt(a0(1-a0)) cos(theta),
theta uniform on [0,pi]. For interior a0 this follows from
counting closed nearest-neighbor paths of each fixed length;
for endpoint a0 all positive-length moments tend to zero.
The resulting p limit is 1/2-sqrt(a0(1-a0)) cos(theta).

To pass to the logarithm, the diagonal heat term is exp(-t/n)
times a Poisson-binomial return probability with parameters
q or 1-q, q=(1-exp(-t/n))/2. Uniformly in j the maximum atom
is O(min(1,[Nq(1-q)]^-1/2)): Fourier inversion and the product
characteristic function bound by
exp(-2Nq(1-q)sin^2(theta/2)) give this estimate. The integral
tail for t>=T is O(T^-1/2)+O(n^-1/2), splitting at t=n;
the integrand near zero is bounded because p is in [0,1].
This proves convergence even at the endpoint p=0 of the central
limiting law, with no atom there. The mean of -log_2 p in this
arcsine law is 1-log_2(1-a), by the standard logarithmic integral
for u-v cos(theta) (or its factorization with a linear unit
circle factor). Compactness gives uniformity in (2).

## Charging the bias to the inward boundary

If there is a boundary with |j-n/2|<=sqrt(n)+O(1), then
I>=c sqrt(n) by the binomial lower bound in the central window.
The level entropy H(W)<=log_2(n+1) is negligible relative to I;
(1)--(2) bound the within-level ratio by 3+o(1), strictly below
four. Otherwise take the set A where the sign differs from its
constant central value, of density alpha. It lies in the two
tails and alpha<=1/4 for the specified window (enlarging that
window by a constant if needed), by Chebyshev.

Each contiguous component of A has an inward boundary. On the
lower side with inward index j, put F_j=sum_{l<=j} b_l.
The component mass is at most F_j. Geometric binomial ratios
give F_j<=b_j (n-j+1)/(n-2j+1); also
log_2(1/F_j)<=n[1-h_2(j/n)]+log_2(n+1).
Reflect the indices on the upper side. As all such inward
indices are separated from n/2 by at least sqrt(n)+O(1),
the inward boundary sum pays c sqrt(n) alpha. Hence
V log_2 n = o(I) uniformly. Moreover
h_2(V)<=4 alpha log_2(1/alpha): use V=4alpha(1-alpha),
h_2(v)<=v log_2(e/v), and 4(1-alpha)>=3. Split
alpha log_2(1/alpha) over its components as an upper bound,
then upper-bound each component mass by F_j (x log(1/x)
is increasing on the range in question). The corresponding
charge per I_j is at most
```
2[1-h_2(a)]/(1-2a) + O(log n/sqrt n),    a=j/n
```
on either reflected side. Formula (2) uses j/(n-1) rather
than j/n; uniform continuity absorbs the difference.

Adding the within-level bound for the same boundary gives
the uniform profile
```
2-log_2(1-a) + 2[1-h_2(a)]/(1-2a) <= 4.
```
The inequality is strict for 0<a<=1/2, interpreting the
expression at 1/2 by continuity. For a<1/2 it reduces to
-2a log_2 a - log_2(1-a) - 4a >=0, a strictly concave
function with endpoint values zero. At a=1/2 the displayed
profile is three. Boundaries not charged any bias have only
the within-level summand and are also bounded by four.

## Exact eventual upper bound and lower witness

Let j_* be the largest reflected inward boundary index, equal
to the largest reflected index of any boundary when the central
band is constant. If j_*<=n/16, one component contains the
whole layer j_*, so alpha>=b_(j_*). Telescoping
(n-2j)b_j = (n-j)b_j - j b_j within components shows
I>=2(n-2j_*) alpha. Use the crude total entropy bound
H<=h_2(V)+nV<=4alpha[log_2(1/alpha)+n]. This bound follows
also directly by conditioning on zero versus nonzero
frequency; it does not count entropy of the degree twice.
Since log_2 binom(n,j_*)>=4j_* by the elementary binomial
lower bound (including j_*=0), this gives exactly H<=4I.

If j_*>n/16 and there is no central-band transition, the
total influence from boundary indices with reflected coordinate
at most n/32 is exponentially smaller than I_(j_*), by the
binomial bounds above. All other boundaries have a uniform
strict gap in the profile (use compactness on [1/32,1/2])
or carry no bias charge. The uniform o(I) errors therefore
fit in the gap for all sufficiently large n. This also gives
the exact bound, now for sufficiently large n. The central
case was already strict.

A single point flip is symmetric (choose the all-ones vertex).
Its nonconstant Fourier masses are all 2^(2-2n), its constant
mass is (1-2^(1-n))^2, and I=n 2^(1-n). Direct substitution
gives H/I -> 4, proving the sharp limiting constant.

## Finite arithmetic check

Run `python3 -E -B -O papers/fei-symmetric-eventual-four/check.py`.
It enumerates all nonconstant symmetric signs up to a global sign
on n<=12, using exact integer Krawtchouk coefficients and
one-sided rational bounds for logarithms from the atanh series.
This covers 8,178 functions. The separate finite-gap checkers
bridge the remaining dimensions to the analytic proof. No finite
checker verifies the unbounded analytic range.

We request review particularly of the heat diagonal inequality
and uniform integrability at central layers, and of the prior-art
distinction between this eventual total-entropy bound, previous
all-dimension constants, and the sharp within-level result.

# A linear-width obstruction via random constant-weight bases

The main note gives an explicit cyclic construction. Here a probabilistic
basis gives a stronger existence statement. For every multiple m of 32
with m≥32768, there is an m-point set in dimension m−1 such that each
nonempty puncture of width at most floor(m/16384) strictly decreases the
Fourier uncertainty excess G while leaving the isoperimetric defect
(and each deterministic-bit correction) unchanged. This is still a
puncturing obstruction, not a result about fixing coordinates or a
counterexample to general FEI.

## Sampling a spanning family with balanced short sums

Put d=m/4 and sample 10m independent uniform weight-d vectors in the
even subspace E of F₂^m. They span E except with probability at most
2^m(13/16)^(10m)<2^(-m). In fact, for any nonzero character of E, represent
it by a proper nonempty subset of the m positions, choose one position
inside and one outside, and interchange them. Conditional on exactly one
being selected the parity is fair. The probability of odd parity is
therefore at least d(m−d)/(m(m−1))≥3/16. Apply a union bound to the
nonzero characters.

Let k=floor(m/16384) and h=k+1. With positive probability the same family
has every sum of any distinct 2 through h sampled vectors of weight in
[5m/16,11m/16]. To see this, fix a list of s≤h sampled indices. Conditional
on the current sum's weight w, the next weight is w+d−2Z, where Z is
hypergeometric for the overlap of this current support and an independent
uniform size-d sample. The conditional mean is d+w/2. For the second step
w=d, so its mean is 3m/8, at distance at least m/16 from the two bad
regions. If w is already in the desired interval, the next mean lies in
[13m/32,19m/32], again at distance at least m/16 from the bad regions.
[Hoeffding's sampling-without-replacement bound](https://doi.org/10.1080/01621459.1963.10500830)
gives a conditional failure probability at most
2 exp(−2(m/32)²/d)=2 exp(−m/128) at each step. Thus a given list has
failure probability at most 2s exp(−m/128).

For m≥32768 we have h≤m/8192. There are at most
(m+1)(30m/h)^h≤(m+1)2^(18m/8192) subsets of up to h indices, using
binom(10m,h)≤(10em/h)^h (binomial counts increase in this range),
e<3, and the increase of x ln(30m/x) for 0<x≤m/8192. The total
balance-failure probability is therefore at most
2m(m+1)2^(−46m/8192)<1/2. For the last inequality,
log₂(m+1)≤m/1024 from m≥32768 by monotonicity of ln(m+1)/m.
The two failure probabilities sum to less than one. Extract a basis
from a spanning family with this balance property.

## Puncturing and the strict entropy change

Take the same affine simplex in E as in the main note. All sums of
one through h basis directions have weight at least d>2, so the simplex
has distance at least h+1=k+2 in basis coordinates. Every puncture of at
most k bits has the claimed injectivity, edge-freeness and constant
defect.

Use the main note's Rademacher expansion and beta integral comparison.
The singleton parity terms have degree d divisible by four and strictly
positive coefficient. Every nonsingleton term has even degree
j∈[5m/16,11m/16]. The beta value
B((j−2)/2,(m−j+1)/2) is log-convex in j by Hölder's inequality
and symmetric under the reflection j↦m+3−j. Its maximum on this interval
is therefore attained at 5m/16 (the endpoint farther from the center).
This endpoint is even as m is divisible by 32. Starting at d=m/4, each
degree step by two up to that endpoint has beta ratio at most 1/2.
There are m/32 such steps. Thus all nonsingleton terms together have
absolute value at most 16·2^(k−m/32) times the magnitude of one singleton
term. This is less than one by the specified range of m and k. The
conditional expectation of the entropy integrand increases strictly,
so G decreases strictly for every nonempty allowed puncture.

The additional verifier checks numerical inequalities used in this
probabilistic argument with integers and rational numbers. It does
not enumerate random bases or certify the full analytic proof.


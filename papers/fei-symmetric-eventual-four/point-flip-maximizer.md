# The maximizer in each fixed symmetric dimension

Among nonconstant symmetric Boolean signs on n>=1 variables,
the maximum of H/I is attained only by a one-point flip of a
constant sign at one of the two extreme cube vertices, allowing
global output sign. In dimension one these already comprise
all the nonconstant signs. The proof below strengthens the
finite-gap certificate rather than changing the heat-kernel
argument. This remains a proof draft for independent review.

Write q=2^(1-n). The exact one-point ratio is
```
((2-q)(2n-2) - (1-q)^2 log_2((1-q)^2)/q)/n .
```
Using -ln(1-q)>=q gives the lower bound
```
[(2-q)(2n-2)+2(1-q)^2 log_2(e)]/n > 4-2/n   (n>=6).
```
For the strict inequality use q<=1/32 and
(2n-2)q<=10/32. If the largest reflected boundary index is
zero, the only other nonconstant configuration (after output
sign normalization) flips both extreme points. For n>=2 their
incident edge sets are disjoint. Its nonconstant Fourier
masses are 4q^2 at the nonzero even degrees and zero otherwise.
Its ratio is at most
```
2(1-q)(2n-4+log_2(e))/n ,
```
using the DC entropy bound -p log_2 p <= (1-p) log_2(e).
The difference between the one-point lower bound and this
upper bound, multiplied by n, is
```
4+(2n-6)q-2q(1-q)log_2(e)>0
```
for n>=2. For n=2 the two-point flip in fact has zero entropy.

## All non-endpoint cases with n>=4096

The closing-finite-gap note gives H/I<3.91 whenever (I_j\ge4)
by the geometric entropy maximum and within-level bound 3I:
the geometric contribution per unit influence at I=4 is below
.91 and decreases thereafter. Its proof for furthest inward
boundary (j>n/16) leaves a strict fixed margin below four
(at least .18 using the displayed constants).
For (1\le j\le n/16), the near-endpoint proof improves to
```
H/I <= 4 - 2[log_2 binom(n,j)-4j]/(n-2j) <= 4-2/n .
```
In fact for (j\le n/32) the elementary binomial bound gives
the bracket at least j. For (n/32<j\le n/16), put a=j/n
and use log_2 binom(n,j)>=n h_2(a)-log_2(n+1).
The term n a log_2(1/a) pays 4j, while the other term is
at least (n a(1-a)\log_2 e\), which is larger than
(1+\log_2(n+1)\) throughout this range for n>=4096.
This excludes every non-endpoint pattern at the one-point ratio.

## Finite proof

The three existing checkers have an additional point-max mode:

```sh
python3 -E -B -O papers/fei-symmetric-eventual-four/check.py --point-max
python3 -E -B -O papers/fei-symmetric-eventual-four/check-gap.py --point-max
python3 -E -B -O papers/fei-symmetric-eventual-four/check-onset.py --point-max
```

The first compares a rational entropy lower bound for the
one-point sign against rational upper bounds for every other
configuration through n=12 (excluding the reflected one-point
sign separately). The other two check (H/I\le4-2/n\) for
each non-endpoint case, changing all cutoff comparisons in the
corresponding certificates. In a near-endpoint case with
(j>0) the binomial bracket is tested to be at least one;
in a central case, at (I\ge4) the sharper geometric bound
3.91 is below the target. The remaining checker logic,
including rational logarithm bounds, is unchanged.

The results are 8,155 non-point small signs, 342,948 residual
outer patterns after covering the other endpoints by intervals,
and 3,479,231 intermediate scalar criteria. The remaining
dimensions follow analytically as above. These finite tests
are certificates used in the proof, not a Lean formalization
of the analytic reduction.

## Asymptotic near-extremizers

For a sequence of nonconstant symmetric signs with dimensions
tending to infinity, H/I tends to four if and only if the
largest reflected boundary j_* satisfies j_*/n -> 0. In
particular, fixed-dimension uniqueness does not say that
an asymptotically extremal sequence consists only of point
flips.

For necessity, if j_*>=delta*n along a subsequence, the
central-boundary case has ratio <=3+o(1). Otherwise,
boundaries below delta*n/2 have exponentially small relative
influence compared to the boundary at j_*. On the remaining
boundaries the profile in the main note has a uniform strict
gap below four, because the reflected fractions are in a
compact subset of (0,1/2]. This rules out convergence to four.

For sufficiency, choose the overall sign to make the central
value positive. The negative set has density alpha at most
2^(-n+o(n)), since it is contained in the outer o(n) layers
of the two tails. Every nonconstant Fourier amplitude is
at most 2 alpha, so its total entropy is at least
4 alpha(1-alpha) log_2(1/(4 alpha^2)). Also I<=2 n alpha
by charging the edges at the negative vertices. Thus
H/I >= 4(1-alpha)(log_2(1/alpha)-1)/n -> 4 from below
in conjunction with the proven upper bound.

# A scalar certificate for the remaining symmetric dimensions

This note supplements the finite-onset proof. It uses the same
entropy bound for the symmetric degree distribution, but does not
enumerate general Boolean functions.

Let (j) be the largest boundary index after reflection into the
lower half, (D=n-2j), (b_j=2^{-n}\binom{n}{j}), and
(F_j=\sum_{\ell\le j}b_\ell). Choose the sign at the central
layer as the reference sign, using the upper central layer for
odd dimension. With the other-sign density (alpha), we have
```
b_j <= alpha <= 2 F_j,
I >= I_j = 2(n-j)b_j,
I >= 2D alpha,
V = 4alpha(1-alpha) <= I.
```
The second influence lower bound follows by telescoping
((n-2\ell)b_\ell=(n-\ell)b_\ell-\ell b_\ell) across each
component of the reference-sign complement, then reflecting
the upper components. The logarithmic diagonal statistic
(L_n(j)) increases towards the center by the return-probability
formula. Thus the within-level entropy divided by (I) is
at most (1+L_n(j)\le3). One can replace 1 by
(U((n+1)/(2n))/\ln2), from the exact lower bound on the
mean of ((1+K')/n).

If (I_j\ge4), the maximum entropy of a nonnegative integer
with mean (I) gives (H(W)\le (I+1)\log_2(I+1)-I\log_2 I\le I).
The latter follows at (I=4) from (5^5\le 2^4 4^4);
the ratio decreases thereafter. Also (I_j) is increasing
for lower-side (j), since ((n-j)\binom n j=n\binom{n-1}j).

Otherwise, when (2F_j\le3/4), use the bias bound
(h_2(V)\le4\alpha\log_2(1/\alpha)). The conditional positive
degree has mean (I/V), so its entropy is at most
(\log_2(e I/V)) by the geometric maximum-entropy bound
after subtracting one. Since (V/I\le2/D), for (D\ge2)
it follows that
```
H/I <= 1 + L_n(j)
       + 2 [log_2(1/b_j) + log_2(e D/2)] / D.              (C)
```
Here (t\log_2(e/t)) increases on (0\le t\le1).
The first verifier uses (C) only when (D\ge2), verifies
the density premise exactly, and rounds the diagonal
majorant and the logarithms upwards by integer arithmetic.
The (j\le n/16) case is already settled analytically.

## Analytic range n>=4096

In the central boundary range of the finite-onset note,
(I_j\ge .33\sqrt n>4). Otherwise the same Stirling
argument applies here: for (n\ge4096), each of the at least
(.49\sqrt n-2) central atoms on the appropriate half-side
has mass at least (.34/\sqrt n), so (F_j<.35). Also
(D\ge\sqrt n). Apply (C), the diagonal bound (3) of the
finite-onset note, and
(\log_2(1/b_j)\le n(1-h_2(a))+\log_2(n+1)), with (a=j/n).
The result is the main note's boundary profile plus the error
```
4/sqrt(n) + 2 [log_2(n+1) + log_2(e D/2)]/D .
```
For (1/16<a\le1/4), (D\ge n/2), and this error is less
than .09 for (n\ge4096); the profile's gap below 4 is
at least (2/7), by concavity of its difference numerator.
For (1/4<a<1/2), (D\ge\sqrt n), and the error is less
than .65 there; the gap is at least (2\log_2(4/3)>.83).
These numerical comparisons are uniform because the logarithmic
error bounds are decreasing in (n) above 4096. The remaining
(j\le n/16) case has the exact near-endpoint proof. Thus the
analytic proof applies from 4096 onwards.

## Exact finite checks

The main checker covers every nonconstant symmetric sign through
dimension 12, up to the overall sign. The intermediate onset
checker applies (C) to dimensions 157 through 4095, or uses the
central and near-endpoint cases directly.

For dimensions 13 through 156, the gap checker calculates
the exact Krawtchouk spectral law of each layer and bounds
its logarithmic moment with one-sided rational logs.
The recurrence is
```
(j+1) K_(j+1)(k) = (N-2k)K_j(k) - (N-j+1)K_(j-1)(k),
K_0(k)=1, K_1(k)=N-2k .
```
With (j) fixed it tries to cover ([b_j,2F_j]cap[0,1])
by dyadic subintervals through depth eight. On each subinterval
it rounds the maximum of (h_2(V)) upwards and bounds
(V/I\) by the largest (V) divided by the smallest certified
(I). The function (s\log_2(e/s)\) increases on ([0,1]),
so this certifies the bound on the positive-degree entropy.
It may instead use the geometric maximum-entropy bound for all
degrees, or the cardinality bound. All logarithms are one-sided;
the tangent bound (log_2 q\le(q-1)\log_2 e\) prevents a
fixed absolute log error from dominating extremely small
influence.

The 44 endpoint groups not covered by the interval proof have
(n\le31) and (j\le5). For each, the central sign is fixed
positive and only the two outer level lists of length (j+1)
are enumerated. Only signs whose largest reflected boundary is
(j) are needed. The DC entropy term is bounded by
((1-p_0)\log_2 e\); nonconstant Fourier numerators are
integers and their logarithms are bounded directionally.
The check verifies 15,540 remaining patterns. The separate
157--4095 checker verifies 3,479,231 nontrivial scalar tail
inequalities. Together with the large-dimension proof and the
8,178 small signs these cover every dimension.

Reproduce with:
```sh
python3 -E -B -O papers/fei-symmetric-eventual-four/check.py
python3 -E -B -O papers/fei-symmetric-eventual-four/check-gap.py
python3 -E -B -O papers/fei-symmetric-eventual-four/check-onset.py
```
The Python checks are exact rational/integer checks, not a
Lean formalization of the analytic reduction.

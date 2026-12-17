# Explicit onset and separate block-symmetric asymptotics

This supplements the analytic draft, not the finite checker. The
single-block bound H<=4I holds for n>=1,000,000 by the estimates
below. The checker in the main note covers n<=12; these results
still do not settle all intermediate dimensions.

## Two finite logarithmic bounds

Retain the notation N=n-1, g, e_j, L_n(j) in the main note. First,
L_n(j)<=2 for every j. For a noise correlation rho in [0,1], set
q=(1-rho)/2. The return probability at layer j is
```
sum_l binom(j,l)binom(N-j,l) q^(2l)(1-q)^(N-2l).
```
Every summand is maximal at a central j. Consequently the same
is true of the heat-integral logarithmic statistic. For N=2m,
the normalized spectral law of the central layer is supported at
degree K'=2L, where L is beta-binomial with m trials and both shape
parameters 1/2. This follows from the Krawtchouk generating
polynomial (1-z^2)^m: the mass at L=l is
binom(2l,l) binom(2m-2l,m-l) / 4^m. For N=2m+1 the generating
polynomial is (1+z)(1-z^2)^m. The result is the same L law,
with K'=2L+B and Pr(B=1|L)=(L+1/2)/(m+1). In both cases
p=(K'+1)/(N+1) is at least E[Theta|L]=(L+1/2)/(m+1) for the
latent beta variable Theta. Jensen gives
E[-ln p]<=E[-ln Theta]=ln 4.

Second, if d=|j-N/2|>=sqrt(N)/2, and N>=2, we have
```
L_n(j) <= 1-log_2[(1+sqrt(1-4t))/2],
t=j(N-j)/(N(N-1)).                                    (3)
```
Indeed -ln[(K'+1)/(N+1)]<=H_N-H_K' by integral comparison
with harmonic numbers. Its expectation is the integral of
[return(rho)-rho^N]/(1-rho) on rho in [0,1]. In q coordinates,
the zero-th return term contributes
```
integral_0^(1/2) [(1-q)^N-(1-2q)^N]/q dq <= ln 2;
```
use the substitutions q and 2q and subtract near zero.
The l>=1 term is bounded by extending the q integration to one.
Its beta integral is
```
binom(j,l)binom(N-j,l) / [2l binom(N,2l)].
```
In the ratio, the paired factors, before the binomial prefactor
binom(2l,l), are
[(N-2i)^2/4-d^2]/[(N-2i)(N-2i-1)] for 0<=i<l.
The continuous function of u=N-2i here has derivative sign
d^2(2u-1)-u^2/4, nonnegative since d^2>=N/4 and 2<=u<=N.
Every paired factor is at most t. Since t<=1/4, sum using
```
sum_{l>=1} binom(2l,l) t^l/(2l)
 = -ln[(1+sqrt(1-4t))/2].
```
For a=j/n on the lower side (or after reflecting), (3) is
at most 1-log_2(1-a)+4/sqrt(n) for n>=10^6:
4|t-a(1-a)|<=6/n and the logarithm of 1+sqrt(.) has
base-two Lipschitz constant at most 1/ln 2.

## Using these bounds at n>=10^6

Call a boundary central when |j-(n-1)/2|<sqrt(n-1)/2.
For |j-n/2|<=.51 sqrt(n) elementary Stirling bounds give
b_j>=.6 * 2^(-n[1-h_2(j/n)])/sqrt(n)>=.34/sqrt(n).
Indeed the Stirling prefactor in this central interval exceeds
.6/sqrt(n), and Taylor's theorem gives n[1-h_2(j/n)]<=.8.
If a central boundary is present then I>=.33 sqrt(n).
Equation (1) from the main note now gives within-level entropy
at most 3I, and H(W)<=log_2(n+1)<I.

Otherwise each tail endpoint has F_j<=.34<1/e:
in the lower half, at least .488 sqrt(n) central atoms lie
strictly above the tail endpoint and at or below the central
weight, each of mass at least .34/sqrt(n). Reflect for the
other tail. Thus alpha<=.68, where alpha is the probability
of differing from the central sign. For alpha<=1/4 the
main note's entropy bound gives h_2(V)<=4alpha log_2(1/alpha);
for alpha between 1/4 and .68 the same bound follows from
h_2(V)<=1 and 4alpha log_2(1/alpha)>=1.
Charging also V log_2 n to inward boundaries bounds that
boundary's full bias-and-degree contribution per I_j by
```
4 F_j [log_2(1/F_j)+log_2 n]/I_j
 <= 2[1-h_2(a)]/(1-2a)+.082 .
```
Use the main note's geometric and binomial estimates, and
n-2j+1>=sqrt(n). Numerically the error bound follows from
4(1+2/n)log_2(n+1)/sqrt(n)+4/n<.082 for n>=10^6.

If the innermost reflected boundary j_* is at most n/16,
the exact entropy bound in the main note applies, with no
asymptotic errors. If j_*>n/16, boundaries a>=1/32 have
profile at most 3.8 before the errors: the concave numerator
-2a log_2 a-log_2(1-a)-4a is at least 6/32 at a=1/32 and
zero at 1/2, so the gap divided by 1-2a is at least .2.
Errors from (3) and the bias bound sum to less than .087.
Boundaries a<1/32 cost less than 6 per unit of I_j, using
L_n(j)<=2 and 1-h_2(a)<=1-2a. Their total I_j fraction is
at most 2n(n+1)2^(-.1n), by binomial bounds and
h_2(1/16)-h_2(1/32)>=log_2(15)/32>.1. This absorbs their
cost within the strict gap of the other boundaries. It
proves the explicit onset.

## Separate permutation symmetry in several blocks

Let f be invariant under independent permutations within
m blocks of sizes n_b. Let K_b be the Fourier degrees in
these blocks, V_b=Pr(K_b>0), and V=Pr(any K_b>0).
For a fixed block, fix the physical variables outside it.
The same boundary estimate in the main note applies to the
resulting symmetric slices; Parseval identifies their
average Fourier degree distribution with the marginal
distribution of K_b. For every such slice,
variance<=O(influence/sqrt(n_b)): a central boundary has
influence Omega(sqrt(n_b)), and otherwise geometric tail
charging gives the variance estimate. Thus
V_b<=O(I_b/sqrt(n_b)).

The entropy of the degree vector is at most its active-set
entropy plus sum_b V_b log_2 n_b. Conditional on nonempty
activity, encode the active block list and a stop symbol;
this bounds the active-set entropy by h_2(V) plus
O(log(m+1) sum_b V_b). Alternatively, use a prefix code for
labels with probability proportional to V_b, giving
h_2(V)+O(sum_b V_b)+sum_b V_b log_2[(sum_c V_c)/V_b].

Let alpha be the global minority density. Bound h_2(V) by
4 alpha log_2(1/alpha), and use entropy tensorization of
the minority indicator across blocks:
```
alpha log_2(1/alpha)
 <= sum_b E_outside [alpha_b log_2(1/alpha_b)].
```
Here alpha_b is the conditional density of the *global*
minority, possibly greater than 1/2. Replacing it by its
conditional minority density can only increase the right
side, since b log(1/b)>=(1-b)log(1/(1-b)) for b<=1/2.
On a slice with a central boundary, this bias cost is
negligible compared with that slice influence. On any
other slice, allocate it to the inward boundary components
as in the main note. This charges the same bias-and-within
profile to each block's influence, uniformly over its
slices, without paying the full global bias once per block.

Consequently H<=(4+o(1))I whenever
max_b log(n_b m+1)/sqrt(n_b) tends to zero. The weighted
active-set estimate gives a corresponding nonuniform
sufficient condition. This limit is sharp, since one block
may carry a point flip and all others be ignored.

This is an asymptotic statement, not an eventual exact four
for arbitrary block families. For example tribes with width
n and m asymptotic to c 2^n, for e^-c near .1, have ratio
slightly above four for large n. To see it, put p=2^-n,
q=1-p, x=q^m. The product of the complementary AND
indicators has squared norm x; its normalized Fourier law
is the product of m laws of entropy h_2(p)+p log_2(2^n-1),
each with zero-mode mass q. The OR sign consequently has
entropy h_2(4x(1-x))+4x[m(h_2(p)+p log_2(2^n-1))-h_2(x)]
and influence 2mnp q^(m-1). The main ratio term is
4+2log_2(e)/n+o(1/n), and the remaining numerator
h_2(4x(1-x))-4x h_2(x) is positive near x=.1.

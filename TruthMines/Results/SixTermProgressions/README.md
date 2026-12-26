# A lower bound for six-term progression-free sets

Write $r_6(N)$ for the maximum size of a subset of $[1,N]$ containing
no nonconstant six-term arithmetic progression. For all sufficiently
large $N$, [Statement.lean](Statement.lean) states `Claim.six_term_lower` and [Solution.lean](Solution.lean) proves

$$
r_6(N)\ge N\,2^{-4.999(\log_2 N)^{1/3}}.
$$

The theorem quantifies over all natural starting points and steps.
Reversal covers decreasing progressions. The asymptotic formula in
[Erdős problem 142](https://www.erdosproblems.com/142) remains open.

The closest bound we found is [Lewis, *Paired quadratic lifts*,
Theorem 1](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/paired-quadratic-lifts/main.tex#L74-L94).
For $L=\log_2 N$ its binary loss is $C_6 L^{1/3}+O(\log L)$, with

$$
C_6=3\big(2\log_2(3/2)\log_2(31104/1955)\big)^{1/3}
\approx 5.0145544162.
$$

Lewis uses the five-term bound for six terms. Here the sixth position
allows a larger set of pairs of quadratic digits. The gain in the size
bound is exponential in $L^{1/3}$.

## Where the sixth position enters

Call a row quadratic if all consecutive third differences vanish.
On the circle these differences need only vanish modulo the period.
Read two successive low-order prefixes of an integer in base $q$,
each divided by the corresponding power of $q$. Multiply the first
fraction by 36 to get $T$. Multiply the second by 64 and subtract 4
to get $U$. A quadratic row of integers gives circle quadratics of
periods 36 and 64 respectively.

[Strips.lean](Strips.lean) uses the following set of pairs, with all
intervals closed on the left and open on the right.

| $T$ | Permitted $U$ | Area in grid cells |
| --- | --- | ---: |
| $[0,1)$ | $[0,9)$ | 9 |
| $[1,4)$ | $[0,12)$ | 36 |
| $[4,8)$ | $[0,16)$ | 64 |
| $[8,9)$ | $[6,22)$ | 16 |
| $[9,12)$ | $[-4,0)\cup[12,16)$ | 24 |

The area as a fraction of the two circles is $149/2304$, up from
$1955/31104$. The key fact is that **every six-position row of such
pairs that is quadratic on both circles has an ordinary quadratic
first coordinate**.

Indeed $\Delta^3 T$ takes values in $\{0,36,-36\}$. Two successive
values sum to a multiple of 36 of absolute value strictly below 36,
by the coefficients $(-1,2,0,-2,1)$. Reversing if necessary, the
only case to exclude is $(36,-36,36)$. Subtracting 9 from the odd
positions makes $T$ quadratic. Number the entries from 0 to 5.
The six bounds $0\le T_i<12$ and the three difference equations give
$T_0<8$, $T_2<4$ and $T_4<4$. There are three cases.

* If $T_1<9$, then $T_0,T_2<1$, $T_1\ge8$ and $T_3,T_5\ge9$.
* If $T_1\ge9$ and $T_3<9$, then $T_2,T_4<1$, $T_3\ge8$ and $T_5\ge9$.
* Otherwise $T_1,T_3\ge9$.

In each case the indicated intervals for $U$ are incompatible with
$\Delta^3 U_i\in\{0,64,-64\}$. These three linear arithmetic checks
use a common integer denominator and keep the strict endpoints.
No assumption about alternation of the $U$ differences is needed.

Two examples illustrate the restrictions in this argument.

* With just five positions, $T=(11,23,3,23,11)/2$ and
  $U=(15,-4,11,-4,15)$ satisfy the table, with third differences
  $(36,-36)$ and $(-64,64)$.
* Moving the fourth interval back to $[0,16)$ would admit
  $T=(17,34,1,26,1,34)/3$ and $U=(0,-1,0,3,8,15)$. Here $U$ is
  quadratic, while the third differences of $T$ are $(36,-36,36)$.

## From the table to integers

[Alphabet.lean](Alphabet.lean) takes $q=5760000B$ and trims $B$ digits
at both ends of each first-coordinate cell. The lower digits of a
prefix perturb its leading digit by less than one digit unit. This
leaves a margin of at least $1/160000$ in $T$ from each integral cut
and exactly $149\cdot159998\cdot90000\,B^2=2145573180000\,B^2$
available pairs.

[Stability.lean](Stability.lean) puts $\sum_j T_j^2$ in a single bin
of width $1/H^2$, with $H=10^{20}(d+1)$ for $d$ pairs. For a quadratic
row $g$ of one first coordinate, completing squares gives

$$
H((g_0-g_1)^2+(g_2-g_1)^2)
\le H^2\Delta^4(g^2)_0+H\Delta^2(g^2)_0+g_1^2.
$$

After summing, the bin controls both differences on the right.
The resulting bound on the first two steps and quadraticity keep
each $T_j$ within $1/160000$ of its initial value. Thus each pair
stays in a single strip. In an ordinary strip the $U$ interval has
width at most 16, forcing all third differences to vanish. In the
last strip, quadrupling $U$ and subtracting 64 on the upper component
puts both components in $[-16,0)$ and gives the same conclusion.

[Quadratic.lean](Quadratic.lean) and [Coordinates.lean](Coordinates.lean)
turn the lifted prefixes into integer coordinates. The representative
at length $k$ is $m(x\bmod q^k)-q^k b_k$ with $m=4$ and a bit $b_k$
recording the subtraction above. Consecutive representatives differ
by a multiple of $q^k$. Dividing by $q^k$ gives a bounded coordinate.
An extra top digit makes the weighted sum telescope to $mx$.
[Norm.lean](Norm.lean) fixes the sum of squares of the coordinates.
Its fourth difference is six times the sum of squares of the second
differences, so every quadratic row left in this set has zero second
difference.

[Linear.lean](Linear.lean) applies [Lewis's distance test](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/five-terms/main.tex#L105-L157)
to both five-position windows. The linear alphabet has density
$199997/300000$. After binning the sum of the distances, the
coordinates with $m=2$ lift linear rows to linear rows. Their squared
norm has second difference twice the sum of squares of the steps.
[Counting.lean](Counting.lean) restricts that norm to a translate of
the preceding quadratic set. Thus all steps vanish. This proof reuses
the word counts and translation average from
[SevenTermProgressions](../SevenTermProgressions/README.md).

## The coefficient

[Scales.lean](Scales.lean) takes $4n$ quadratic pairs with $B=2^{8n}$
and $27n$ linear digits of base $300000q^{4n}$. Averaging over windows
of length $N$ gives, for $1\le N\le 2^{864n^3}$,

$$
N\le r_6(N)\,P(n)R^n,\qquad
R=\left(\frac{300000}{199997}\right)^{27}
\left(\frac{5760000^2}{2145573180000}\right)^4 2^{16}.
$$

Here $P$ is the explicit degree-six polynomial called
$\mathrm{overhead}$. The kernel verifies $R^5\le 2^{238}$ by integer
arithmetic. [Asymptotic.lean](Asymptotic.lean) bounds $P(n)$ by
$2^{n/1000}$ for large $n$ and takes
$n=\lfloor L^{1/3}/9.524\rfloor+1$.
The inequalities $9.524^3<864$ and $47.601/9.524<4.999$ give the
claimed bound for every sufficiently large $N$.

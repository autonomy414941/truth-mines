# Shorter templates for generalized Sidon sets

For each integer sum, a **template** allows at most $g$ ordered pairs
from $A\subseteq[0,W)$. A **$B_2[g]$ set** allows at most $g$ pairs
$x\le y$ from $S\subseteq[1,N]$. Both conventions include equal summands.
The template produces larger sets in the second convention.

[Plagne, Problem 2](https://www.cmls.polytechnique.fr/perso/plagne.alain/recentprogressBhg.pdf#page=6)
asks for the supremum $\mu_{2,g}$ of $|A|/\sqrt{1+\max A}$ over nonempty
templates, as part of a question for general orders of summation. A
template of size $K$ gives the lower bound $K/\sqrt W$.
The same template gives a coefficient $K/\sqrt{gW}$ for the size of
$B_2[g]$ sets relative to $\sqrt{gN}$.

## Comparison at fixed budget

[Martin and O'Bryant, Theorems 2(vi) and 4](https://personal.math.ubc.ca/~gerg/papers/downloads/CGSS.pdf#page=5)
use $K_0=g+2\lfloor g/3\rfloor+\lfloor g/6\rfloor$ points in
$W_0=3g-\lfloor g/3\rfloor+1$ positions. For $g=6q+r\ge6$,
[`template`](Templates.lean) gives $K=g+2\lfloor g/3\rfloor+\lfloor(g+1)/6\rfloor$
points with the following widths.

| $r$ | $K_0-11q$ | $K-11q$ | $W_0-16q$ | $W-16q$ |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 1 | 1 |
| 1 | 1 | 1 | 4 | 2 |
| 2 | 2 | 2 | 7 | 2 |
| 3 | 5 | 5 | 9 | 8 |
| 4 | 6 | 6 | 12 | 8 |
| 5 | 7 | 8 | 15 | 12 |

For instance, $g=17$ goes from 29 points in 47 positions to 30 in 44.
For every $r\ne0$, `template_improvement_scaled` proves

$$
\frac{K(g)^2}{W(g)}>d\frac{K_0(h)^2}{W_0(h)}
\qquad(h,d\ge1,\ dh\le g).
$$

Thus even taking the best smaller budget and scaling the old parameters
by a common integer leaves a strict improvement.

[Three additional templates](FiniteTemplates.lean) improve the ratio
$K^2/W$ further. Lean checks the points, every possible sum, and the
strict comparisons by kernel reduction.

| $g$ | Four blocks $(K,W)$ | Additional witness $(K,W)$ |
|---:|---:|---:|
| 12 | (22, 33) | (26, 46) |
| 14 | (24, 34) | (29, 49) |
| 16 | (28, 40) | (32, 52) |

The comparison concerns the general formula. Martin and O'Bryant also
give individual bounds for $2\le g\le11$ in their Theorem 3.
We leave optimality and attainment open. The leading constant of the
four-block formula as $g$ grows is unchanged. For the distinct problem
of the limit as $g\to\infty$, see
[Cilleruelo, Ruzsa and Vinuesa](https://arxiv.org/abs/0909.5024).

## Construction

Set $a=\lfloor g/3\rfloor$, $b=2a+(g\bmod 2)$,
$h=\lfloor(g+1)/6\rfloor$, $c=b+2h$, $\delta=(g-c)/2$,
$d=a+\delta$, $t=c+d+a+\mathbf{1}_{6\mid g}$ and $l=c+\delta$.
The template is

$$
[0,a)\ \cup\ (b+2[0,h))\ \cup\ [c,c+d)\ \cup\ [t,t+l).
$$

Shifting the alternating block according to parity lets the next
interval start earlier. It gains a place when $r=2,4$. For $r=5$ the
alternating block itself gains a point.
[`reps_bounds`](BlockCounts.lean) bounds the number of representations
from two progressions by measuring the possible first coordinates from
both endpoints. [`blockUnion4_bound`](BlockUnion4.lean) splits the sum at
$t,t+b,t+c,2t$. For example, between $t+b$ and $t+c$ the pairs from the
third block alone decrease fast enough to offset the new pairs from the
alternating and last blocks.

## Lifting the bound

[`bose_chowla`](BoseChowla.lean) constructs $p$ distinct residues $D$
modulo $m=p^2-1$ for each prime $p$. Their sums determine the residue
pair up to order. The [interleaving argument](Interleaving.lean) uses
$S=\{ma+i+1:a\in A,\ i\in D\}$. A sum determines the ordinary sum
of the two lower digits, including any carry. Thus only one upper-digit
sum can occur. Sorting the lifted pairs gives at most $g$ unordered
representations. In the ordered convention, `IsB2.ordered` gives
the bound $2g$ used in Martin and O'Bryant's $R(2g,N)$.

[Solution.lean](Solution.lean) (via [LowerBounds.lean](LowerBounds.lean)) proves the following unconditionally.

- `lower_at_prime` gives $Kp$ points in $[1,W(p^2-1)]$ for every prime $p$
  and every $g\ge6$. The general `lift_at_prime` also applies to the
  three extra witnesses.
- `uniform_arbitrarily_large` gives $|S|/\sqrt{gN}>\sqrt{578/475}$
  for arbitrarily large $N$ at each $g\ge18$.
- `even_arbitrarily_large` gives $|S|/\sqrt{gN}>13/\sqrt{138}$
  for arbitrarily large $N$ at each even $g\ge12$.

For **all sufficiently large** $N$, `lift_eventually` and
`lower_eventually` explicitly assume `RelativePrimeGaps`. For each fixed
natural $k$, this asks for a prime $p\le n$ with $k(n+1)\le(k+1)p$
once $n$ is large. Lean then gives the coefficient $K/\sqrt{gW}$
with a factor $k/(k+1)$. The prime number theorem supplies the input
outside this formalization. See
[Cilleruelo and Vinuesa, §2, equation (4) and case (c)](https://matematicas.uam.es/~franciscojavier.cilleruelo/Preprints/BhSchinzel.pdf#page=4)
for the classical transfer to the lower limit and the earlier template.


## Formal layout

All twelve claims are declared in [Statement.lean](Statement.lean) (`Claim.template`, `Claim.template_improvement`, `Claim.template_improvement_scaled`, `Claim.template_12`, `Claim.template_14`, `Claim.template_16`, `Claim.lift_at_prime`, `Claim.lower_at_prime`, `Claim.uniform_arbitrarily_large`, `Claim.even_arbitrarily_large`, `Claim.lift_eventually`, `Claim.lower_eventually`) and proved in [Solution.lean](Solution.lean).

# A quadratic bound for arbitrary tensor formats

Take any field $F$, a nonempty finite set of sites and positive integers
$d_i$. Let $T$ be an array over $F$ with local dimensions at most $d_i$.
Put

$$
 W=\sum_i\log_2 d_i,\qquad a_i=\frac{\log_2 d_i}{W},\qquad
 \delta=\min_{I}\left|\frac12-\sum_{i\in I}a_i\right|,\qquad
 K=\frac12-\delta .
$$

Suppose first that $W>0$. The largest possible flattening rank in this
format is $2^{WK}$. The theorem
[`TruthMines.Results.OddTensorRank.rectangular`](Rectangular.lean) gives

$$
 \widetilde R_F(T)\le
 2^{W\left(K+\min\{\delta,\ 9\delta^2,\ (5/2+176\delta)\delta^2\}\right)}.
$$

Here asymptotic rank is the infimum of normalized ranks of positive
Kronecker powers, with [decompositions in the original field](Format.lean).
The Lean theorem includes $W=0$, in which case the right side is one.

## Significance

[Yilin Liu, Theorem 4.1](https://hexagonmath.org/pdf/2611.00972v1#page=4)
bounds the excess of the normalized log rank over $K$ by
$O(\delta^{4/3})$. The new $O(\delta^2)$ estimate is uniform in the number
of sites, dimensions and field. The power two is optimal as a uniform
estimate. This follows by considering equal odd formats and using
[Huanyi Zhou, Theorem 5.23](https://arxiv.org/abs/2611.38525).
The previous [odd-order bound](README.md) treats the case of equal
dimension bounds and does not give a rate in terms of subset sums for
arbitrary formats.

For $n=2m+1$ equal dimensions $d$, the gap is $1/(2n)$.
[`odd_expansion`](OddSpecialization.lean) proves

$$
 \widetilde R_F(T)\le d^{m+5/(8n)+22/n^2}.
$$

Combining this with Zhou's lower bound gives

$$
 \frac18 \le \liminf_{m\to\infty} m(\sigma_{2m+1}(F)-m)
 \le \limsup_{m\to\infty} m(\sigma_{2m+1}(F)-m)
 \le \frac5{16}.
$$

The upper estimates are machine-checked here. The optimality argument
uses Zhou’s lower estimate as an external result. The exact
leading constant and the exact value in order three remain open here.

## Proof

Work in the CAT(0) space of a normalized price, with wire distances
bounded by one. Let $D$ be the diameter, and put $w=\sqrt{1-D}$.
The weighted variance inequality and the pairwise price bound give a
point of cost at most $(1+D)/4$. For $w\ge 1/3$ this already suffices.

For smaller $w$, use a diameter parametrized by length and put
$r_i(t)=d(x_i,h(t))$. The tangent argument in the
[odd-order proof](README.md#where-the-improvement-comes-from) supplies
Euclidean lower models for squared distance, touching at a dense set of
times. Denote the projected coordinate of such a model by $s$ and its
distances to the two foci by $a,b$. At a time $t$ to the right of a
minimizer, $s\le t$ and $r_i(t)^2=t^2-2ts+a^2$.

1. [Focus](Focus.lean) uses both $b\le D$ and the ellipse inequality
   $D+a+b\le 2$. The former gives $a^2\le 2Ds$, the latter
   $(2-D)a\le 2w^2+Ds$. The upper estimates agree at $Ds=2w^4$.
   To the left of the crossing use the former. To the right use the
   latter and $s\le t$. For $t\ge w$ this gives
   $D(r_i(t)^2-t^2)\le 4w^4(D-t)$.
   Thus the left group can be charged $t+2w^3(D-t)/D$ per unit of
   weight. The reverse estimate for the right group makes the two
   charges add to $D+2w^3$.
2. The minimum satisfies $r_i(c_i)\le\sqrt5\,w/2$, even at a corner.
   Indeed the model height squared is at most $w^2$. If the minimum
   were larger, the projection would lag by at least $w/2$ on the
   right and lead by at least $w/2$ on the left. The endpoint distances
   would have sum at least $\sqrt{(D+w)^2+4w^2}$, contradicting the
   pairwise bound $r_i(0)+r_i(D)\le1+w$ for $w>0$. When $w=0$ the
   minimum vanishes.
3. [Balance](Balance.lean) chooses a weighted median of the $c_i$.
   Each strict side has mass at most $K$. At ties both side estimates
   apply, so one can fill both sides to mass $K$, leaving mass exactly
   $2\delta$ at the median. [Clamp](Clamp.lean) restricts the median to
   $[w,D-w]$ and bounds the remaining charge by
   $(\sqrt5/2+w/10)w$ even when the median moves.
4. [Penalty](Penalty.lean) and [Weighted](Weighted.lean) combine
   $K(D+2w^3)+2\delta(\sqrt5/2+w/10)w$ with the variance bound.
   The leading excess comes from maximizing
   $-w^2/2+\sqrt5\,\delta w$. Both stated quadratic bounds include
   the higher-order terms.
5. [RealPrice](RealPrice.lean) puts one wire per site, of its own
   dimension, between the site and the chosen center. Contracting the
   central ends against $T$ yields the desired array. For a real price
   bound $U$, comparison of the $j$th power to a binary diagonal of
   $\lceil jU\rceil$ bits incurs at most $1/j$ bits of rounding per copy.
   The power comparison descends to the original field.

## Verification

The [Apache 2.0 provenance note](../../Core/NOTICE) covers the
existing comparison and geometry library.

```sh
lake build TruthMines.Results.OddTensorRank.OddSpecialization
python3 -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems \
  $(find TruthMines/Core/NumberTheory/Transcendence TruthMines/Results/OddTensorRank -name '*.lean' | sort)
```

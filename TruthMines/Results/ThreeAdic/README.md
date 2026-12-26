# Separating three infima of totally 3-adic heights

At the end of §1 of [Small totally p-adic algebraic numbers](https://arxiv.org/abs/1802.05923),
Pottmeyer asks for which primes, if any, the three height infima satisfy
$n_p<i_p<u_p$. [**totally_padic_separation**](Separation.lean) gives an
affirmative answer for **3**. The classification of all primes remains open.

Use the absolute logarithmic Weil height on the field of algebraic numbers
whose conjugates all lie in $\mathbb Q_3$. The infima over nonzero
nontorsion points are $n_3$ for all such points, $i_3$ for algebraic
integers and $u_3$ for algebraic units. A unit and its inverse must both be
integral over $\mathbb Z$. The formal definitions use [the full field](../../Core/NumberTheory/TotallyPadic/Orbit.lean)
and the [normalized height](../../Core/NumberTheory/Arith/AlgHeight/Defs.lean).
The proof checks nonemptiness of all three sets.

We prove the chain

$$
n_3\le\frac{\log 3}{4}
<\frac{401\log 3}{1600}\le i_3\le\frac{\log 2}{2}
<\frac{5\log 3-\log 12}{8}\le u_3 .
$$

## The missing inequality

Pottmeyer's [Theorem 1.2 and Corollary 5.4](https://arxiv.org/abs/1802.05923)
give the two required upper bounds. The lower bound for $i_3$ must
exceed $0.274653\ldots$ to separate it from that upper bound for $n_3$.
Pottmeyer's [weighted error estimates, §6](https://arxiv.org/abs/2611.40795)
report a numerical lower bound of $0.2441$ for $i_3$. Our
[integral bound](Integers.lean) is $0.275339\ldots$ and applies in all degrees.

### Construction and verification

For an integer polynomial $F(Y)$ of degree $d$ let $L$ be the sum of the
absolute values of its coefficients. Require $3^m\mid F(z^2)$ for every
$z\in\mathbb Z_3$. For a totally 3-adic algebraic integer $x$ such that
$F(x^2)\ne 0$, the [adelic product formula](Bounds.lean) then yields

$$
m\log 3\le \log L+2d\,h(x).
$$

The [two polynomials](Certificates.lean) give the following data.

| $d$ | $m$ | $L$ |
| ---: | ---: | ---: |
| 109 | 91 | 172021975633511678 |
| 186 | 157 | 1709456394049903005798932108060 |

Both satisfy $3^{2d+1}L^4\le 3^{4m}$. This gives
$h(x)\ge(1/4+1/(8d))\log 3$ when the corresponding value is nonzero.

To find the factors, we used lattice reduction with different required
3-adic valuations on squares near 0 and near 1. We then selected products
by linear programming on local valuations and sampled logarithms on the
complex unit circle, followed by integer optimization of the exponents.
We repeated the search excluding residual factors of the first polynomial.
The exact coefficient sum of each expanded product captures cancellation
across the factors. No optimization output or numerical bound is trusted.

* [Dense arithmetic](Dense.lean) expands the factorizations by integer
  convolution. Lean checks the inequalities on the coefficient sums.
* [Finite differences](Differences.lean) reduce the full local test to
  $F(j^2)$ for $0\le j\le d$. Evenness covers $-d$ through $d$. The
  $(2d+1)$st difference vanishes, so divisibility propagates to all
  nonnegative integers. Density gives the estimate on $\mathbb Z_3$.
* After removing powers of $Y,1-Y,1+2Y,Y+2$, the two residual products
  have a [Bézout identity modulo two](Parity.lean). A common integral
  root would make $1/2$ integral. The elementary factors give only zero,
  roots of unity, the nonintegral case $x^2=-1/2$, and the explicit
  height $\log 2/2$ for $x^2=-2$.

### The two ends of the chain

For the [nonintegral example](Quartic.lean) use
$3X^4+2X^3-X^2+2X+3$. Its traces $s=x+1/x$ satisfy $3s^2+2s=7$.
[Hensel lifting](Split.lean) gives both traces and both square roots of
each discriminant in $\mathbb Q_3$. At infinity the traces lie strictly
between $-2$ and $2$. At each finite place the two reciprocal pairs
together contribute at most $-\log |3|_v$ by [the trace identities](Circle.lean).
Their four heights sum to at most $\log 3$. The [Frobenius estimate](../../Core/NumberTheory/TotallyPadic/Local.lean)
excludes torsion and reuses the [Alpöge–Anonymous–Claude calculation modulo the principal ideal](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41683.lean#L12-L26)
adapted in the relative height theorem.

For [units](Units.lean), apply the product formula to
$(Y-1)^2(Y+2)(2Y+1)$ at $Y=x^2$. Its coefficient sum is 12.
With $Y=1+3t$ the product is $3^4t^2(t+1)(2t+1)$, divisible by $3^5$.
This elementary estimate suffices to separate units from the [integral
example](Examples.lean) $\sqrt{-2}$. The exact infima remain undetermined.

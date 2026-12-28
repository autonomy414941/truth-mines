# Power-free values with varying coefficients

Fix a degree bound $d$, an integer $k\ge2$ and $\varepsilon>0$.
Let $f\in\mathbb Z[X]$ have degree at most $d$ and be separable over
$\mathbb Q$. Let $N$ be a positive integer and $H$ a real number
bounding $N$ and the absolute values of all coefficients of $f$.
Write $\rho_f(q)$ for the number of roots modulo $q$ and put

$$
D_m(N)=\#\{0\le n<N:f(n)\ne0,\ m^k\mid f(n)\},\qquad
\beta_m=\rho_f(m^k)/m^k.
$$

[`power_distribution`](Distribution.lean) proves

$$
\sum_{m\ge1}\left|D_m(N)-N\beta_m\right|
\ll_{d,k,\varepsilon} N^{1/k}H^\varepsilon.
$$

The absolute values are inside the sum. All positive moduli occur.
In particular, with $\delta_f=\prod_p(1-\beta_p)$, the number of
$k$-free values in this interval of inputs is

$$
N\delta_f + O_{d,k,\varepsilon}(N^{1/k} H^\varepsilon).
$$

See [`power_free`](Distribution.lean) and [`squarefree_values`](First.lean).
The proof uses the convergent Euler product from
[PolynomialPowerFree](../PolynomialPowerFree/README.md).
The conventions allow reducible polynomials, nonprimitive polynomials and
nonzero constants. Negative values are tested by absolute value.
The zero polynomial is inseparable. The Lean sum starts at $m=0$,
whose discrepancy vanishes for $k\ge2$.

## The first power-free value

Now let $H\ge1$ bound just the coefficients. Suppose that for each
prime $p$ there is some input where $p^k\nmid f(n)$. Then

$$
\delta_f \gg_{d,k,\varepsilon} H^{-\varepsilon},\qquad
\min\{n\ge0:f(n)\text{ is } k\text{-free}\}
\ll_{d,k,\varepsilon} H^\varepsilon.
$$

These are [`density_lower`](Lower.lean) and
[`first_power_free`](First.lean). The second bound is on the **input**.
All constants are existential.

## Short arithmetic progressions

For $a\ge0$, $q\ge1$, $\gcd(a,q)=1$, and $1\le N\le H$ with $a,q\le H$,
[`squarefree_progressions`](Results.lean) gives

$$
\#\{0\le n<N:a+qn\text{ is squarefree}\}
=N\prod_{p\nmid q}(1-p^{-2})+O_\varepsilon(N^{1/2} H^\varepsilon).
$$

This includes every positive integer step. It gives a relative
power saving as soon as $N\ge H^\alpha$ for fixed $\alpha>0$,
by taking $\varepsilon<\alpha/2$ and using
$\prod_{p\nmid q}(1-p^{-2})\ge 1/\zeta(2)$.

## What changes with the coefficients

* [Granville, Theorems 1 and 3](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf#page=2)
  obtained the fixed-polynomial density and the subpolynomial gap
  between ordinary squarefree numbers under $abc$. The latter gap is
  already a consequence of that work combined with Family 382.
  [Pandey, Theorem 1.1](https://arxiv.org/pdf/2401.13981#page=2)
  gives a short-interval asymptotic down to an exponent below $1/5$.
  [Nunes, Theorem 1.1](https://arxiv.org/pdf/1605.03347#page=2)
  gives an asymptotic for squarefree moduli $q\le X^{25/36-\eta}$
  for integers up to $X$. Here the length in the error term is the
  number of terms in the progression, and the step can be composite
  with repeated factors.
* [Kerr and Wongcharoenbhorn, Theorem 1.1](https://arxiv.org/pdf/2610.33628#page=2)
  prove a power saving on average over a coefficient box.
  [PolynomialPowerFree](../PolynomialPowerFree/README.md) has a weighted
  discrepancy estimate for each fixed polynomial. Its projection and
  constants can depend on that polynomial. [SquarefreeBoxes](../SquarefreeBoxes/README.md)
  treats a fixed multivariate polynomial, allowing entire exceptional
  sets of parameters in its fibre estimate.
* Here the estimate is pointwise for **every** separable specialization,
  even along an algebraic locus of coefficients. Neither coefficient
  averaging nor a restriction on the size of the discriminant relative
  to the interval is needed.

## Proof

1. **Maximal residue classes.** Cover the solutions modulo $p^e$ by
   maximal disjoint classes modulo powers of $p$. Take one centre per
   class. At a centre minimizing the product of its $p$-adic distances
   to the other centres, [all Lagrange basis polynomials](Pivot.lean)
   have norm at most one throughout the nearest-neighbour ball.
   If there were more than $d+1$ classes, [interpolation](CellCount.lean)
   would fill the parent class of this centre, contradicting maximality.
   Chinese remaindering and removal of integer zeros give the
   [pointwise discrepancy](Precision.lean) $(d+1)^{\omega(m)}+d$,
   including at bad primes.

2. **Choosing a family after seeing the coefficients.** Suppose
   uniformity fails along a sequence. In an ultraproduct choose a
   transcendence basis from the positive and negative parts of the
   coefficients. Over these parameters take a nonzero polynomial
   multiple of the varying polynomial, then its radical. This gives
   a single integral family $Q(t,X)$ with a nonzero generic Bézout
   identity against its derivative in $X$. [Divisibility transfers](Specialize.lean)
   first for a fixed power of $Q$. Separability of the original
   specializations gives $f\mid Q(t,X)$ over $\mathbb Q$.
   The selected parameters avoid every fixed nonzero exceptional
   polynomial on a set belonging to the ultrafilter.

3. **Keeping the gain at bad primes.** Multiply the specialized
   Bézout constant by the content of $f$ and take absolute value
   to get $D>0$. Write $g=m/\gcd(m,D)$. At a nonzero value of $Q$
   write $(Q,Q')=U(V,W)$ with $V,W$ coprime. Then $U$ divides the
   Bézout constant. Gauss's lemma gives $m^k\mid D V$ whenever
   $m^k\mid f(n)$, hence $g^k\mid V$. This yields the
   [valuation difference](Detection.lean) needed by the spacing proof
   even at primes dividing $U$.

4. **Uniform spacing.** The [short-interval form](../SquarefreeBoxes/Uniform.lean)
   of the arithmetic Jacobian estimate separates the length of the
   interval from the height used in the estimate. Apply it at threshold
   $T^{k-1}$ with $T=N^{1/k}$. The inputs $n<2N$ with $f(n)\ne0$
   admitting a modulus with $g>T$ cost $O(T H^\eta)$, for an
   arbitrarily small fixed $\eta>0$. The input $0$ and the roots of $Q$
   cost a bounded number. [Compactness](Compactness.lean) gives
   this bound and $D\le A H^L$ with uniform $A,L$ for $H\ge2N$.
   This is where the exceptional sets in the spacing estimate disappear.

5. **Doubling.** Sum $|D_m(2N)-2D_m(N)|$ over any finite set of
   positive moduli. For $g\le T$ there are at most $T\tau(D)$ choices
   and the local discrepancy bound applies. For $g>T$ use spacing
   and the divisor bound for each nonzero $f(n)$. Choosing the divisor
   exponents after $L$ gives a [total cost](Doubling.lean) $O(T H^\eta)$.
   A finite sum of discrepancies is bounded independently of $N$ by
   periodicity. If it exceeded $C T H^\eta$ for a sufficiently large
   $C$ and $1/k+\eta<1$, the [excess would at least double](Amplify.lean)
   under $(N,H)\mapsto(2N,2H)$. This contradiction gives a bound
   independent of the finite set. Finally take the sum over all moduli.

6. **Density.** Outside the primes dividing $D$, a [collision in the
   last lift](Collision.lean) contradicts the Bézout identity. Thus
   $\beta_p\le(d+1)/p^k$ there. At every prime, admissibility gives
   $1-\beta_p\ge p^{-k}$ and the maximal class argument gives
   $\beta_p\le(d+1)/p$. Comparison with a [fixed positive product](Baseline.lean)
   now costs at most a constant per exceptional prime.
   This costs $O(H^\eta)$ in total. [Balancing](Balance.lean) the
   lower bound against the counting error gives the first-value estimate.

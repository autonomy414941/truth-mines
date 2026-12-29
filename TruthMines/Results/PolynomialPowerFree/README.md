# Power-free values of a separable polynomial

Let $F\in\mathbb Z[X]$ be separable over $\mathbb Q$. For a positive
integer $q$, let $\rho_F(q)$ be the number of roots of $F$ modulo $q$.
For every fixed integer $k\ge2$ and $\epsilon>0$,
[`TruthMines.Results.PolynomialPowerFree.power_free`](Solution.lean) gives

$$
\#\{0\le n<N:\ p^k\nmid F(n)\text{ for every prime }p\}
=N\prod_p\left(1-\frac{\rho_F(p^k)}{p^k}\right)
+O_{F,k,\epsilon}\left(N^{1/k+\epsilon}\right).
$$

[`local_density`](Solution.lean) proves convergence of the product and
positivity exactly when no prime power $p^k$ divides every value.
[`squarefree_values`](Solution.lean) states the squarefree case directly
with Mathlib's `Squarefree` predicate on $\mathbb Z$. The error there
is $O_{F,\epsilon}(N^{1/2+\epsilon})$, independently of the degree in
the exponent. Both negative values and integer roots are allowed.
An integer root contributes zero to the count.

## A stronger distribution theorem

Let $D_m(N)$ count $0\le n<N$ with $F(n)\ne0$ and $m^k\mid F(n)$.
For every $0\le \sigma<k-1$, [`power_distribution`](Solution.lean) proves
summability and the bound

$$
\sum_{m\ge1} m^\sigma
\left|D_m(N)-N\frac{\rho_F(m^k)}{m^k}\right|
\ll_{F,k,\sigma,\epsilon} N^{(1+\sigma)/k+\epsilon}.
$$

The formal sum starts at zero, with the term at zero equal to zero.
The absolute values are **inside** the sum. This permits the use of
inclusion-exclusion without cancellation in the errors.

## Comparison

[Granville](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf) obtained the
squarefree density assuming abc. [Murty and Pasten, Theorem 1.1](https://people.math.harvard.edu/~hpasten/preprints/SqfErrIJNT.pdf#page=1)
gave a logarithmic saving in the error under abc.
[Family 020](https://github.com/openai/math/blob/main/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/manuscript.pdf)
gives the squarefree density for irreducible quartics and the
$(d-2)$-power-free density in degrees four through eight under the
local condition. [Tomar](https://aixiv.online/pdf/2612.03518#page=1)
covers further ranges of $k$ relative to the degree. The repository's
quartic transfer result (previously in the removed `experiments/quartic-squarefree-primes-in-progressions` directory)
also studies prime arguments. Here we count at integer arguments.
The estimate applies to every degree and every
$k\ge2$, including reducible separable polynomials.

## Proof

1. [BelyiDivisors](../../Core/NumberTheory/PowerFree/BelyiDivisors.lean) applies a polynomial Belyi construction at
   the roots of $F$. After clearing denominators it gives $P,T\in\mathbb Z[X]$
   and nonzero integers $B,D$ with $F\mid T$,
   $\deg T=1+\deg P\ge2$ and $P(P-D)\mid B T^w$ for some $w$.
2. Write $Q(y)=|y|/\operatorname{rad}(|y|)$ for $y\ne0$, and $Q(0)=0$.
   [BelyiDivisors](../../Core/NumberTheory/PowerFree/BelyiDivisors.lean) uses the
   primitive reduction of $(P(n),D-P(n),-D)$. A large $Q(F(n))$
   forces the ratio of the product radical to the height to be
   $\ll_F (n+1)/Q(F(n))$ away from a fixed finite set. The cover has bounded multiplicity.
   Apply the [uniform signed count](../../Core/NumberTheory/AbcCounting/SignedTriples.lean)
   to obtain a bound uniform in $Y>0$,
   $$
   Y\,\#\{0\le n<N: Q(F(n))\ge Y\}\ll_{F,\epsilon}N^{1+\epsilon}.
   $$
3. [MomentBounds](../../Core/NumberTheory/PowerFree/MomentBounds.lean) turns
   this into $\sum_m m^{k-1}D_m(N)\ll_{F,\epsilon}N^{1+\epsilon}$.
   The crucial divisibility is $m^{k-1}\mid Q(F(n))$ whenever
   $F(n)\ne0$ and $m^k\mid F(n)$. Counting complete periods gives
   matching estimates on [sums of root counts](../../Core/NumberTheory/PowerFree/PeriodicCRT.lean).
4. [PeriodicCRT](../../Core/NumberTheory/PowerFree/PeriodicCRT.lean) splits at $m=N^{1/k}$.
   Below the split, sum the incomplete-period errors. Above it, bound
   both tails with the weighted estimates. [EulerSieve](../../Core/NumberTheory/PowerFree/EulerSieve.lean) passes
   from the absolute discrepancy to the Euler product using finite
   inclusion-exclusion and a limit.

## Files

- `Statement.lean`: `module` specification declaring `Claim.power_distribution`,
  `Claim.local_density`, `Claim.power_free`, and `Claim.squarefree_values`.
- `Solution.lean`: `module` proofs of all four claims from
  `TruthMines.Core.NumberTheory.PowerFree.BelyiDivisors`.

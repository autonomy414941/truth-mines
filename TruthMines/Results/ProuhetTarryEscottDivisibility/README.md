# Sharp prime-power thresholds for the ideal Prouhet–Tarry–Escott constant

Let $n=k+1$. Suppose two lists of $n$ integers have equal sums of like
powers of orders $1,\ldots,k$. Put $C=\prod_i a_i-\prod_i b_i$. Equivalently,
the two monic polynomials with these roots differ by the constant
$c=(-1)^n C$. Over $\mathbb Z_p$ we start with the polynomial identity.
All lower bounds allow repeated entries, arbitrary signs and zero constant.

## Main results

For a prime $p$ and a positive integer $t$, define $T(p,t)$ by the table
below. Set $T(p,0)=0$.

| Prime | Exponent | $T(p,t)$ |
| --- | --- | ---: |
| $2$ | $1$ | $2$ |
| $2$ | $t\ge2$ | $5\cdot 2^{t-2}$ |
| $3$ | $t\ge1$ | $3^t$ |
| $p\ge5$ | $t\ge1$ | $(p-1)p^{t-1}=\varphi(p^t)$ |

**Lower bound.** For $k\ge T(p,t)$ the two multisets agree modulo $p^t$,
including all multiplicities, and
$$
p^t k!\mid C.
$$
[PrimePowerBounds.lean](PrimePowerBounds.lean) proves both conclusions
over the integers and the $p$-adic integers. The names are
`Moments.balanced_threshold`, `Moments.threshold_factorial`,
`Padic.balanced_threshold` and `Padic.threshold_factorial`.

**Sharp uniform threshold over $\mathbb Z_p$.** For every $t>0$ the bound
fails at $k=T(p,t)-1$. Both lists in the counterexample are injective, and
$c\ne0$ makes their images disjoint. Thus $T(p,t)$ is the least starting
degree for which divisibility holds at **every** subsequent degree. This
also proves sharpness for matching residues, since matching implies the
divisibility. See `Padic.threshold_counterexample` and `Padic.threshold_iff`
in [LocalSharpness.lean](LocalSharpness.lean). This is a local sharpness
statement. It makes no claim that the examples lift to rational integers.

**Existence and prescribed constants.** For $k<p^s$, every nonzero
multiple of $p^s k!$ in $\mathbb Z_p$ occurs as the constant of two split
monic polynomials of degree $k+1$ with simple roots. In particular there
are such ideal pairs for *every prime and every positive size*. For
$T(p,s)\le k<p^s$ this gives the exact set of possible nonzero constants.
See `Padic.all_sizes`, `Padic.exists_pair` and `Padic.constant_iff` in
[AllSizes.lean](AllSizes.lean). The shared [Vieta–Newton identities](../../Core/Algebra/IdealPte.lean)
give the equal power sums from the polynomial identity. The existence of
nontrivial integer pairs at size eleven remains open.

## Comparison

[Filaseta and Markovich, p. 4](https://people.math.sc.edu/filaseta/papers/PTEProblemPaper2016Submitted.pdf#page=4)
asked for 2-adic existence for all $n\ge3$ and for $p$-adic existence at
$n=11$ for every prime. [Giraudin, §1 and Remark 10.3](https://hexagonmath.org/pdf/2611.00057v1#page=2)
describes the Rees–Smyth construction for $p>n$, their question for
$p\le n$, and special sizes admitting local solutions. The earlier
[size-eleven package](../ProuhetTarryEscott11/README.md) solved the
3-adic case at that size, including symmetry and the minimum valuation.
The general construction here answers both existence questions without
requiring symmetry. Simple-root Hensel lifting already gives existence
for sufficiently small shifts. The quantitative result gives an explicit
range and identifies precisely when the lower and upper bounds coincide.

[Coppersmith, Mossinghoff, Scheinerman and VanderKam, §2.1](https://arxiv.org/pdf/2304.11254#page=4)
summarize the factorial divisor of Kleiman, the Rees–Smyth divisor
$p^{j+1}$ for $jp<n$, and further restrictions. The previous uniform
theorem in this package gave $p^t k!$ for $k\ge t\varphi(p^t)$,
$t\ge2$, $k\ge6$, with separate refinements at $2^3$ and $3^2$.
The new thresholds remove the growing multiplier $t$. For example,
the lower bounds on $v_p(C)$ change as follows.

| $k$ | $p$ | Earlier uniform bounds here | New |
| ---: | ---: | ---: | ---: |
| 20 | 2 | 21 | 22 |
| 20 | 5 | 5 | 6 |
| 27 | 3 | 15 | 16 |

These comparisons concern necessary divisibility and do not assume any
nontrivial integer solution at the indicated sizes.

## Earlier integer results

**Size ten.** For every natural number $e$, the power $3^e$ divides the
difference of products of every pair of ten-term integer lists with equal
power sums of orders 1 through 9 if and only if $e\le 6$.
This is `size_10_pow3_dvd_iff` in [Sharpness.lean](Sharpness.lean).

**Size eleven.**
For two lists of eleven integers with equal power sums of orders 1 through 10,
`size_11_divisibility` proves

$$
2^{11} 3^6 5^3 7^2 \mid \prod_i a_i - \prod_i b_i.
$$

Both statements allow repeated and negative entries, with no symmetry or
primitivity hypothesis. They include zero product difference, for which
divisibility is automatic. At size eleven we obtain a necessary condition.
Existence of a nontrivial integer solution and sharpness of the exponents at
that size remain outside the result.

### Prior work at sizes ten and eleven

At size ten, [Coppersmith, Mossinghoff, Scheinerman and VanderKam, Table 1](https://arxiv.org/pdf/2304.11254#page=7)
list $3^4$ as the required power of three. The lower bound here is $3^6$.
For sharpness, `size_10_witness` checks the first of the two solutions found by
[Borwein, Lisoněk and Percival](https://www.daemonology.net/papers/pte.pdf#page=7).
It verifies all nine moment equations and $3^7\nmid C$ by kernel reduction.
The witness is symmetric. The lower bound applies to arbitrary integer lists.

[Filaseta and Markovich](https://people.math.sc.edu/filaseta/papers/PTEProblemPaper2016Submitted.pdf)
use the constant difference of the two monic root polynomials and ask for
stronger 2-adic bounds at sizes 10 through 12. [Bera and Nair](https://doi.org/10.4064/aa230810-29-12)
give improvements at 10 and 12. The size-eleven comparison is as follows.

| Source | Hypotheses at size eleven | Lower bound on the exponent of 2 | Lower bound on the exponent of 3 |
| --- | --- | ---: | ---: |
| [Coppersmith et al., Table 1, second column](https://arxiv.org/pdf/2304.11254#page=7) | General ideal integer solutions | 8 | 4 |
| [Giraudin, Theorem 9.7 and Corollary 9.10](https://hexagonmath.org/pdf/2611.00057v1#page=14) | Symmetric solutions over the 2-adic integers, including symmetric integer solutions | 11 | — |
| `size_11_divisibility` | General integer lists satisfying the moment equations | 11 | 6 |

At odd size, the symmetry in the second row pairs one list with the negative
of the other after translation. Giraudin's sharpness examples in Theorem 10.1
have quadratic entries over the 2-adic integers. Our theorem concerns rational
integers. The exponents of 5 and 7 agree with Table 1. The other required
primes 11, 13, 17 and 19 in that table are independent of the improvement
here and are not included in the Lean conclusion.

For the general bound, [Coppersmith et al., §2.1 and Proposition 2.1(i)](https://arxiv.org/pdf/2304.11254#page=4)
record Kleiman's factorial divisor and the Rees–Smyth divisor
$p^{j+1}$ for a prime $p$ and a positive integer $j$ with $jp<n$.
At $n=11$ these two results together give lower bounds 8 and 4 at 2 and 3.
The search record (previously in the removed `experiments/prouhet-tarry-escott-divisibility` directory)
also lists Giraudin's subsequent work on symmetric solutions at sizes 13 and 15.
The [Formal Conjectures contribution](https://github.com/google-deepmind/formal-conjectures/pull/8203)
in that search treats existence of ideal pairs. Its Prouhet–Tarry–Escott
statements do not give the divisibility bounds here.

### Earlier uniform statements

Write $n=k+1$. The predicate `Moments a b` requires equal sums of the
$j$-th powers for every $1\le j\le k$. Write $C=\prod_i a_i-\prod_i b_i$.
In the monic polynomial convention the constant is $(-1)^n C$, as shown by
`product_identity` in [Primorial.lean](Primorial.lean). All results apply
to each pair of lists individually. Write $P(k)=\prod_{p\le k,\ p\text{ prime}}p$.

| Theorem in the namespace `TruthMines.Results.ProuhetTarryEscottDivisibility` | Further hypotheses | Divisor of $C$ |
| --- | --- | --- |
| `Moments.primorial_factorial` | Any $k\ge 0$ | $P(k)\,k!$ |
| `Moments.prime_power_threshold` | $p$ prime, $t=s+1\ge 2$, $k\ge 6$, $t(p-1)p^{t-1}\le k$ | $p^t k!$ |
| `Moments.mul_8_factorial_dvd` | $k\ge 10$ | $8k!$ |
| `Moments.mul_9_factorial_dvd` | $k\ge 9$ | $9k!$ |
| `Moments.mul_12_primorial_factorial_dvd` | $k\ge 10$ | $12P(k)\,k!$ |

The last line specializes to the displayed size-eleven result at $k=10$.
The entry point is [Divisibility.lean](Divisibility.lean).

## Proof

1. [PowerSums](PowerSums.lean) uses Newton's identities to express the
   difference of the next power sums as $(-1)^{n+1}nC$ and proves that a
   common translation preserves $C$.
2. For a positive period $q$, `Balanced` means equality of sums of all
   integer-valued $q$-periodic functions, equivalently equality of residue
   counts. Assuming this agreement, [MixedDifferences](MixedDifferences.lean)
   transfers pointwise divisibility of $\Delta_1^k\Delta_q f$ to the difference of the two sums
   of $f$, where $\Delta_h f(x)=f(x+h)-f(x)$. The proof constructs integer
   antidifferences on the whole of $\mathbb Z$ and handles the kernel by
   successively removing monomials. Applied to $x^{k+1}$ this gives
   $qk!\mid C$. In [Primorial](Primorial.lean), reduction of the monic
   polynomials modulo each prime dividing $C$ supplies matching multiplicities.
3. [PrimePowers](PrimePowers.lean) shows that if the lists match modulo
   $q=p^s$ and $mq(p-1)\le k$, then every discrepancy modulo $pq$ is
   divisible by $p^m$. A nonzero discrepancy puts at least $p^m$ entries
   of each list in a common class modulo $q$. The earlier
   [Concentration](Concentration.lean) bound uses this to force a
   large valuation. The new argument rules out the discrepancy itself.
4. [ResidueLifting](ResidueLifting.lean) substitutes $r+p^s X$ and
   divides out the common power of $p$. Its exponent is the sum of
   counts in the classes above $r$ at levels $1,\ldots,s$. Modulo
   $p^2$ the factors from outside the class multiply to an affine
   polynomial with unit constant term. If the new counts differ,
   the normalized constant is a unit. The two reductions then have
   disjoint supports, so every root multiplicity is divisible by $h=p^m$.
5. [SplitFibres](SplitFibres.lean) and [ThickRoots](ThickRoots.lean)
   exclude this configuration for $h\ge5$. If the reductions are
   $uU^h,vV^h$ with $U,V$ monic of degree $d>0$, then $u=v$ modulo
   $p$ and $U=V+c_0$ modulo $p$ for a unit $c_0$. Multiplicities retain
   $h-1$ copies of the corresponding factor modulo $p^2$. The first
   polynomial has form $uU^h+U^{h-1}L$ with $L=0$ modulo $p$ and
   $\deg L\le d+1$. Multiply the constant difference by $V+c_0$
   and reduce modulo $V^{h-1}$. This would make the remainder of
   $u(V+c_0)^{h+1}$ have degree at most $d+1$. An interior binomial
   coefficient at $3\le j<h-1$ survives modulo $p^2$, so the degree
   is at least $3d$.
6. [SmallDifferences](SmallDifferences.lean), [SmallFibres](SmallFibres.lean)
   and [SmallPrimes](SmallPrimes.lean) handle the lower multiplicities.
   At 3 the three discrepancies in each class agree modulo 9. A nonzero
   triple modulo 9 forces a single-class side whose first Taylor
   coefficient vanishes at both other classes, a contradiction. At 2 a
   discrepancy divisible by 4 and nonzero modulo 8 forces another in the
   sibling class. Its even size makes the outside factor constant modulo 4.
   Vanishing of two Taylor coefficients then forces divisibility by 8.
7. [Core/Algebra/MixedDifferences](../../Core/Algebra/MixedDifferences.lean) gives both the
   exact and finite-precision transfer for integer-valued functionals.
   [PadicTransfer](PadicTransfer.lean) uses integer representatives at
   sufficiently high precision, allowing for the denominators of every
   monomial elimination. This proves the bounds over $\mathbb Z_p$ and
   recovers the earlier [size-eleven lower bound](../ProuhetTarryEscott11/TriadicLowerBound.lean).
8. For sharpness, [PadicComposition](PadicComposition.lean) pulls back
   each root along $(X^p-X)/p$. Hensel's lemma gives one simple preimage
   in each class modulo $p$. This multiplies the size by $p$ and the
   constant by $p^n$. The multiples of $p$ among $1,\ldots,pn-1$
   show that $p^{n-1}(n-1)!\mid(pn-1)!$, preserving failure at the
   next exponent. The initial sizes are 2 and 5 for $p=2$, 3 for
   $p=3$, and $p-1$ otherwise. In the last case one polynomial has
   $p-1$ distinct roots in $p\mathbb Z_p$, and its shift by one
   reduces to $X^{p-1}-1$.
9. For prescribed constants use the consecutive roots $0,\ldots,k$.
   At each root the derivative divides $k!$ by a forward difference
   identity. Rescale by $p^s$ and divide out the derivative and $p^s$.
   The shifted equation reduces to a linear equation modulo $p$, and
   the $k+1$ lifts lie in disjoint residue classes.

## Verification

```sh
lake build TruthMines.Results.ProuhetTarryEscottDivisibility.Divisibility
python3 -E -B tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/Results/ProuhetTarryEscottDivisibility/*.lean
```

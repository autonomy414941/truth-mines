# Divisibility of the ideal Prouhet–Tarry–Escott constant

**Size ten.** For every natural number $e$, the power $3^e$ divides the
difference of products of every pair of ten-term integer lists with equal
power sums of orders 1 through 9 if and only if $e\le 6$.
This is `size_ten_three_power_iff` in [Sharpness.lean](Sharpness.lean).

**Size eleven.**
For two lists of eleven integers with equal power sums of orders 1 through 10,
`size_eleven_divisibility` proves

$$
2^{11} 3^6 5^3 7^2 \mid \prod_i a_i - \prod_i b_i.
$$

Both statements allow repeated and negative entries, with no symmetry or
primitivity hypothesis. They include zero product difference, for which
divisibility is automatic. At size eleven we obtain a necessary condition.
Existence of a nontrivial integer solution and sharpness of the exponents at
that size remain outside the result.

## Comparison with prior work

At size ten, [Coppersmith, Mossinghoff, Scheinerman and VanderKam, Table 1](https://arxiv.org/pdf/2304.11254#page=7)
list $3^4$ as the required power of three. The lower bound here is $3^6$.
For sharpness, `size_ten_witness` checks the first of the two solutions found by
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
| `size_eleven_divisibility` | General integer lists satisfying the moment equations | 11 | 6 |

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
The [search record](../../experiments/prouhet-tarry-escott-divisibility/prior-work.md)
also lists Giraudin's subsequent work on symmetric solutions at sizes 13 and 15.
The [Formal Conjectures contribution](https://github.com/google-deepmind/formal-conjectures/pull/8203)
in that search treats existence of ideal pairs. Its Prouhet–Tarry–Escott
statements do not give the divisibility bounds here.

## Uniform statements

Write $n=k+1$. The predicate `Moments a b` requires equal sums of the
$j$-th powers for every $1\le j\le k$. Write $C=\prod_i a_i-\prod_i b_i$.
In the monic polynomial convention the constant is $(-1)^n C$, as shown by
`product_identity` in [Primorial.lean](Primorial.lean). All results apply
to each pair of lists individually. Write $P(k)=\prod_{p\le k,\ p\text{ prime}}p$.

| Theorem in the namespace `TruthMines.ProuhetTarryEscottDivisibility` | Further hypotheses | Divisor of $C$ |
| --- | --- | --- |
| `Moments.primorial_factorial` | Any $k\ge 0$ | $P(k)\,k!$ |
| `Moments.prime_power_threshold` | $p$ prime, $t=s+1\ge 2$, $k\ge 6$, $t(p-1)p^{t-1}\le k$ | $p^t k!$ |
| `Moments.eight_factorial` | $k\ge 10$ | $8k!$ |
| `Moments.nine_factorial` | $k\ge 9$ | $9k!$ |
| `Moments.twelve_primorial_factorial` | $k\ge 10$ | $12P(k)\,k!$ |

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
   of each list in a common class modulo $q$. Translation gives
   $q^{p^m}\mid C$ in [Concentration](Concentration.lean).
   [Thresholds](Thresholds.lean) compares this exponent with the exponent
   in $qk!$ using Legendre's bound and checks the small exceptions to the
   estimate directly.
4. The first few degrees require correlations between residue counts.
   In [Dyadic](Dyadic.lean), for $k=10,11$ the discrepancies $d_r$ modulo
   8 satisfy $4\mid d_r$ and $8\mid d_r+d_{r+2}$. A mismatch forces
   $2^{12}\mid C$. In [Ternary](Ternary.lean), for $9\le k\le 11$
   the three discrepancies modulo 9 above any one class modulo 3 agree
   modulo 9 and sum to zero. A mismatch forces $3^6\mid C$.
   In either case exact agreement instead supplies the full period
   as an extra factor by step 2.

## Verification

```sh
lake build TruthMines.ProuhetTarryEscottDivisibility.Divisibility
python3 -E -B tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/ProuhetTarryEscottDivisibility/*.lean
```

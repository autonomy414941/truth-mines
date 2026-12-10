# Simultaneous Jumps of Euler's Totient and the Sum-of-Divisors Function Across Shifts

## Problem Statement and Context

For integers $n \ge 1$ and shift $h \ge 1$, the **simultaneous jump equations** ask when Euler's
totient function $\varphi$ and the sum-of-divisors function $\sigma$ both advance by the exact
shift $h$:
$$\varphi(n + h) = \varphi(n) + h \qquad \text{and} \qquad \sigma(n + h) = \sigma(n) + h.$$

Every prime pair $(n, n + h)$ satisfies both equations identically. At shift $h = 12$
([OEIS A056777](https://oeis.org/A056777)), Himaghna Roy Choudhury and Shicheng Wei
([arXiv:2606.10331](https://arxiv.org/abs/2606.10331)) proved that composite solutions exist—every
prime quadruplet $(p, p+2, p+6, p+8)$ yields the semiprime solution $n = p(p+8)$,
$n + 12 = (p+2)(p+6)$—and conjectured that primes and such prime-quadruplet semiprimes exhaust all
solutions for $h = 12$.

In December 2026, Owen Blume and Jacob Mayle
([arXiv:2612.11267v1](https://arxiv.org/abs/2612.11267)) initiated the study of simultaneous jumps
across **general shifts $h \ge 1$** for squarefree integers:
- **Blume–Mayle Theorem 1**: If $8 \nmid h$ and both $n$ and $n + h$ are **squarefree** composite
  integers satisfying the simultaneous jump equations, then $n = p(p + 2a)$ and
  $n + h = (p + a - b)(p + a + b)$ for a prime quadruplet $(p, p+a-b, p+a+b, p+2a)$, forcing
  $4 \mid h$ and $h = a^2 - b^2 \ge 12$.
- **Blume–Mayle Theorem 2**: Products of $k = 3$ distinct primes satisfy the simultaneous jump
  equations if and only if $n = p(p+d)(p+e)$ and $n+h = (p+b)(p+c)(p+f)$ are prime triplets with
  $d + e = b + c + f$, $de = bc + bf + cf$, $h = bcf$, $32 \mid h$, and sharp minimum $h \ge 320$
  ([OEIS A383393](https://oeis.org/A383393), attained at $(7337, 7657)$).

## Transparent Prior-Art Separation

- **Fixed shift $h = 12$ (`OEIS A056777`)**: Roy Choudhury and Wei (`arXiv:2606.10331`) studied
  $h = 12$ (`https://github.com/bvrtoverfitprimes/integersequencetesting`). Benjamin Stanley Frohman
  (`https://doi.org/10.5281/zenodo.25011249`, `BenFrohman/p2q-regime2`) formalized extensive
  constraints on the specific fixed-shift regime $n = p^2 q$, $N = n + 12$ (including ruling out
  squarefree 3-prime partners at $h = 12$), and `Kuberwastaken/c5-k4` noted the additive defect
  invariance $K(x) = \sigma(x) + \varphi(x) - 2x$ at $h = 12$. We do **not** claim the additive
  defect identity itself or $h = 12$ specific exclusions as standalone novelties.
- **General shifts $h \ge 1$ (this package)**: All main theorems in
  `TruthMines/TotientDivisorJumpShifts/` address **general shifts $h \ge 1$** advancing
  Blume and Mayle (`arXiv:2612.11267v1`) beyond the squarefree and $k \le 3$ boundary.

## Summary of Machine-Checked Results

1. **`InvariantsAndPrimePowerRigidity.lean` (Verified)**:
   - Cototient invariance $n - \varphi(n) = (n+h) - \varphi(n+h)$, aliquot invariance
     $\sigma(n) - n = \sigma(n+h) - (n+h)$, and jump-defect invariance
     $\operatorname{jumpDefect}(n) = \varphi(n) + \sigma(n) - 2n$.
   - Exact characterization $\operatorname{jumpDefect}(m) = 2 \iff m = pq$ ($p < q$ primes),
     unconditional exclusion of prime squares $p^2$ at either endpoint for all $h \ge 1$, and
     exclusion of pure prime-power pairs $(p^a, q^b)$ for all $h \ge 1$.
2. **`UnconditionalNonMultipleOfFour.lean` (Verified — Main Theorem 1)**:
   - **Theorem (`simultaneousJump_iff_prime_pair_of_not_four_dvd`)**: For **all** $n \ge 2$ and
     $h \ge 1$ with $4 \nmid h$ (with **zero** squarefree hypothesis),
     $$\operatorname{SimultaneousJump}(n, h) \iff n \text{ is prime and } n + h \text{ is prime}.$$
3. **`NonSquarefreeThreeFactorThreshold.lean` (Verified — Main Theorem 2)**:
   - Sharp non-squarefree obstruction to Blume–Mayle Theorem 1 for $8 \nmid h$: complete
     classification and sharp shift threshold $h \ge 852$ among composite pairs with
     $\Omega(n), \Omega(n+h) \le 3$ not both squarefree, attained at
     $(2431, 3283) = (11 \cdot 13 \cdot 17,\ 7^2 \cdot 67)$ with $8 \nmid 852$
     (plus higher-multiplicity witness $(26411, 26999) = (7^4 \cdot 11,\ 7^2 \cdot 19 \cdot 29)$
     at $h = 588$, $8 \nmid 588$).
4. **`FourPrimeDivisibilityAndEvenJumps.lean` (Verified — Main Theorem 3)**:
   - Universal divisibility $32 \mid h$ (`four_prime_thirty_two_dvd_shift`) for all four-prime
     jump pairs (odd or even); discovery and cubic shift characterization of **even** four-prime
     jumps $(2 p_2 p_3 p_4,\ 2 q_2 q_3 q_4)$ (impossible for $k = 2, 3$), forcing $96 \mid h$,
     strict interlacing $p_2 < q_2 < q_3 < p_3 < p_4 < q_4$, and certified witness
     $(817594718,\ 817595486) = (2 \cdot 379 \cdot 1009 \cdot 1069,\ 2 \cdot 461 \cdot 571 \cdot 1553)$
     at $h = 768$.
5. **`IdealPteFourPrimeThreshold.lean` (Verified — Main Theorem 4)**:
   - For four-prime jumps preserving $(e_1, e_2, e_3)$, proof of oddness, strict root
     interlacing, $576 \mid h$, sharp minimum $h \ge 5760$, and exact equivalence at $h = 5760$
     with OEIS `A022012` prime octuplets $(p, p+2, p+6, p+12, p+14, p+20, p+24, p+26)$
     (attained at $p = 17$, $(657169, 662929)$).
6. **`Questions.lean` (Verified — Frontier Registry)**:
   - Registers all five settled theorems and the two remaining open problems
     (`LengthTwelveSimultaneousJumpSemiprimeConjecture` and `InfinitelyManyKPrimeSimultaneousJumps`).

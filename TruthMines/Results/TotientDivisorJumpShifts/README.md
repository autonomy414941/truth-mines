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
  `TruthMines/Results/TotientDivisorJumpShifts/` address **general shifts $h \ge 1$** advancing
  Blume and Mayle (`arXiv:2612.11267v1`) beyond the squarefree and $k \le 3$ boundary.

## Summary of Machine-Checked Results

1. **`InvariantsAndPrimePowerRigidity.lean` (Verified)**:
   - Cototient invariance $n - \varphi(n) = (n+h) - \varphi(n+h)$ (with $p^k - \varphi(p^k) = p^{k-1}$
     for prime powers, `prime_pow_cototient`), aliquot invariance $\sigma(n) - n = \sigma(n+h) - (n+h)$,
     and jump-defect invariance $\operatorname{jumpDefect}(n) = \varphi(n) + \sigma(n) - 2n$.
   - Exact characterization $\operatorname{jumpDefect}(m) = 2 \iff m = pq$ ($p < q$ primes),
     unconditional exclusion of prime squares $p^2$ at either endpoint for all $h \ge 1$
     (`not_prime_sq_left_of_simultaneousJump`, `not_prime_sq_right_of_simultaneousJump`), and
     exclusion of arbitrary prime-power pairs $(p^a, q^b)$ with at least one composite exponent
     $a \ge 2$ or $b \ge 2$—in particular all composite prime-power pairs $a, b \ge 2$—for every
     shift $h \ge 1$ (`not_prime_pow_pair_of_simultaneousJump`,
     `not_composite_prime_pow_pair_of_simultaneousJump`).
2. **`UnconditionalNonMultipleOf4.lean` (Verified — Main Theorem 1)**:
   - **Theorem (`simultaneousJump_iff_prime_pair_of_not_4_dvd`)**: For **all** $n \ge 2$ and
     $h \ge 1$ with $4 \nmid h$ (with **zero** squarefree hypothesis),
     $$\operatorname{SimultaneousJump}(n, h) \iff n \text{ is prime and } n + h \text{ is prime}.$$
3. **`NonSquarefreeThresholdFor3Factors.lean` (Verified — Main Theorem 2)**:
   - Sharp non-squarefree obstruction to Blume–Mayle Theorem 1 for $8 \nmid h$: complete
     classification and sharp shift threshold $h \ge 852$ among composite pairs with
     $\Omega(n), \Omega(n+h) \le 3$ not both squarefree, attained at
     $(2431, 3283) = (11 \cdot 13 \cdot 17,\ 7^2 \cdot 67)$ with $8 \nmid 852$
     (plus higher-multiplicity witness $(26411, 26999) = (7^4 \cdot 11,\ 7^2 \cdot 19 \cdot 29)$
     at $h = 588$, $8 \nmid 588$).
4. **`DivisibilityAndEvenJumpsFor4Primes.lean` (Verified — Main Theorem 3)**:
   - Proves $32 \mid h$ for odd four-prime jump pairs (`shift_divisible_by_32_of_odd_4_primes`) and
     $96 \mid h$ for even four-prime jump pairs (`even_4_prime_cubic_shift_and_interlacing`),
     establishing universal divisibility $32 \mid h$ (`shift_divisible_by_32_of_4_primes`) across
     both parities; establishes the cubic shift characterization of **even** four-prime jumps
     $(2 p_2 p_3 p_4,\ 2 q_2 q_3 q_4)$ (impossible for $k = 2, 3$), strict root interlacing
     $p_2 < q_2 < q_3 < p_3 < p_4 < q_4$, and certified witness
     $(817594718,\ 817595486) = (2 \cdot 379 \cdot 1009 \cdot 1069,\ 2 \cdot 461 \cdot 571 \cdot 1553)$
     at $h = 768$.
5. **`IdealPteThresholdFor4Primes.lean` (Verified — Main Theorem 4)**:
   - For four-prime jumps preserving $(e_1, e_2, e_3)$, proof of oddness, strict root
     interlacing, $576 \mid h$, sharp minimum $h \ge 5760$, and exact equivalence at $h = 5760$
     with OEIS `A022012` prime octuplets $(p, p+2, p+6, p+12, p+14, p+20, p+24, p+26)$
     (attained at $p = 17$, $(657169, 662929)$ with $256 \nmid 5760$,
     `not_256_dvd_minimal_pte_shift`).
6. **`Statement.lean` & `Solution.lean` (Verified — Claims & Entry Point)**:
   - `Statement.lean` defines the core predicates and states all five headline `Claim.*` propositions (`Claim.unconditionalNonMultipleOf4JumpPrimality`, `Claim.primeSquareSimultaneousJumpExclusion`, `Claim.nonSquarefreeFactorCount3MinimalShift`, `Claim.shiftDivisibleBy32Of4Primes`, `Claim.idealPteThresholdFor4Primes`), and `Solution.lean` proves the corresponding public theorems.

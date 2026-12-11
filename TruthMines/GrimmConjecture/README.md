# Grimm's Conjecture: Smooth-Kernel Hall Equivalence, Sharp Triple-Smooth Threshold, Prime-Gap Bounds, and Barriers

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) of **Grimm's Conjecture** (Carl Albert Grimm, *Amer. Math. Monthly* **76**:1126–1128, 1969) and **Weak Grimm's Conjecture** (Grimm 1969; Erdős and Selfridge, 1971).

## Problem Statement and Context

> **Grimm's Conjecture (1969).** *If $n, n + 1, \dots, n + k - 1$ are $k$ consecutive composite integers, then there exist $k$ pairwise distinct primes $p_0, p_1, \dots, p_{k-1}$ such that $p_i \mid (n + i)$ for every $0 \le i < k$.*
>
> **Weak Grimm's Conjecture (Grimm 1969; Erdős–Selfridge 1971).** *The product $\prod_{i=0}^{k-1} (n + i)$ of $k$ consecutive composite integers has at least $k$ distinct prime factors.*

Grimm's Conjecture is one of the central open problems on the multiplicative structure of prime gaps (Guy, *Unsolved Problems in Number Theory*, Problem B32): as Erdős and Selfridge (1971) observed, even **Weak Grimm's Conjecture** forces prime gaps $p_{m+1} - p_m$ to obey power-saving bounds $p_{m+1} - p_m \ll p_m^{1/2 + o(1)}$ strictly stronger than all known unconditional prime-gap theorems (including the Baker–Harman–Pintz record $p_{m+1} - p_m \ll p_m^{0.525}$). Unconditionally, Ramachandra, Shorey, and Tijdeman (1975, 1976) proved Grimm's Conjecture for $k \ll (\log n / \log \log n)^3$ using Baker's theory of linear forms in logarithms, Laishram and Shorey (2006) verified it for $n \le 1.9 \times 10^{10}$, Arevalo (2026) extended computational verification to $10^{12}$, Laishram and Murty (2012) proved $g(2^m) < 2^m$ for all $m \ge 3$, and Yu (Dec 3, 2026, Zenodo `doi:10.5281/zenodo.24774846`, unformalized paper proof) proved that arbitrary intervals $[n, n + k - 1]$ ($n \ge 2$) of length $k \ge 64$ with at most three $(k - 1)$-smooth members satisfy Grimm's distinct-prime-divisor property.

## Summary of Formalized Results

1. **Non-Weakening Smooth-Kernel Hall Equivalence and Low-Rank Theorems (`Defs.lean`)**:
   - Defines `IsComposite`, `IsCompositeBlock`, `HasDistinctPrimeDivisors` (with `Fin k` equivalence `hasDistinctPrimeDivisors_iff_fin`), `GrimmPrimeDivisorConjecture`, `HasWeakGrimmCount`, `WeakGrimmPrimeDivisorConjecture`, and `grimmPrimeDivisorConjecture_implies_weak`.
   - Constructs a structurally recursive, `WellFounded.fix`-free smoothness engine (`stripFactor`, `stripBelow`, `isSmoothLtBool`) certified equivalent to `(k - 1)`-smoothness (`smoothKernel_eq_computable`).
   - Proves the **Non-Weakening Smooth-Kernel Hall Equivalence** (`hasDistinctPrimeDivisors_iff_smoothKernel_hall`): for every $n \ge 2$ and $k \in \mathbb{N}$, $[n, n + k - 1]$ admits pairwise distinct prime divisors **if and only if** its $(k - 1)$-smooth kernel `smoothKernel n k` satisfies Hall's Marriage Condition $\forall T \subseteq \mathrm{smoothKernel}(n, k),\, |T| \le |\bigcup_{x \in T} \mathrm{primeFactors}(x)|$.
   - Proves the **Bertrand Composite-Run Lower Bound** (`add_two_le_start_of_isCompositeBlock`: every nonempty composite block $[n, n + k - 1]$ satisfies $k + 2 \le n$) and **Composite-Block Anti-Divisibility** (`not_dvd_of_lt_mem_compositeBlock`), together with `hasDistinctPrimeDivisors_of_smoothKernel_card_le_one`, the sharp `k ≥ 4` threshold `hasDistinctPrimeDivisors_of_smoothKernel_card_le_two` (paired with `smoothKernel_two_three_card_and_failure` on $[2, 3, 4]$), `grimm_of_smoothKernel_card_le_two`, and `grimm_of_length_le_three`.

2. **Sharp $k \ge 6$ Triple-Smooth Threshold and All-Length Composite Resolution (`SmoothKernelSharpThreshold.lean`)**:
   - **Improvements over Yu (Dec 2026, `doi:10.5281/zenodo.24774846`)**: lowers the $k \ge 64$ length threshold for intervals $[n, n + k - 1]$ ($n \ge 2$) having at most three $(k - 1)$-smooth members down to the **exact sharp threshold $k \ge 6$** (`hasDistinctPrimeDivisors_of_smoothKernel_card_le_three`), certified sharp at $k = 5, n = 8$ (`[8, 9, 10, 11, 12]`, `smoothKernel = {8, 9, 12}`, `smoothKernel_eight_five_card_and_failure`).
   - **Elementary Dyadic Power-of-Two Sandwich (`five_mul_start_le_three_mul_sq_of_three_subset_two_primes`)**: refines the classical Pólya–Erdős–Selfridge quadratic drop $n \le (k - 1)^2$ (`start_le_sq_of_three_subset_two_primes`) to $5 n \le 3 (k - 1)^2$ for $12 \le k \le n$ with zero Baker/transcendence machinery, then forces $\ge 4$ distinct $(k - 1)$-smooth multiples via `card_smoothKernel_ge_of_pairwise_coprime` on odd-shift coprime quadruples $\{s, s + 2, s + 4, s + 6\}$ ($k \ge 44$), explicit coprime quadruples ($26 \le k \le 43$), and a single-pass balanced-tree sliding-window kernel scan ($6 \le k \le 25$).
   - **Unconditional Composite Resolutions**: proves Grimm's Conjecture unconditionally for all composite blocks of length $k \le 5$ (`grimm_of_length_le_five`) and for **all** composite blocks of *every* length $k \in \mathbb{N}$ having at most three $(k - 1)$-smooth members (`grimm_of_smoothKernel_card_le_three`).

3. **Erdős–Selfridge Factorial–Prime-Counting Bounds and Sub-Baker–Harman–Pintz Gap Consequences (`ErdosSelfridgePrimeGapBounds.lean`)**:
   - Proves exact coprime divisibility $k! \cdot \prod_{p > k,\, p \mid B} p \mid \prod_{x=n}^{n+k-1} x$ (`factorial_mul_largePrimeSupport_prod_dvd_blockProduct`) and the universal Weak-Grimm inequality $k! \cdot (k + 1)^{k - \pi(k)} \le (n + k - 1)^k$ (`weakGrimm_factorial_mul_pow_le`).
   - Proves $(k + 1)^k \le 3^k \cdot k!$ (`succ_pow_le_three_pow_mul_factorial`) directly in $\mathbb{N}$ via the binomial theorem and $2^{j-1} \le j!$ (zero real analysis) and derives the general arbitrary-modulus sieve power-saving theorem (`weakGrimm_general_modulus_power_saving`): for every modulus $a \ge 1$ and composite run of length $k \ge a$, Weak Grimm implies $(k + 1)^{(2a - \varphi(a))k} \le (k + 1)^{a \pi(a)} (6n)^{ak}$.
   - Instantiating $A = \prod_{p \le 349} p$ ($70$ primes) proves in pure integer arithmetic that $40 A < 21 (2A - \varphi(A))$ (effective exponent $A / (2A - \varphi(A)) \approx 0.524959 < 21 / 40 = 0.525$), certifying that Weak Grimm (and hence Grimm's Conjecture) forces composite-run lengths strictly below the unconditional Baker–Harman–Pintz (2001) prime-gap exponent (`weakGrimm_forces_sub_baker_harman_pintz_composite_runs`, `grimm_forces_sub_baker_harman_pintz_composite_runs`).

4. **Structural and Algorithmic Barriers (`HallMarginAndGreedyBarriers.lean`)**:
   - **Infinite Hall-Margin-Zero Composite-Run Barrier** (`infinitely_many_hall_margin_zero_composite_runs`): for every $t \ge 1$ and $a = 6t + 3$, $[2^a - 1, 2^a, 2^a + 1]$ is a composite run ($7 \mid 2^a - 1$, $2 \mid 2^a$, $3 \mid 2^a + 1$) whose smooth kernel contains the nonempty subset $T = \{2^a\}$ with zero Hall surplus ($|N(T)| - |T| = 0$; cf. Arevalo 2026, Proposition 5.2), ruling out uniform strict Hall-expansion arguments $|N(T)| \ge |T| + 1$.
   - **Sequential Greedy Prime-Assignment Deadlock Barrier** (`greedy_largest_and_smallest_prime_deadlocks_on_composite_runs`): formalizes sequential left-to-right prime selection with certified minimum-unused-prime (`greedySmallestStep_picks_minimum`) and maximum-unused-prime (`greedyLargestStep_picks_maximum`) specifications, proving that largest-prime-first deadlocks on the composite run $[24, 25, 26, 27]$ at $27 = 3^3$ while smallest-prime-first deadlocks on $[90, 91, 92, 93, 94, 95, 96]$ at $96 = 2^5 \cdot 3$, even though both runs satisfy `HasDistinctPrimeDivisors`.
   - **Laishram–Murty Unconditional Dyadic Grimm-Function Barrier** (`not_hasDistinctPrimeDivisors_dyadic_block`, sharp at $m = 2$ via `hasDistinctPrimeDivisors_dyadic_two`): proves $\neg \mathrm{HasDistinctPrimeDivisors}(2^m + 1, 2^m)$ ($g(2^m) < 2^m$) for every $m \ge 3$ (Laishram and Murty, *Michigan Math. J.* **61**:151–160, 2012, Theorem 1.1) via a self-contained finite-set pigeonhole argument comparing the $2^{m-2}$ multiples of $4$ in $[2^m + 1, 2^{m+1}]$ against the $\le 2^{m-2} - 1$ primes $\le 2^{m-1}$.

5. **Frontier Registry (`Questions.lean`)**:
   - Registers `GrimmConsecutiveCompositeQuestion` and `WeakGrimmPrimeCountQuestion` as open `@[open_question]` declarations alongside five settled `@[open_question]` theorems.

## Module Layout

| File | Main Declarations |
| :--- | :--- |
| `Defs.lean` | `IsCompositeBlock`, `HasDistinctPrimeDivisors`, `GrimmPrimeDivisorConjecture`, `WeakGrimmPrimeDivisorConjecture`, `smoothKernel`, `hasDistinctPrimeDivisors_iff_smoothKernel_hall`, `add_two_le_start_of_isCompositeBlock`, `hasDistinctPrimeDivisors_of_smoothKernel_card_le_two`, `grimm_of_length_le_three` |
| `SmoothKernelSharpThreshold.lean` | `start_le_sq_of_three_subset_two_primes`, `five_mul_start_le_three_mul_sq_of_three_subset_two_primes`, `card_smoothKernel_ge_of_pairwise_coprime`, `hasDistinctPrimeDivisors_of_smoothKernel_card_le_three`, `smoothKernel_eight_five_card_and_failure`, `grimm_of_length_le_five`, `grimm_of_smoothKernel_card_le_three` |
| `ErdosSelfridgePrimeGapBounds.lean` | `factorial_mul_largePrimeSupport_prod_dvd_blockProduct`, `weakGrimm_factorial_mul_pow_le`, `succ_pow_le_three_pow_mul_factorial`, `weakGrimm_general_modulus_power_saving`, `weakGrimm_forces_sub_baker_harman_pintz_composite_runs` |
| `HallMarginAndGreedyBarriers.lean` | `infinitely_many_hall_margin_zero_composite_runs`, `greedySmallestStep_picks_minimum`, `greedyLargestStep_picks_maximum`, `greedy_largest_and_smallest_prime_deadlocks_on_composite_runs`, `not_hasDistinctPrimeDivisors_dyadic_block`, `hasDistinctPrimeDivisors_dyadic_two` |
| `Questions.lean` | `GrimmConsecutiveCompositeQuestion`, `WeakGrimmPrimeCountQuestion`, and five settled `@[open_question]` registrations |

## Verification

```bash
python3 tools/verify_lean.py --standalone --jobs 1 --lean-bin /usr/local/bin/lean-mathlib TruthMines/GrimmConjecture/*.lean
python3 tools/check_submission.py --diff upstream/main
```

## References

- C. A. Grimm, *A conjecture on consecutive composite numbers*, Amer. Math. Monthly **76** (1969), 1126–1128.
- P. Erdős and J. L. Selfridge, *Some problems on the prime factors of consecutive integers. II*, Proc. Washington State Univ. Conf. Number Theory (Pullman, Wash., 1971), pp. 13–21.
- K. Ramachandra, T. N. Shorey, and R. Tijdeman, *On Grimm's problem relating to factorisation of a block of consecutive integers. I, II*, J. Reine Angew. Math. **273** (1975), 109–124; **288** (1976), 192–201.
- R. C. Baker, G. Harman, and J. Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. (3) **83** (2001), 532–562.
- S. Laishram and T. N. Shorey, *Grimm's conjecture on consecutive integers*, Int. J. Number Theory **2** (2006), 207–211.
- S. Laishram and M. Ram Murty, *Grimm's conjecture and smooth numbers*, Michigan Math. J. **61** (2012), 151–160.
- F. Arevalo, *Grimm's conjecture, verified to $10^{12}$*, 2026 (`https://fabianarevalo.com/grimm`).
- Y. Yu, *Grimm's Conjecture Holds for $k \ge 64$ When $\le 3$ Block Members Have All Prime Divisors $< k$*, Zenodo preprint `doi:10.5281/zenodo.24774846` (Dec 3, 2026).

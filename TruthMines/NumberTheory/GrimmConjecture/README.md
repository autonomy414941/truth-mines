# Grimm's Conjecture: Smooth-Kernel Hall Equivalence, Sharp Triple-Smooth Threshold, and Conditional Prime-Gap Bounds

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) of **Grimm's Conjecture** (Carl Albert Grimm, *Amer. Math. Monthly* **76**:1126–1128, 1969) and **Weak Grimm's Conjecture** (Grimm 1969; Erdős and Selfridge, 1971).

## Problem Statement and Context

> **Grimm's Conjecture (1969).** *If $n, n + 1, \dots, n + k - 1$ are $k$ consecutive composite integers, then there exist $k$ pairwise distinct primes $p_0, p_1, \dots, p_{k-1}$ such that $p_i \mid (n + i)$ for every $0 \le i < k$.*
>
> **Weak Grimm's Conjecture (Grimm 1969; Erdős–Selfridge 1971).** *The product $\prod_{i=0}^{k-1} (n + i)$ of $k$ consecutive composite integers has at least $k$ distinct prime factors.*

Both conjectures remain open. The results below give an equivalent Hall condition, prove special cases of Grimm's conjecture, and derive explicit inequalities for lengths of composite runs under Weak Grimm.

## Summary of Formalized Results

1. **Non-Weakening Smooth-Kernel Hall Equivalence and Low-Rank Theorems (`Proof/Defs.lean`)**:
   - Defines `IsComposite`, `IsCompositeBlock`, `HasDistinctPrimeDivisors` (with `Fin k` equivalence `hasDistinctPrimeDivisors_iff_fin`), `GrimmPrimeDivisorConjecture`, `HasWeakGrimmCount`, `WeakGrimmPrimeDivisorConjecture`, and `grimmPrimeDivisorConjecture_implies_weak`.
   - Constructs a structurally recursive, `WellFounded.fix`-free smoothness engine (`stripFactor`, `stripBelow`, `isSmoothLtBool`) certified equivalent to `(k - 1)`-smoothness (`smoothKernel_eq_computable`).
   - Proves the **Non-Weakening Smooth-Kernel Hall Equivalence** (`hasDistinctPrimeDivisors_iff_smoothKernel_hall`): for every $n \ge 2$ and $k \in \mathbb{N}$, $[n, n + k - 1]$ admits pairwise distinct prime divisors **if and only if** its $(k - 1)$-smooth kernel `smoothKernel n k` satisfies Hall's Marriage Condition $\forall T \subseteq \mathrm{smoothKernel}(n, k),\, |T| \le |\bigcup_{x \in T} \mathrm{primeFactors}(x)|$.
   - Proves the **Bertrand Composite-Run Lower Bound** (`add_2_le_start_of_isCompositeBlock`: every nonempty composite block $[n, n + k - 1]$ satisfies $k + 2 \le n$) and **Composite-Block Anti-Divisibility** (`not_dvd_of_lt_mem_compositeBlock`), together with `hasDistinctPrimeDivisors_of_smoothKernel_card_le_1`, the sharp `k ≥ 4` threshold `hasDistinctPrimeDivisors_of_smoothKernel_card_le_2` (paired with `smoothKernel_2_3_card_and_failure` on $[2, 3, 4]$), `grimm_of_smoothKernel_card_le_2`, and `grimm_of_length_le_3`.

2. **Sharp $k \ge 6$ Triple-Smooth Threshold and All-Length Composite Resolution (`Proof/SmoothKernelSharpThreshold.lean`)**:
   - **Improvements over Yu (Dec 2026, `doi:10.5281/zenodo.24774846`)**: lowers the $k \ge 64$ length threshold for intervals $[n, n + k - 1]$ ($n \ge 2$) having at most three $(k - 1)$-smooth members down to the **exact sharp threshold $k \ge 6$** (`hasDistinctPrimeDivisors_of_smoothKernel_card_le_3`), certified sharp at $k = 5, n = 8$ (`[8, 9, 10, 11, 12]`, `smoothKernel = {8, 9, 12}`, `smoothKernel_8_5_card_and_failure`).
   - If three members of the interval have at most two distinct prime divisors between them, then $n \le (k-1)^2$ (`start_le_sq_of_3_subset_2_primes`). For $12 \le k \le n$, `start_mul_5_le_3_mul_sq_of_3_subset_2_primes` strengthens this to $5n \le 3(k-1)^2$.
   - For $k \ge 26$, the proof uses pairwise coprime quadruples to force at least four smooth members under the strengthened bound. For $6 \le k \le 25$, a sliding-window check verifies that each candidate kernel of size three has at least three distinct prime divisors. A separate check covers $n < k$ for $k = 6,7$.
   - **Unconditional Composite Resolutions**: proves Grimm's Conjecture unconditionally for all composite blocks of length $k \le 5$ (`grimm_of_length_le_5`) and for **all** composite blocks of *every* length $k \in \mathbb{N}$ having at most three $(k - 1)$-smooth members (`grimm_of_smoothKernel_card_le_3`).

3. **Erdős–Selfridge Factorial–Prime-Counting Bounds and Sub-Baker–Harman–Pintz Gap Consequences (`Proof/ErdosSelfridgePrimeGapBounds.lean`)**:
   - For all $n,k \in \mathbb N$, let $B$ be the block product and $S$ the union of the members’ prime factor sets restricted to primes greater than $k$. Then $k! \cdot \prod_{p \in S}p \mid B$ (`factorial_mul_largePrimeSupport_prod_dvd_blockProduct`). For $n,k \ge 1$, `HasWeakGrimmCount n k` implies $k! \cdot (k + 1)^{k - \pi(k)} \le (n + k - 1)^k$ (`weakGrimm_factorial_mul_pow_le`).
   - Proves $(k + 1)^k \le 3^k \cdot k!$ (`succ_pow_le_3_pow_mul_factorial`) directly in $\mathbb{N}$ via the binomial theorem and $2^{j-1} \le j!$ (zero real analysis) and derives the general arbitrary-modulus sieve power-saving theorem (`weakGrimm_general_modulus_power_saving`): for every modulus $a \ge 1$ and composite run of length $k \ge a$, Weak Grimm implies $(k + 1)^{(2a - \varphi(a))k} \le (k + 1)^{a \pi(a)} (6n)^{ak}$.
   - For the product $A$ of the 70 primes through 349, `subBakerHarmanPintzModulus_exponent_lt_record` proves $40A < 21(2A - \varphi(A))$. Thus $A/(2A - \varphi(A)) \approx 0.524959$ is below the Baker–Harman–Pintz exponent $21/40$. For a composite block of length $k \ge A$, `weakGrimm_forces_sub_baker_harman_pintz_composite_runs` under Weak Grimm and `grimm_forces_sub_baker_harman_pintz_composite_runs` under Grimm give the following integer inequality.
     $$
     (k+1)^{(2A-\varphi(A))k} \le (k+1)^{A^2}(6n)^{Ak}.
     $$

4. **Claims (`Statement.lean` and `Theorem.lean`)**
   - `GrimmConsecutiveCompositeQuestion` and `WeakGrimmPrimeCountQuestion` are open. The other three registered propositions have proofs named `grimmSmoothKernelHallEquivalenceQuestion_holds`, `sharpTripleSmoothGrimmThresholdQuestion_holds`, and `erdosSelfridgeSubRecordPrimeGapQuestion_holds`.

## Module Layout

| File | Main Declarations |
| :--- | :--- |
| `Proof/Defs.lean` | `IsCompositeBlock`, `HasDistinctPrimeDivisors`, `GrimmPrimeDivisorConjecture`, `WeakGrimmPrimeDivisorConjecture`, `smoothKernel`, `hasDistinctPrimeDivisors_iff_smoothKernel_hall`, `add_2_le_start_of_isCompositeBlock`, `hasDistinctPrimeDivisors_of_smoothKernel_card_le_2`, `grimm_of_length_le_3` |
| `Proof/SmoothKernelSharpThreshold.lean` | `start_le_sq_of_3_subset_2_primes`, `start_mul_5_le_3_mul_sq_of_3_subset_2_primes`, `card_smoothKernel_ge_of_pairwise_coprime`, `hasDistinctPrimeDivisors_of_smoothKernel_card_le_3`, `smoothKernel_8_5_card_and_failure`, `grimm_of_length_le_5`, `grimm_of_smoothKernel_card_le_3` |
| `Proof/ErdosSelfridgePrimeGapBounds.lean` | `factorial_mul_largePrimeSupport_prod_dvd_blockProduct`, `weakGrimm_factorial_mul_pow_le`, `succ_pow_le_3_pow_mul_factorial`, `weakGrimm_general_modulus_power_saving`, `weakGrimm_forces_sub_baker_harman_pintz_composite_runs` |
| `Statement.lean` / `Theorem.lean` | Transparent problem definitions, three closed `Claim.*` propositions, and their gateway proofs |

## References

- C. A. Grimm, *A conjecture on consecutive composite numbers*, Amer. Math. Monthly **76** (1969), 1126–1128.
- P. Erdős and J. L. Selfridge, *Some problems on the prime factors of consecutive integers. II*, Proc. Washington State Univ. Conf. Number Theory (Pullman, Wash., 1971), pp. 13–21.
- R. C. Baker, G. Harman, and J. Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. (3) **83** (2001), 532–562.
- Y. Yu, *Grimm's Conjecture Holds for $k \ge 64$ When $\le 3$ Block Members Have All Prime Divisors $< k$*, Zenodo preprint `doi:10.5281/zenodo.24774846` (Dec 3, 2026).

## Consolidation Note

Migrated into the concept layout at `TruthMines/NumberTheory/GrimmConjecture/` (`Statement.lean` + `Theorem.lean` + `Proof/` modules). The two unproved retired open-question definitions (`GrimmConsecutiveCompositeQuestion` and `WeakGrimmPrimeCountQuestion`) are omitted from `Statement.lean` and preserved in prose above.

## Verification and Landmark Record

- Landmark record: [`landmarks/grimm-conjecture.json`](../../../landmarks/grimm-conjecture.json)
- Build gateway: `lake build TruthMines.NumberTheory.GrimmConjecture.Theorem`
- Verify Lean modules:
  `python3 tools/verify_lean.py --compiled --require-compiled TruthMines/NumberTheory/GrimmConjecture/Statement.lean TruthMines/NumberTheory/GrimmConjecture/Theorem.lean TruthMines/NumberTheory/GrimmConjecture/Proof/Defs.lean TruthMines/NumberTheory/GrimmConjecture/Proof/SmoothKernelSharpThreshold.lean TruthMines/NumberTheory/GrimmConjecture/Proof/ErdosSelfridgePrimeGapBounds.lean`
- Concept audit: `python3 tools/check_concepts.py`

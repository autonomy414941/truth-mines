# Separated Subset Sums at the Harper Bound: Resolution of Esther Notik's Conjecture

This package (`TruthMines.SeparatedSubsetSumsHarperBound`) resolves **Esther Notik's Conjecture**
(`arXiv:2611.17360v1`, Section 7, Item 4) unconditionally for **all dimensions $n \ge 6$** in pure
kernel-checked Lean 4 (`0` `sorry`, `0` `native_decide`, standard axioms only).

## Mathematical Statement and Context

Let $H_n := \sum_{j=0}^{n-1} \binom{j}{\lfloor j / 2 \rfloor}$ (`harperH n`) denote the hypercube
isoperimetric bandwidth sum ($1, 2, 4, 7, 13, 23, 43, 78, 148, 274, \dots$).

* **Integer distinct subset sums (Erdős Problem #1 / [OEIS A276661](https://oeis.org/A276661))**:
  $f_{\mathbb{Z}}(n)$ (`intDistinctSubsetSumMin n`) is the minimum of $\max_i a_i$ over positive
  integer $n$-tuples $a = (a_1, \dots, a_n)$ whose $2^n$ subset sums are pairwise distinct.
  (Erdős's classical exponential-growth conjecture $f_{\mathbb{Z}}(n) \ge c \cdot 2^n$ was disproved
  in 2026 by Adamczewski and Bloom, [arXiv:2609.25050](https://arxiv.org/abs/2609.25050); see Notik
  [arXiv:2611.17360v1](https://arxiv.org/abs/2611.17360), Section 1.)
  Simone Costa and Stefano Della Fiore ([arXiv:2609.27941v1](https://arxiv.org/abs/2609.27941),
  August 2026) proved the general lower bound $f_{\mathbb{Z}}(n) \ge H_n$ for all $n \ge 1$,
  matching $f_{\mathbb{Z}}(n)$ for $1 \le n \le 5$. Exact integer values were determined up to
  $n = 8$ by Lunnon (1988) and for $n = 9$ ($f_{\mathbb{Z}}(9) = 161$) by Borwein and Mossinghoff
  (2003; cf. Grossman in OEIS A276661), with an unrefereed, uncertified search reporting
  $f_{\mathbb{Z}}(10) = 309$ (Dyson 2025, cited in Notik §1).
* **Real $1$-separated subset sums**: $f_{\mathbb{R}}(n)$ (`realSeparatedThreshold n`) is the
  infimum of $\max_i x_i$ over positive real $n$-tuples $x = (x_1, \dots, x_n)$ whose $2^n$ subset
  sums satisfy $\lvert \sum_{i \in A} x_i - \sum_{i \in B} x_i \rvert \ge 1$ for all $A \ne B$.
  Esther Notik ([arXiv:2611.17360v1](https://arxiv.org/abs/2611.17360), October 2026) recorded
  $f_{\mathbb{R}}(n) \ge H_n$ (Proposition 1.2), certified exact equality
  $f_{\mathbb{R}}(n) = f_{\mathbb{Z}}(n)$ for $1 \le n \le 8$ ($f_{\mathbb{R}}(6) = 24$,
  $f_{\mathbb{R}}(7) = 44$, $f_{\mathbb{R}}(8) = 84$, Theorem B, settling $6 \le n \le 8$), and
  conjectured (**Section 7, Item 4**) that
  $$f_{\mathbb{R}}(n) \ge H_n + 1 \quad \text{for every } n \ge 6.$$
  Subsequent reductions of $f_{\mathbb{R}}(n) \ge H_n + 1$ to $f_{\mathbb{Z}}(n) \ge H_n + 1$
  (Schubr 2026; Malek 2026) settle $n = 9$ via Borwein–Mossinghoff's $f_{\mathbb{Z}}(9) = 161 > 148$
  (and $n = 10$ conditionally on Dyson's uncertified $f_{\mathbb{Z}}(10) = 309 > 274$), while
  leaving all $n \ge 11$ (and unconditionally all $n \ge 10$) open.

## Main Verified Theorems

* `notik_conjecture_real` / `notik_conjecture_realSeparatedThreshold` (`NotikConjecture.lean`):
  For every $n \ge 6$ and every `IsOneSeparatedPosTuple n x`,
  $\exists i,\; H_n + 1 \le x_i$, and $H_n + 1 \le f_{\mathbb{R}}(n)$.
* `erdos_distinct_subset_sums_harper_plus_one` / `harperH_succ_le_intDistinctSubsetSumMin`:
  For every $n \ge 6$ and every `IsDistinctSubsetSumPosIntTuple n a`,
  $\exists i,\; H_n + 1 \le a_i$, and $H_n + 1 \le f_{\mathbb{Z}}(n)$.
* `realSeparatedThreshold_eq_harperH_iff` / `intDistinctSubsetSumMin_eq_harperH_iff`:
  For every $n \ge 1$, $f_{\mathbb{R}}(n) = H_n \iff n \le 5$ and
  $f_{\mathbb{Z}}(n) = H_n \iff n \le 5$.

## Module Structure

1. `HarperIsoperimetric.lean`: Pure-kernel proof of Harper's vertex-isoperimetric theorem on
   $\{0, 1\}^m$ (`harperCascade m #𝒜 ≤ #(closedNbhd 𝒜)`) and cascade monotonicity via minimal-weight
   UV-compression.
2. `SubsetSumPrefixes.lean`: Subset-sum rank order `sumRank`, prefixes `sumPrefix`, complement
   duality `closedNbhd_subset_sumPrefix_compl_iff`, top-coordinate slice exactness
   `exact_prefix_slice_decomp`, neighbor-predecessor identities, and `topCount_succ_dichotomy`.
3. `CascadeProfiles.lean`: Closed-form critical cuts `k0`, `u0`, `Am`, `Bm`, `c0`, Kruskal–Katona
   peel-off shift profiles (`harperCascade_k0_shift`, `harperCascade_u0_shift`,
   `harperCascade_Am_shift`, `harperCascade_c0_shift`), and two-point monotone uniqueness
   (`step1_unique_k0`, `step2_paired_unique_k0`, `step1_unique_Am_even`, `step1_unique_k0_pred`,
   `cascade_step_k0_add_five`).
4. `NotikConjecture.lean`: Universal top-bit exclusion `crit_cut_notMem_and_translate`, two-step
   self-similar reduction `two_step_self_similar_reduction` ($Q_{r+3} \to Q_{r+1}$), end-cut gap
   identities, $s = k_0(n) + 5$ bound, and the shift-invariant five-pair algebraic collision
   resolving Notik's Conjecture for all $n \ge 6$.
5. `Questions.lean`: `#frontier` registration of the settled conjecture and open follow-up
   questions (`RealEqualsIntegerSeparatedSubsetSumThreshold` and
   `RealSeparatedSubsetSumsHarperPlusTwoFromEight`).

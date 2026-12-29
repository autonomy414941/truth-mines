# World-Record Upper Bounds on Erdős's Sum-Free Sequence Reciprocal Sum Constants

This directory contains a pure-kernel Lean 4 formalization establishing unconditional new upper-bound records on **Erdős's Sum-Free Sequence ($A$-Sequence) Reciprocal Sum Constant** (`sumFreeReciprocalConstant`, posed by P. Erdős in 1962; R. K. Guy *Unsolved Problems in Number Theory* §E28; S. R. Finch *Mathematical Constants* §2.20) and its restricted variant $a_1 \ge 2$ (`sumFreeReciprocalConstantGe2`).

A set of positive integers $A \subseteq \mathbb{N}^+$ (or strictly increasing sequence $1 \le a_1 < a_2 < \cdots$) is **sum-free** (an **$A$-sequence**) if no element of $A$ is the sum of two or more distinct elements of $A$:

$$R = \sup \left\{ \sum_{a \in A} \frac{1}{a} \;\middle|\; A \subseteq \mathbb{N}^+ \text{ is sum-free} \right\}, \qquad R_{a_1 \ge 2} = \sup \left\{ \sum_{a \in A} \frac{1}{a} \;\middle|\; A \subseteq \mathbb{N}_{\ge 2} \text{ is sum-free} \right\}.$$

## Headline Theorems

* **Global upper bound (`sumFreeReciprocalConstant_le_67_div_25`, `finsetReciprocalSum_lt_67_div_25`, `summable_and_setReciprocalSum_le`, `seqReciprocalSum_le_67_div_25`)**:
  $$R \le \frac{67}{25} = 2.68 \qquad \left(\text{with } \sum_{x \in F} \frac{1}{x} < \frac{67}{25} \text{ for every finite sum-free } F \subseteq \mathbb{N}^+ \text{ and universal summability on } A \subseteq \mathbb{N}^+\right),$$
  improving the standing 11-year global record $R < 2.8570$ of Shi-Chun Yang (*Scientia Sinica Mathematica* 45(3), 2015, pp. 213–232) by $0.177$, as well as Y.-G. Chen (*Science China Mathematics* 56(5), 2013, pp. 951–966, $R < 3.0752$), E. Levine and J. O'Sullivan (*Acta Arithmetica* 34(1), 1977, pp. 9–24, $R < 3.9998 < 4$), and P. Erdős (*Matematikai Lapok* 13, 1962, pp. 28–38, $R < 103$). (In the opposite direction, $\{2^k\}_{k \ge 0}$ gives $R \ge 2$, Levine–O'Sullivan 1977 proved $R > 2.035$, H. L. Abbott, *Acta Arithmetica* 48(1), 1987, pp. 93–96 proved $R > 2.0648$, and S.-C. Yang, *J. Math. Res. Exposition* 29(4), 2009, pp. 753–755 proved $R > 2.0654$, all using constructions with $a_1 = 1$.)
* **Restricted ($a_1 \ge 2$) upper bound (`sumFreeReciprocalConstantGe2_le_43_div_20`, `finsetReciprocalSum_ge2_lt_43_div_20`, `summable_and_setReciprocalSum_ge2_le`, `seqReciprocalSum_ge2_le_43_div_20`)**:
  $$R_{a_1 \ge 2} \le \frac{43}{20} = 2.15 \qquad \left(\text{with } \sum_{x \in F} \frac{1}{x} < \frac{43}{20} \text{ for every finite sum-free } F \subseteq \mathbb{N}_{\ge 2} \text{ and universal summability on } A \subseteq \mathbb{N}_{\ge 2}\right),$$
  improving the restricted record $R_{a_1 \ge 2} < 2.526$ of J.-D. Wu (*Scientia Sinica Mathematica* 44(2), 2014, pp. 117–126) by $0.376$.

## Proof Architecture

1. **Prefix Subset-Sum Difference-Clique Growth & Multi-Stage Slope Amplification (`CliqueAndChainBounds.lean`, `BranchAndBoundSoundness.lean`)**:
   * **Tail difference exclusion & difference-clique growth (`gap_not_mem_of_nonemptyPrefixSum`, `tail_diff_not_nonemptyPrefixSum`, `clique_growth_bound`)**: For any sorted sum-free list $x_1 < \dots < x_N$ and prefix cutoff $1 \le k$, no two tail elements $x_{j_1} < x_{j_2}$ ($k + 1 \le j_1 < j_2 \le N$) can differ by a non-empty subset sum of $\{x_1, \dots, x_k\}$ (adjoining $x_{j_1} > x_k$ to that prefix subset would yield a subset of size $\ge 2$ summing to $x_{j_2}$). Hence, for any finite offset set $D \subseteq [0, \mathrm{cspan}]$ whose pairwise differences $d_2 - d_1$ ($d_1 < d_2$) are non-empty subset sums of $\{x_1, \dots, x_k\}$, the shifted sets $\{x_j + d \mid k + 1 \le j \le n\}$ ($d \in D$) are pairwise disjoint inside $[x_{k+1}, x_n + \mathrm{cspan}]$, forcing $|D| \cdot n + x_{k+1} \le x_n + |D| \cdot k + \mathrm{cspan} + 1$.
   * **Prefix-sum chain growth (`prefix_sums_clique_bound`, `two_mul_le_nthElem_add_two`, `prefix_chain_growth_bound`)**: Instantiating $D = \{s_0 < s_1 < \dots < s_k\}$ with $s_r = \sum_{i=1}^r x_i$ (`prefixSumNat xs r`, whose differences $s_{r_2} - s_{r_1} = \sum_{i=r_1+1}^{r_2} x_i$ are non-empty prefix subset sums) yields $(k + 1) n + x_{k+1} \le x_n + (k + 1) k + s_k + 1$ (`prefix_sums_clique_bound`). Setting $k = 1$ gives $2 n \le x_n + 2$ for all $1 \le n \le N$ (`two_mul_le_nthElem_add_two`), and bounding $2 s_{k-1} + k(k - 1) \le 2(k - 1) x_k$ yields $(k + 1) n \le x_n + (k - 1) b_{\mathrm{hi}} + \lfloor k(k + 3)/2 \rfloor$ whenever $x_k \le b_{\mathrm{hi}}$ and $k + 1 \le n \le N$ (`prefix_chain_growth_bound`).
   * **Multi-stage slope amplification & dyadic tail tower (`oneStageCostWords_sound`, `dyadicTowerRem_sound`)**: Combining an active linear lower bound $s_8 \cdot n \le 8 x_n$ ($n \ge N$) with `prefix_chain_growth_bound` at $k = N$, $b_{\mathrm{hi}} = x_N$ upgrades the tail slope to $(4 m) \cdot n \le 8 x_n$ past a transition index $n_{\mathrm{next}} \ge 16 m$ while bounding the intermediate reciprocal sum in pure `Nat` (`oneStageCostWords_sound`). Once $N \ge 8{,}192$ and $s_8 \ge 32{,}768$, iterating this self-amplifying step bounds the entire remaining tail above $N$ by `dyadicTowerRem = 5729167` at scale `certScale = 10^9` (`dyadicTowerRem_sound`).
2. **Centered Telescoping & Multi-Stage Packed-Stream Envelope Verifier (`CertificateChecker.lean`, `BranchAndBoundSoundness.lean`)**:
   * **Zero-bignum centered reciprocal telescoping**: Over affine lower-bound segments $x_n \ge a n + c - d$, centered reciprocal telescoping $(33/32)^L$ is verified in pure `Nat` without bignum exponentiation via $2 \cdot 32^{23} < 33^{23}$ and the 23-entry floor table `pow33Ratio1024` (`checkPow33_32_sound`, `tailRecipSum_arith_le_log`, `evalPackedSegs_sound`).
   * **512-bit `ChunkTree` word stream**: Certificate witnesses are packed into balanced binary trees of 512-bit (`16` $\times$ 32-bit word) integer leaves, popped in $O(1)$ amortized shifts via `WordStream` and checked with structural `List Unit` recursion (`0` `Nat.brecOn`, `0` `native_decide`, `0` `sorry`).
3. **Sharded Pareto Envelope Templates & Prefix Branch-and-Bound Certificates (`RestrictedTemplates1..16`, `RestrictedTreeCert`, `GlobalTemplates1..48`, `GlobalTreeSlice1..21`, `GlobalTreeCert`)**:
   * **Restricted ($a_1 \ge 2$, `target = 2150000000`)**: `479` verified Pareto tail templates across 16 shards plus a `1,674`-leaf prefix branch-and-bound tree.
   * **Global ($a_1 \ge 1$, `target = 2680000000`)**: `2,170` verified Pareto tail templates across 48 shards plus a `19,652`-leaf prefix branch-and-bound tree decomposed compositionally across 21 prefix-slice shards via `GlobalSliceChecker` and `GlobalSliceSoundness`.


## Package Layout

* `Statement.lean` — The 7 core definitions referenced by the headline claims and open questions (extracted verbatim from `SumFreeDefs.lean`) and the 3 settled `Claim.*` propositions.
* `Solution.lean` — 1-to-1 proofs of the 3 `Claim.*` theorems from `MainBounds.lean` and `LiftingAndRestrictedBounds.lean`.
* `Questions.lean` — Open questions (`SumFreeReciprocalConstantSub2_5`, `RestrictedSumFreeReciprocalConstantAtMost2`).
* Remaining modules — Internal vocabulary bridges, soundness proofs, and sharded pure-kernel certificates under namespace `TruthMines.SumFreeSequenceReciprocalSum`.

## Verification

Run:

```bash
lake build TruthMines.Results.SumFreeSequenceReciprocalSum.Solution TruthMines.Results.SumFreeSequenceReciprocalSum.Questions
```

to verify all template shards, prefix-tree slices, soundness proofs, finite-to-infinite summability lifting theorems, the `Statement.lean` / `Solution.lean` contract, and open questions in `Questions.lean` in Lean 4's pure kernel.

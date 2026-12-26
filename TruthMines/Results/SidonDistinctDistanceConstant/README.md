# Upper and Lower Bounds on the Sidon Reciprocal Sum (Distinct Distance Constant)

This directory contains a pure-kernel Lean 4 formalization establishing unconditional bounds on the **Distinct Distance Constant** (`distinctDistanceConstant`, also written $\mathrm{DDC}$ or $S(B_2)$ in Guy *Unsolved Problems in Number Theory* §E28 and Finch *Mathematical Constants* §2.20), defined as the supremum of reciprocal sums over all positive Sidon sets ($B_2$-sequences) $S \subseteq \mathbb{N}^+$:

$$\mathrm{DDC} = \sup \left\{ \sum_{s \in S} \frac{1}{s} \;\middle|\; S \subseteq \mathbb{N}^+ \text{ is a Sidon set} \right\}.$$

## Headline Theorems

* **Lower bound (`distinctDistanceConstant_gt_beam_bound`)**. A 2,400-element positive Sidon set and its infinite doubling completion give
  $$2.161546498 = \frac{2161546498}{10^9} < \mathrm{DDC} \le 2.183998999999.$$
  This improves the previous certified record $2.161543284$ and raises the lower endpoint in the introduction to Riblet and Schehr (2026, $> 2.1615001$) by $0.000046398$.
* **Upper bound (`distinctDistanceConstant_lt_273_div_125`, `distinctDistanceConstant_le_certified_bound`)**:
  $$\mathrm{DDC} \le \frac{2183998999999}{10^{12}} < \frac{273}{125} = 2.184,$$
  improving the prior certified bound $< 219 / 100 = 2.19$ as well as E. Levine (1961, $< 2.37366$), G. S. Yovanof and H. Taylor (*Comput. Math. Appl.* 39, 2000, pp. 37–42, $< 2.24732646$), and R. Riblet and T. Schehr ([Theorem 5.1](https://doi.org/10.1007/s10474-026-01604-z), $\le 2.247307$) by more than $0.0633$, closing $73.79\%$ of the open gap $(2.1615001, 2.247307]$.
* **Universal summability and finite-supremum equivalence (`summable_and_sidonReciprocalSum_le`, `distinctDistanceConstant_eq_sSup_finset`)**:
  Every positive Sidon set $S \subseteq \mathbb{N}^+$ (finite or infinite) has summable reciprocals bounded by $2183998999999 / 10^{12}$, and $\mathrm{DDC}$ coincides with the supremum of $\sum_{s \in F} 1/s$ over finite positive Sidon sets $F$.
* **Riblet–Schehr infinite doubling completion (`isPositiveSidonSet_doublingCompletion`, `sidonReciprocalSum_doublingCompletion`)**:
  Every nonempty finite positive Sidon set $K$ extends via $\{2^m \max K \mid m \ge 1\}$ to an infinite positive Sidon set increasing the reciprocal sum by $1 / \max K$.

## Lower bound construction and certificate

[Riblet and Schehr (2026), Theorem 5.1 in the introduction](https://link.springer.com/article/10.1007/s10474-026-01604-z) give the lower bound $2.1615001$ using L. J. Kleinwaks's [1,010-term set](https://oeis.org/A384729/b384729.txt). In `ReciprocalWitness.lean`, the 2,400-term list `beamWitness` agrees with [A384729](https://oeis.org/A384729) through term 89. At term 90 it uses $20269$ in place of $19857$ (`beamWitness_first_change`). Its first 1,010 terms already give a reciprocal sum above $2.16151525$ (`beamWitness_prefix_bound`).

### Search

Starting with 65 terms of A384729, a lookahead beam search scored the three smallest admissible extensions at each step by their immediate reciprocal plus discounted greedy lookahead through length 1,000, extended greedily to 2,000 terms, and continued from term 2,001 to term 2,400 via three-candidate three-step greedy rollout scoring (terms 2,001–2,300) followed by greedy continuation (terms 2,301–2,400). The search is heuristic; the explicit 2,400-term list suffices for pure-kernel verification and carries no optimality claim.

### Verification

For the set $F$ of 2,400 listed terms, put $A=\sum_{x\in F}2^x$ and $B=\sum_{x\in F}2^{2x}$. The diagonal correction $B$ gives

$$A^2+B=\sum_{x,y\in F,\ x\le y}2^{x+y+1}.$$

A repeated pair sum would combine two powers into one, leaving at most 2,881,199 set bits. The kernel certifies a lower bound of $2400 \times 2401 / 2 = 2,881,200$ set bits (`beamWitness_weight`). It counts positions by residue modulo 19, shifting each residue class to multiples of 19, masking across $16,939,438$ blocks, and reducing modulo $2^{19}-1 = 524,287$. Truncation or modular wraparound can only lower the count. The soundness proofs are `BinaryWeight.lower_le`, `BinaryWeight.injOn_of_weight`, and `SidonSquare.sound`.

The kernel also verifies $\max F=160924645$ (`beamWitness_max`) and
$\sum_{x\in F}\lfloor 10^{12}/x\rfloor=2161546491903$ (`beamWitness_floor`).
Adjoining $2^j\max F$ for $j\ge 1$ preserves the Sidon property and adds $1/\max F$ to the sum. Thus the infinite set `beamCompletion` gives

$$\mathrm{DDC}\ \ge\ \sum_{x\in F}\frac1x+\frac{1}{160924645}
\ \ge\ \frac{2161546491903}{10^{12}}+\frac{1}{160924645}
\ >\ 2.161546498.$$

Run `lake build TruthMines.Results.SidonDistinctDistanceConstant.Solution` to check the enclosure and its dependencies.

## Proof Architecture

1. **Master Discrete Lindström Difference Inequality (`LindstromDifferenceBound.lean`)**:
   For a $k$-element positive Sidon set $1 \le s_0 < s_1 < \dots < s_{k-1}$ and any order cutoff $1 \le r < k$, the $T = r k - r(r+1)/2$ bounded-order differences $s_{i+j} - s_i$ ($1 \le j \le r$) are distinct positive integers, yielding
   $$6 T (T + 1) + (r - 1) r (r + 1) (r + 2) \le 6 r (r + 1) (s_{k-1} - s_0).$$
   Evaluating near $r \approx \lfloor \sqrt{k} \rfloor$ gives a root-free lower bound `lindstromLower k` (exact integer square root through $k < 16,384$), applied explicitly up to $n = 8,000$ and combined with fixed odd-order telescoping bounds $r = 99$ (`halfOrder = 50`) on $[8001, 32000]$ and $r = 299$ (`halfOrder = 150`) on $[32001, \infty)$.
2. **Bitmask Branch-and-Bound with Deterministic Shifted-Lindström Leaf Closure (`CertificateChecker.lean`, `BranchAndBoundSoundness.lean`, `UpperBoundCertificate.lean`)**:
   At fixed-point scale $10^{12}$, `verifyMaskTree` maintains bitmasks `usedMask` (pairwise prefix differences) and `conflictMask` (excluded integers $c + d$), certifying skipped candidate intervals in $O(1)$ bit-mask operations (`allBitsSet`) without witness lists. At each leaf, `leafLoop` deterministically advances lower bounds up to index $90$ by taking the maximum of minimal free gap $y_u \ge y_{u-1} + g$, free-difference prefix sum $y_t \ge y_0 + \sum_{u < t} f_u$, shifted Lindström bound $(y_0 - 1) + \text{lindstromLower}(t + 1)$, and global `lindstromLower`, skipping conflicting bits via `skipOnes`. All $17,265$ nodes ($8,633$ leaves) reduce in Lean 4's pure kernel (`0` `sorry`, `0` `native_decide`).
3. **Infinite Doubling Completion and Radix-Trie Witness (`DoublingCompletionAndLowerBound.lean`)**:
   Separates positive differences in $K \cup \{2^m \max K \mid m \ge 1\}$ by size relative to $\max K$ and residue modulo $\max K$, and verifies the $130$-element Kleinwaks prefix via a $17$-bit radix trie (`BitTrie`).

## Module Structure

* `Statement.lean` and `Solution.lean`: core definitions (`IsPositiveSidonSet`, `IsPositiveSidonFinset`, `sidonReciprocalSum`, `finsetReciprocalSum`, `distinctDistanceConstant`, `doublingCompletion`), `Claim.*` specifications, and public proofs of the headline theorems.
* `SidonDefs.lean`: difference-injectivity equivalence and shift invariance for positive Sidon sets.
* `LindstromDifferenceBound.lean`: `master_lindstrom_span_bound`, `lindstromLower`, `shifted_lindstromLower_le_elemAt`, and `odd_order_reciprocal_sum_Ico_le`.
* `CertificateChecker.lean`: Mathlib-free `MaskTree` and `BitTrie` verifiers, `verifyMaskTree_br_step`, precomputed 90-entry Lindström/tail tables, and `130`-element Kleinwaks prefix `rfl` certificates.
* `BranchAndBoundSoundness.lean`: soundness of `allBitsSet`, `skipOnes`, `checkLindList`, `checkTailList`, and `verifyMaskTree` (`finsetReciprocalSum_le_of_verifyMaskTree`).
* `UpperBoundCertPart1.lean`–`UpperBoundCertPart5.lean` and `UpperBoundCertificate.lean`: Mathlib-free $17,265$-node ($8,633$-leaf) bitmask certificate tree `sidonUpperCertTree` decomposed into $21$ compositional subtrees and verified in pure kernel via `sidonUpperCertTree_valid`.
* `DoublingCompletionAndLowerBound.lean`: `isPositiveSidonSet_doublingCompletion`, `BitTrie` pigeonhole soundness, and `finsetReciprocalSum_kleinwaksInitialFinset_gt`.
* `BinaryWeight.lean` and `SidonSquare.lean`: soundness of the binary weight test for packed unordered pair sums.
* `ReciprocalWitness.lean` and `ReciprocalLowerBound.lean`: explicit 2,400-term witness, pure-kernel weight and floor certificates, exact doubling gain, and `distinctDistanceConstant_gt_beam_bound`.
* `MainBounds.lean`: `finsetReciprocalSum_le_certified_bound`, infinite-set lifting, and upper/lower bound proofs exported via `Solution.lean`.

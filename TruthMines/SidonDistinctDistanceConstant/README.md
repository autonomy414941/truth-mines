# Upper and Lower Bounds on the Sidon Reciprocal Sum (Distinct Distance Constant)

This directory contains a pure-kernel Lean 4 formalization establishing a new unconditional upper bound on the **Distinct Distance Constant** (`distinctDistanceConstant`, also written $\mathrm{DDC}$ or $S(B_2)$ in Guy *Unsolved Problems in Number Theory* §E28 and Finch *Mathematical Constants* §2.20), defined as the supremum of reciprocal sums over all positive Sidon sets ($B_2$-sequences) $S \subseteq \mathbb{N}^+$:

$$\mathrm{DDC} = \sup \left\{ \sum_{s \in S} \frac{1}{s} \;\middle|\; S \subseteq \mathbb{N}^+ \text{ is a Sidon set} \right\}.$$

## Headline Theorems

* **Upper bound (`distinctDistanceConstant_lt_two_hundred_nineteen_div_hundred`, `distinctDistanceConstant_le_certified_bound`)**:
  $$\mathrm{DDC} \le \frac{2189998999999}{10^{12}} < \frac{219}{100} = 2.19,$$
  improving E. Levine (1961, $< 2.37366$), G. S. Yovanof and H. Taylor (*Comput. Math. Appl.* 39, 2000, pp. 37–42, $< 2.24732646$), and R. Riblet and T. Schehr ([Theorem 5.1](https://doi.org/10.1007/s10474-026-01604-z), $\le 2.247307$) by more than $0.0573$, closing $66.79\%$ of the open gap $(2.1615001, 2.247307]$.
* **Universal summability and finite-supremum equivalence (`summable_and_sidonReciprocalSum_le`, `distinctDistanceConstant_eq_sSup_finset`)**:
  Every positive Sidon set $S \subseteq \mathbb{N}^+$ (finite or infinite) has summable reciprocals bounded by $2189998999999 / 10^{12}$, and $\mathrm{DDC}$ coincides with the supremum of $\sum_{s \in F} 1/s$ over finite positive Sidon sets $F$.
* **Riblet–Schehr infinite doubling completion and certified lower bound (`isPositiveSidonSet_doublingCompletion`, `distinctDistanceConstant_gt_lower_bound`)**:
  Every nonempty finite positive Sidon set $K$ extends via $\{2^m \max K \mid m \ge 1\}$ to an infinite positive Sidon set, and the $130$-term initial segment of L. J. Kleinwaks's construction (`OEIS A384729`, June 2025) certifies
  $$\frac{43201}{20000} = 2.16005 < \mathrm{DDC} < \frac{219}{100} = 2.19.$$

## Proof Architecture

1. **Master Discrete Lindström Difference Inequality (`LindstromDifferenceBound.lean`)**:
   For a $k$-element positive Sidon set $1 \le s_0 < s_1 < \dots < s_{k-1}$ and any order cutoff $1 \le r < k$, the $T = r k - r(r+1)/2$ bounded-order differences $s_{i+j} - s_i$ ($1 \le j \le r$) are distinct positive integers, while telescoping each order-$j$ row and bounding boundary prefixes/suffixes recursively via the binomial span bound $v(v+1)/2 \le s_v - s_0$ and $v(v+1)/2 \le s_{k-1} - s_{k-1-v}$ yields the exact integer inequality
   $$6 T (T + 1) + (r - 1) r (r + 1) (r + 2) \le 6 r (r + 1) (s_{k-1} - s_0).$$
   Evaluating near $r \approx \lfloor \sqrt{k} \rfloor$ gives a sharp root-free lower bound `lindstromLower k` (and shifted post-cutoff bound `cutoff + lindstromLower (n - k)`) for $n \le 1000$, while choosing fixed odd parameters $r = 45$ on $[1001, 5000]$ and $r = 139$ on $[5001, \infty)$ yields pure rational telescoping tail bounds.
2. **Witness-Guided Free-Difference Branch-and-Bound (`BranchAndBoundSoundness.lean`, `UpperBoundCertificate.lean`)**:
   Over $[1, 1000]$ at fixed-point scale $10^{12}$, each branch or greedy extension step excludes conflicting integers $z$ in $O(|S_0| + |D_0|)$ operations using a single witness $c \in S_0$ with $z - c \in D_0$, and bounds any Sidon extension $y_0 < y_1 < \dots < y_t$ below by combining `lindstromLower`, minimal free gap $y_u - y_{u-1} \ge f_0$, and the free-difference prefix sum $y_t - y_0 \ge \sum_{u < t} f_u$. All $2,521$ certificate nodes reduce in Lean 4's pure kernel via `rfl` (`0` `sorry`, `0` `native_decide`).
3. **Infinite Doubling Completion and Radix-Trie Witness (`DoublingCompletionAndLowerBound.lean`)**:
   Separates positive differences in $K \cup \{2^m \max K \mid m \ge 1\}$ by size relative to $\max K$ and residue modulo $\max K$, and verifies the $130$-element Kleinwaks prefix via a $17$-bit radix trie (`BitTrie`).

## Module Structure

* `SidonDefs.lean`: definitions of `IsPositiveSidonSet`, `IsPositiveSidonFinset`, `sidonReciprocalSum`, `finsetReciprocalSum`, `distinctDistanceConstant`, difference-injectivity equivalence, and shift invariance.
* `LindstromDifferenceBound.lean`: `master_lindstrom_span_bound`, `lindstromLower`, `shifted_lindstromLower_le_elemAt`, and `odd_order_reciprocal_sum_Ico_le`.
* `CertificateChecker.lean`: Mathlib-free first-order `CertTree` and `BitTrie` verifiers, precomputed Lindström/tail tables, and `130`-element Kleinwaks prefix `rfl` certificates.
* `BranchAndBoundSoundness.lean`: soundness of `checkLindList`, `checkTailList`, and `verifyCompactTree` (`finsetReciprocalSum_le_of_verifyCompactTree`).
* `PrefixThirtyOneSubtrees.lean`, `AlternativePrefixSubtrees.lean`, and `UpperBoundCertificate.lean`: Mathlib-free $2,521$-node ($1,261$-leaf) witness certificate tree `sidonUpperCertTree` decomposed into $22$ compositional subtrees and verified in pure kernel via `sidonUpperCertTree_valid`.
* `DoublingCompletionAndLowerBound.lean`: `isPositiveSidonSet_doublingCompletion`, `BitTrie` pigeonhole soundness (`isPositiveSidonFinset_of_checkPositiveSidonTrie`), and `finsetReciprocalSum_kleinwaksInitialFinset_gt`.
* `MainBounds.lean` and `Questions.lean`: `finsetReciprocalSum_le_certified_bound`, infinite-set lifting, main upper/lower theorems, and `#frontier` declarations.

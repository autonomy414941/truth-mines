# Harmonic and logarithmic reset-threshold bounds for regular synchronizing automata

[Volkov, D4](https://arxiv.org/abs/2508.15655) defines a complete deterministic finite automaton
$\mathscr{A} = \langle Q, \Sigma \rangle$ on $n = |Q|$ states to be **regular** if there exist a
finite word set $W \subseteq \Sigma^*$ containing the empty word $\varepsilon$, with $|w| < n$ for
every $w \in W$, and an integer $m \ge 1$ such that for every ordered pair of states $(p, r) \in Q^2$
there are exactly $m$ words in $W$ sending $p$ to $r$. This class was introduced by
[Rystsov (1995)](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3453)
(see also [Cybernetics and Systems Analysis 31(5):669–674, 1995](https://doi.org/10.1007/BF02366314))
to unify circular automata (where $W = \{1, c, \dots, c^{n-1}\}$, $m = 1$) and transitive
group-backed automata without assuming any permutation letter.

Rystsov proved that every proper non-singleton subset $T \subsetneq Q$ of an $n$-state regular
synchronizing automaton is $(2n - 2)$-extensible, yielding the standing upper bound

$$
  \operatorname{rt}(\mathscr{A})\ \le\ 1 + (n - 2)(2n - 2)\ <\ 2(n - 1)^2
$$

recorded in [Volkov, D4](https://arxiv.org/abs/2508.15655). Unlike one-cluster (`D1`) and completely
reachable (`D2`, where [Ferens and Szykuła (2023)](https://doi.org/10.4230/LIPIcs.ICALP.2023.59) proved
$2n^2 - n \ln n - 4n + 2$) automata, no harmonic or logarithmic saving below $2n^2 - O(n)$ had been
established for regular automata; note also that the two-sided saving here has leading coefficient
$2n \ln n$ rather than $n \ln n$ because both small and large proper subsets enjoy coordinate-cover
dimension growth.

## Main results

All theorems are proved on the shared `TruthMines.Core.Automata.Automaton` model over an
arbitrary state type `Q` (`[Fintype Q] [DecidableEq Q]`) and arbitrary input alphabet `α`.

* `TruthMines.Results.RegularAutomataReset.resetThreshold_le_of_isRegularWithBound` in
  [ResetBound.lean](ResetBound.lean).
  For any synchronizing automaton `A` admitting a regular word collection of maximum word length
  `ℓ` (`IsRegularWithBound A ℓ`, without requiring $\varepsilon \in W$),

  $$
    \operatorname{rt}(A)\ \le\ 1 + \sum_{k=2}^{n-1}
      \Bigl(n + 1 + \ell - \max\!\bigl(\lceil n / k \rceil,\; \lceil n / (n - k) \rceil\bigr)\Bigr).
  $$

* `TruthMines.Results.RegularAutomataReset.regular_resetThreshold_le_sum` in
  [ResetBound.lean](ResetBound.lean).
  Specializing to Volkov's class D4 (`IsRegular A`, where $\ell \le n - 1$) gives

  $$
    \operatorname{rt}(A)\ \le\ 1 + \sum_{k=2}^{n-1}
      \Bigl(2n - \max\!\bigl(\lceil n / k \rceil,\; \lceil n / (n - k) \rceil\bigr)\Bigr).
  $$

* `TruthMines.Results.RegularAutomataReset.regular_resetThreshold_le_harmonic`,
  `TruthMines.Results.RegularAutomataReset.regular_resetThreshold_le_log`, and
  `TruthMines.Results.RegularAutomataReset.regular_resetThreshold_lt_log_half` in
  [ResetBound.lean](ResetBound.lean).
  For every $n = |Q| \ge 2$,

  $$
    \operatorname{rt}(A)\ \le\ 2n^2 - 2n H_{\lfloor n / 2 \rfloor} - 3n + 3
    \ \le\ 2n^2 - 2n \ln\!\bigl(\lfloor n / 2 \rfloor + 1\bigr) - 3n + 3
    \ <\ 2n^2 - 2n \ln(n / 2) - 3n + 3,
  $$

  where $H_m = \sum_{j=1}^m \frac{1}{j}$ is Mathlib's `harmonic m`.

* `TruthMines.Results.RegularAutomataReset.regular_resetThreshold_lt_rystsov`,
  `TruthMines.Results.RegularAutomataReset.regular_resetThreshold_lt_rystsov_refined`, and
  `TruthMines.Results.RegularAutomataReset.regular_resetThreshold_le_cerny_of_card_le_three` in
  [ResetBound.lean](ResetBound.lean).
  Every $n$-state regular synchronizing automaton satisfies $\operatorname{rt}(A) < 2(n - 1)^2$
  for all $n \ge 2$, $\operatorname{rt}(A) < 1 + (n - 2)(2n - 2)$ for all $n \ge 3$, and the exact
  Černý bound $\operatorname{rt}(A) \le (n - 1)^2$ for $n \le 3$.

* `TruthMines.Results.RegularAutomataReset.cernyAutomaton_isRegular_and_isSynchronizing` in
  [Defs.lean](Defs.lean).
  For every $n \ge 2$, the $n$-state Černý automaton satisfies `IsRegular` and `IsSynchronizing`
  (matching the known $(n - 1)^2$ lower bound in Volkov Entry D4).

## Proof outline

* [Defs.lean](Defs.lean).
  Formalizes `IsRegularCollection`, `IsRegularWithBound`, and `IsRegular`, proves automatic strong
  connectivity (`IsRegularCollection.isStronglyConnected`) and the preimage double-counting identity
  $\sum_{y \in W} |(xy)^{-1}(T)| = |W| \cdot |T|$ (`sum_card_preimage_append`), and verifies the
  Černý series witness.
* [LinearBound.lean](LinearBound.lean).
  For a proper non-empty subset $T \subset Q$ of size $k$ ($1 \le k < n$), either some $y \in W$
  already satisfies $|y^{-1}(T)| > k$ (extending $T$ in length $\le \ell$), or $|y^{-1}(T)| = k$
  for all $y \in W$. In the uniform-size regime, greedy selection of uncovered states builds an
  inductive `TriangularChain` of `0/1` preimage indicators in
  $V_T = \operatorname{span}_{\mathbb{Q}}\{\mathbf{1}_{y^{-1}(T)} : y \in W\}$ of length
  $\ge \lceil n / k \rceil$ (`ceilDiv_le_finrank_of_cover`). Because
  $\sum_{y \in W} \mathbf{1}_{y^{-1}(T)} = mk\,\mathbf{1}_Q \in V_T$, the all-ones vector
  $\mathbf{1}_Q$ and all complementary weight-$(n - k)$ indicators
  $\mathbf{1}_Q - \mathbf{1}_{y^{-1}(T)}$ also belong to $V_T$, forcing
  $\dim_{\mathbb{Q}}(V_T) \ge \max(\lceil n / k \rceil, \lceil n / (n - k) \rceil)$
  (`dualRankLower_le_finrank_preimageSpan`). Ascending single-letter pullbacks of the centered
  subspace $\operatorname{span}_{\mathbb{Q}}\{\mathbf{1}_{y^{-1}(T)} - (k/n)\mathbf{1}_Q : y \in W\}$
  inside the $(n - 1)$-dimensional zero-sum hyperplane escape within $n - \dim(V_T) + 1$ steps,
  yielding an extending word $x y_+$ of length at most
  $n + 1 + \ell - \max(\lceil n / k \rceil, \lceil n / (n - k) \rceil)$
  (`exists_extending_word_of_isRegularWithBound`).
* [ResetBound.lean](ResetBound.lean).
  Combines a single singular letter at $k = 1$ with backward induction over $2 \le k \le n - 1$,
  and bounds $\sum_{k=2}^{n-1} \max(\lceil n / k \rceil, \lceil n / (n - k) \rceil) \ge 2n H_{\lfloor n/2 \rfloor} - n - 2$
  uniformly across even and odd $n \ge 2$ to obtain the closed-form harmonic, logarithmic, and
  strict Rystsov-improvement theorems.

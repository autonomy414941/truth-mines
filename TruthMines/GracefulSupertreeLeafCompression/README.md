# Graceful Supertree Embeddings and Height-Ordered Leading-Leaf Compression

## Problem Context and Prior Art

The **Ringel–Kotzig Graceful Tree Conjecture** (Ringel 1963; Rosa 1967; Golomb 1972) asserts that
every finite tree $T$ with $m$ edges admits a **graceful labeling**—a bijection
$f : V(T) \to \{0, 1, \dots, m\}$ whose absolute edge differences $|f(u) - f(v)|$ exhaust
$\{1, \dots, m\}$. Equivalently, let $s(T)$ denote the minimum number of edges of a **graceful
supertree** containing $T$ as a subtree (Acharya 1982), and let $\operatorname{grac}(T)$ denote the
minimum span $M$ of an injective **range-relaxed graceful labeling** $f : V(T) \to \{0, \dots, M\}$
with pairwise distinct edge differences (Van Bussel 2002; Pereira, Singh, and Arumugam 2015). Then
$$m \le \operatorname{grac}(T) \le s(T),$$
and the Graceful Tree Conjecture holds for $T$ if and only if $s(T) = m$.

- **Van Bussel (2002)** (*Electron. J. Combin.* 9(1), #R4) proved
  $\operatorname{grac}(T) \le 2m - \operatorname{diam}(T)$ via bipartite BFS level labelings of
  span $2m - h - t_h + 1$.
- **Barrientos and Krop (2017)** (*Graphs Combin.* 33, 287–305, Theorem 2.4) proved
  $\operatorname{grac}(T) \le \lfloor (3m - \operatorname{diam}(T)) / 2 \rfloor$ for **lobsters**,
  without constructing a graceful supertree.
- **Sethuraman, Ragukumar, and Slater (2017)** (*Discrete Math.* 340, 96–106) proved $s(T) < 4m$.
- **Okechukwu (`arXiv:2611.01340v1`, October 31, 2026, Theorem 1.1)** proved the current best
  general graceful supertree bound
  $$s(T) \le 2m - h - t_h + 1 \le 2m - \operatorname{diam}(T),$$
  and explicitly asked in Section 5 whether the lobster range-relaxed bound
  $\lfloor (3m - \operatorname{diam}(T)) / 2 \rfloor$ can be completed to genuine **graceful
  supertrees** without enlarging the label interval, and whether $s(T) \le (2 - \varepsilon)m + K$
  holds for general trees.

## Summary of Machine-Checked Results (Stage 1) and Stage-2 Roadmap

1. **`Defs.lean` (Verified)**:
   - Formalizes `IsGracefulLabeling`, `IsAlphaGracefulLabeling`, `IsRangeRelaxedGraceful`, and
     `HasGracefulSupertreeOfSize` over `SimpleGraph V`.
   - Proves the universal sandwich $m \le \operatorname{grac}(T) \le s(T)$
     (`edgeCard_le_of_isRangeRelaxedGraceful`, `exists_rangeRelaxedGraceful_of_gracefulSupertree`),
     surjectivity onto $\{1, \dots, M\}$ for $M$-edge graceful graphs
     (`mem_image_edgeLabelDiff_of_isGracefulLabeling`), and exact equivalence between the Graceful
     Tree Conjecture and $s(T) = m$ (`hasGracefulSupertreeOfSize_iff_graceful_of_isTree`).
2. **`LeadingLeafCompression.lean` (Verified)**:
   - Introduces **height-ordered BFS level systems** (`HeightOrderedLevelSystem h`), ordering each
     vertex's children by nondecreasing subtree height so the $j_i^*$ leading leaves at every
     intermediate level $1 \le i < h$ contribute zero outgoing edge-difference gaps and compress out
     of the level-offset recurrence (`levelPos`).
   - Proves the compressed span bound
     $$m \le M(S) = 2m + 1 - h - t_h - \sum_{i=1}^{h-1} j_i^* \le 2m + 1 - h - t_h$$
     (`compressedSpan_bounds`), strict improvement over Okechukwu's bound whenever any intermediate
     level has a leading leaf (`compressedSpan_lt_okechukwuSpan_of_pos_saving`), exact parity-split
     telescoping $a + b = M(S)$ (`parity_endpoint_sum_eq_compressedSpan`), exact $M(S) = m$ collapse
     across all caterpillar level systems (`compressedSpan_eq_edgeCount_of_caterpillar_levels`), the
     exact lobster identity $M(S) = 2m + 2 - L(T) - D \le \lfloor (3m - D) / 2 \rfloor$
     (`compressedSpan_lobster_bound`), and the strict acyclic host-window separation
     $\operatorname{pos}(i) + t_i \le \operatorname{rawHost} < M(S) + 1 - \operatorname{pos}(i+1)$
     (`host_raw_strict_acyclic_window`).
3. **`Questions.lean` (Verified — Frontier Registry & Stage-2 Target)**:
   - Registers the settled Stage-1 theorems alongside `RingelKotzigGracefulTreeConjecture`,
     `UniformSubDoubleGracefulSupertreeQuestion`, and Stage-2 graph-completion target
     resolving Okechukwu's §5 lobster graceful supertree question directly on `SimpleGraph.IsTree`.

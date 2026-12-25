# Graceful Supertree Embeddings, Height-Ordered Leading-Leaf Compression, and Lobsters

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

- **Rosa (1967)** proved that every caterpillar admits an $\alpha$-graceful (hence graceful)
  labeling ($s(T) = \operatorname{grac}(T) = m$).
- **Van Bussel (2002)** (*Electron. J. Combin.* 9(1), #R4) proved
  $\operatorname{grac}(T) \le 2m - \operatorname{diam}(T)$ via bipartite BFS level labelings of
  span $2m - h - t_h + 1$.
- **Barrientos and Krop (2017)** (*Graphs Combin.* 33, 287–305, Theorems 2.2 & 2.4;
  `arXiv:1402.0196`, p. 6) introduced left-layered tree representations of excess
  $\operatorname{ex}(T)$, constructing range-relaxed labelings of span $m + \operatorname{ex}(T)$
  and proving $\operatorname{grac}(T) \le \lfloor (3m - \operatorname{diam}(T)) / 2 \rfloor$ for
  **lobsters**, without completing the unused labels to a graceful supertree.
- **Sethuraman, Ragukumar, and Slater (2017)** (*Discrete Math.* 340, 96–106) proved $s(T) < 4m$.
- **Okechukwu (`arXiv:2611.01340v1`, October 31, 2026, Theorem 1.1 & Section 5, p. 9)** proved the
  general graceful supertree bound
  $$s(T) \le 2m - h - t_h + 1 \le 2m - \operatorname{diam}(T),$$
  noted in Section 5 that Barrientos and Krop's lobster range-relaxed bound
  $\lfloor (3m - \operatorname{diam}(T)) / 2 \rfloor$ does not by itself yield a graceful supertree
  of the same size, asked whether $s(T) \le (2 - \varepsilon)m + K$ holds uniformly for general
  trees, and asked separately whether **the prescribed range-relaxed lobster labelings of
  Barrientos and Krop** admit completion to graceful supertrees without enlarging their label
  interval.

These two lobster questions separate cleanly:
- **Free-labeling graceful supertree size bound (`HasGracefulSupertreeOfSize`)**: Every $m$-edge
  lobster $T$ of diameter $D$ ($m \ge 1$) satisfies $s(T) \le \lfloor (3m - D) / 2 \rfloor$ via
  height-ordered leading-leaf relabeling (`lobster_hasGracefulSupertreeOfSize_three_halves`).
- **Prescribed-label Barrientos–Krop completion (`HasPrescribedGracefulSupertreeOfSize`)**:
  **False**—refuted on the subdivided three-leaf star $S(K_{1,3})$ ($m = 6$, $D = 4$,
  $\operatorname{ex}_4 = 1$, $m + \operatorname{ex}(T) = \lfloor (3m - D) / 2 \rfloor = 7$), whose
  prescribed Barrientos–Krop labeling `[4], [5], [3], [6, 7], [1, 0]` omits only vertex label `2`
  and edge difference `6`, which cannot be realized without creating a cycle
  (`not_hasPrescribedGracefulSupertreeOfSize_subdividedClaw`).

## Summary of Machine-Checked Results

1. **`Defs.lean`**:
   - Formalizes `IsGracefulLabeling`, `IsAlphaGracefulLabeling`, `IsRangeRelaxedGraceful`,
     `HasGracefulSupertreeOfSize` (free-labeling supertree embedding),
     `HasPrescribedGracefulSupertreeOfSize` (prescribed-label in-span completion),
     `IsGraphDiameter`, `IsCaterpillarGraph`, and `IsLobsterGraph` over `SimpleGraph V`.
   - Proves $m \le \operatorname{grac}(T) \le s(T)$ (`edgeCard_le_of_isRangeRelaxedGraceful`,
     `exists_rangeRelaxedGraceful_of_gracefulSupertree`), edge-difference surjectivity onto
     $\{1, \dots, M\}$ (`mem_image_edgeLabelDiff_of_isRangeRelaxedGraceful` /
     `mem_image_edgeLabelDiff_of_isGracefulLabeling`), and exact equivalence between the Graceful
     Tree Conjecture and $s(T) = m$ (`hasGracefulSupertreeOfSize_iff_graceful_of_isTree`).
2. **`LeadingLeafCompression.lean`**:
   - Introduces **height-ordered BFS level systems** (`HeightOrderedLevelSystem h`), compressing the
     $j_i^*$ leading leaves out of every intermediate BFS level $1 \le i < h$ via
     $\operatorname{pos}(i + 2) = \operatorname{pos}(i) + t_i + t_{i + 1} - 1 - j_{i + 1}^*$.
   - Proves the compressed span sandwich
     $$m \le M(S) = 2m + 1 - h - t_h - \sum_{i=1}^{h-1} j_i^* \le 2m + 1 - h - t_h$$
     (`compressedSpan_bounds`), strict improvement over Okechukwu's bound whenever
     $\sum_{i=1}^{h-1} j_i^* > 0$ (`compressedSpan_lt_okechukwuSpan_of_pos_saving`), exact
     parity-split boundary telescoping (`parity_endpoint_sum_eq_compressedSpan`), exact $M(S) = m$
     caterpillar collapse (`compressedSpan_eq_edgeCount_of_caterpillar_levels`), the lobster
     identity $M(S) = 2m + 2 - L(T) - D \le \lfloor (3m - D) / 2 \rfloor$
     (`compressedSpan_lobster_bound`), and strict acyclic host-window separation
     (`host_raw_strict_acyclic_window`).
3. **`SupertreeCompletion.lean`**:
   - Constructs the completed host tree `canonicalHostGraph S` on
     `HostVertex S = OrigCoord S ⊕ AuxCoord S` (`|HostVertex S| = M(S) + 1`) with reflected parity
     labeling `hostLabel S : HostVertex S → Fin (M(S) + 1)`.
   - Proves vertex bijectivity (`hostLabel_bijective`), strict acyclic level advance whenever an
     auxiliary vertex attaches to another auxiliary vertex (`auxHost_strict_level`), global
     edge-difference injectivity (`canonicalHostGraph_isGracefulLabeling`), connectivity and tree
     structure (`hasGracefulSupertreeOfSize_of_realization`).
4. **`BfsTreeBridgeAndLobsters.lean`**:
   - Bridges any finite tree `T : SimpleGraph V` (`T.IsTree`) rooted at $r$ to
     `HeightOrderedLevelSystem` and `HeightOrderedTreeRealization` by sorting each vertex's BFS
     children in nondecreasing order of `subtreeHeight`, proving
     `hasGracefulSupertreeOfSize_bfs_leading_leaf` and
     `hasGracefulSupertreeOfSize_two_edges_sub_diam` ($s(T) \le 2m - D$).
   - Proves the unified three-branch spine-radius exclusion theorem
     `no_three_branches_beyond_spine_radius` and diameter-geodesic tall-subtree localization
     `subtreeHeight_on_diameter_geodesic_of_gt_radius`.
   - Deduces exact caterpillar gracefulness (`caterpillar_hasGracefulSupertreeOfSize_edges`,
     `caterpillar_exists_isGracefulLabeling`) for $\operatorname{rad} = 1$, and establishes the
     free-labeling lobster graceful supertree bound for $\operatorname{rad} = 2$
     (`lobster_hasGracefulSupertreeOfSize_three_halves`: every $m$-edge lobster of diameter $D$
     with $m \ge 1$ satisfies $s(T) \le \lfloor (3m - D) / 2 \rfloor$).
5. **`PrescribedLabelLobsterCounterexample.lean`**:
   - Formalizes Barrientos and Krop's (`arXiv:1402.0196`, Section 2, pp. 4–6) general left-layered
     tree representation (`LeftLayeredRepresentation`) and Theorem 2.2 level-wise labeling formula
     (`barrientosKropLevelLabel`, `LeftLayeredRepresentation.bkLabel`).
   - Formalizes the subdivided three-leaf star `subdividedClawGraph` ($m = 6$, $D = 4$, lobster with
     unique nonzero excess $\operatorname{ex}_4 = 1$ and span $m + \operatorname{ex}(T) = 7$),
     verifies its prescribed Barrientos–Krop range-relaxed bipartite labeling
     `[4], [5], [3], [6, 7], [1, 0]` (`subdividedClawBkLabel_isRangeRelaxedGraceful`), and proves
     `not_hasPrescribedGracefulSupertreeOfSize_subdividedClaw`.
6. **`Statement.lean`, `Statement/BfsLevelSystem.lean`, and `Solution.lean`**:
   - States the public claims in `Statement.lean` (`Claim.*`, with canonical BFS level-system
     definitions in `Statement/BfsLevelSystem.lean`) and exports the five matching public theorems
     in `Solution.lean`:
     - `gracefulSupertreeConjectureEquivalence_proved`
     - `leadingLeafCompressedSpanAndAcyclicHostBounds_proved`
     - `heightOrderedLeadingLeafGracefulSupertreeTheorem_proved`
     - `lobsterGracefulSupertreeThreeHalvesBound_proved`
     - `okechukwuPrescribedLobsterSupertreeCompletionQuestion_refuted`.

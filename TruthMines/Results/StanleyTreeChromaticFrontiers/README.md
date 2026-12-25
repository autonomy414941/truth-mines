# Stanley's Tree Isomorphism Conjecture: Rooted-Product Plethysm, Improper Dual Reductions, and Truncated Spanning-Forest Thresholds

Pure-kernel Lean 4 advances, structural reductions, and spanning-forest truncation threshold improvements on **Stanley's Tree Isomorphism Conjecture** (Richard P. Stanley, *A symmetric function generalization of the chromatic polynomial of a graph*, *Adv. Math.* **111**(1), 1995, 166–194, p. 170), building directly on Mathlib's `SimpleGraph`, `SimpleGraph.Coloring`, and `SimpleGraph.IsTree` without `sorry`, `native_decide`, or non-standard axioms.

## Background and Prior Work

For a finite simple graph $G = (V, E)$, Stanley (1995) introduced the **chromatic symmetric function**
$$X_G(x_1, x_2, \dots) = \sum_{\kappa : V \to \mathbb{N}^+\text{ proper}} \prod_{v \in V} x_{\kappa(v)}$$
and proved its **power-sum basis expansion** (Stanley 1995, Theorem 2.5):
$$X_G = \sum_{A \subseteq E} (-1)^{|A|} p_{\lambda(A)},$$
where $\lambda(A)$ is the multiset of connected-component sizes of the spanning subgraph $(V, A)$. Stanley asked whether $X_{T_1} = X_{T_2}$ implies $T_1 \cong T_2$ for all finite trees $T_1, T_2$. While the full conjecture remains open (verified computationally up to $29$ vertices by Heil and Ji, 2019), major partial results and structural reductions include:

- **Subclasses of trees**: Stars, paths, spiders, and $2$-spiders (Jeremy L. Martin, Matthew Morin, and Jennifer D. Wagner, *J. Combin. Theory Ser. A* **115**(2), 2008, 237–253), caterpillars (Martin Loebl and Jean-Sébastien Sereni, *Ann. Inst. Henri Poincaré D* **6**(3), 2019, 357–384), trees with two vertices of degree at least $3$ (David G. L. Wang, Monica M. Y. Yu, and Michael J. Zhang, [arXiv:2308.03980v3](https://arxiv.org/abs/2308.03980), 2024), and broader leaf/trunk decompositions (Matias Gonzalez, Rosa Orellana, and Mario Tomba, [arXiv:2507.15986v1](https://arxiv.org/abs/2507.15986), 2025).
- **Core-weight reconstruction for proper trees (2026)**: A tree is **proper** (`IsProperLeafAdjacent`) if every internal vertex ($\deg \ge 2$) is adjacent to at least one leaf. Recent reconstruction theorems reconstruct proper trees under non-degeneracy assumptions on leaf-attachment core weights: Z. Zeng ([arXiv:2608.18179v1](https://arxiv.org/abs/2608.18179), August 2026; multiplicity-isolated cores), S. A. Awan ([arXiv:2609.13464v2](https://arxiv.org/abs/2609.13464), October 2026, Theorem 1; distinct non-leaf core weights via the first-derivative polynomial $\Phi_T$), and C. Atwell ([doi:10.5281/zenodo.24163712](https://doi.org/10.5281/zenodo.24163712), November 2026; leaf-observed repeated-weight cores).
- **Uniform corona cancellation, proper-to-improper reduction, and truncated layer bounds (2026)**:
  - Awan ([arXiv:2609.13464v2](https://arxiv.org/abs/2609.13464), Theorem 2) proved for uniform leaf-corona extensions $C_q(G) = G \circ (K_{1,q}, r)$ that $\Phi_{C_q(G)} = \Phi_{C_q(H)} \iff X_G = X_H$, and in Theorem 3 proved that the minimum edge-truncation depth $\tau(k)$ at which $X_T^{(\le t)} = \sum_{|A| \le t} (-1)^{|A|} p_{\lambda(A)}$ distinguishes all non-isomorphic $k$-vertex trees satisfies $\tau(k) \ge \lfloor k / 2 \rfloor$ for all $k \ge 4$.
  - Feng ([arXiv:2611.18940v1](https://arxiv.org/abs/2611.18940), November 2026, Corollary 4.12) proved that Stanley's conjecture restricted to the class of **proper** trees implies the full conjecture.

## Summary of Formalized Results

1. **Stanley's Power-Sum Expansion, Global Tree Rigidity, and Star/Path Global Reconstruction (`ChromaticForestExpansion.lean` — foundational formalizations & global strengthening)**:
   - `evalChromaticSymmetric_eq_evalPowerSumBasis`: Proves Stanley's Power-Sum Expansion Theorem (1995, Theorem 2.5) directly from Mathlib proper colorings `G.Coloring α` via monochromatic-edge subset inclusion-exclusion and connected-component constant-coloring factorization.
   - `acyclic_card_edges_add_components` and `chromaticPowerSum_apply_of_isTree`: Proves Euler's forest identity $|E(H)| + c(H) = |V|$ for every finite acyclic graph $H$ and deduces the cancellation-free formula $[p_\mu] X_T = (-1)^{|V| - \ell(\mu)} N_T(\mu)$ where $N_T(\mu) = \text{`forestPartitionCount T μ`}$.
   - `isTree_of_chromaticPowerSum_eq_isTree`: **Global Tree Rigidity** — any finite simple graph $G$ (not assumed connected or acyclic) sharing `chromaticPowerSum` with a tree $T$ is itself a tree of the same order.
   - `forestPartitionCount_leafCut_eq_leafCount`, `starGraph_reconstructible_from_chromaticPowerSum`, and `pathGraph_reconstructible_from_chromaticPowerSum`: Proves exact leaf-count extraction $N_T(\{|V|-1, 1\}) = L(T)$ for $|V| \ge 3$ and unconditional global CSF-reconstruction of all stars `starGraph d` and paths `pathGraph n` among **all** finite simple graphs.

2. **New Universal Rooted-Product Plethysm, Iterated Uniform Leaf-Extension Lifting, and Strictly Improper Dual Equivalence (`RootedProductPlethysm.lean`)**:
   - **`chromaticPowerSum_rootedProduct_eq_plethysm`, `chromaticPowerSum_rootedProduct_scale`, and `chromaticPowerSum_rootedProduct_eq_iff` (New Universal Rooted-Product Cancellation Theorem)**: For *any* finite simple graphs $G_1, G_2$ and *any* finite rooted tree $(R, r)$ of order $q = |W|$, $X_{G \circ (R, r)}$ factors universally through an explicit power-sum plethystic operator `rootedPlethysmMap R r` depending only on $X_G$ and $(R, r)$, satisfies exact scaled projection $[p_{q \cdot \mu}] X_{G \circ (R, r)} = (-1)^{|V|(q - 1)} [p_\mu] X_G$, and obeys the bidirectional cancellation equivalence
     $$X_{G_1 \circ (R, r)} = X_{G_2 \circ (R, r)} \iff X_{G_1} = X_{G_2}.$$
     This strictly generalizes Awan's uniform corona cancellation theorem (`arXiv:2609.13464v2`, Theorem 2) from star fibers $(K_{1,q}, r)$ to arbitrary rooted-tree fibers $(R, r)$.
   - **`exists_tree_iso_uniformLeafExtension_of_chromaticPowerSum_eq`, `iteratedUniformLeafExtension_starGraph_reconstructible`, and `iteratedUniformLeafExtension_pathGraph_reconstructible` (New Global Lifting & Constant-Weight Infinite Families)**: Proves via scaled $(q+1)$-divisible full-forest component counting and the handshake degree bound that `uniformLeafExtension q H` ($q \ge 1$) is globally recognizable among all finite simple graphs from $X_G$ alone, lifting global CSF-reconstructibility across arbitrary iterated uniform leaf-extension sequences `qs : List ℕ` (`∀ q ∈ qs, 1 ≤ q`). For `qs` of length $\ge 2$ on paths or stars, every internal vertex of the resulting core has uniform leaf multiplicity $q_1$ (constant core weight $q_1 + 1$), giving infinite higher-depth families outside the core-weight hypotheses of Zeng (Aug 2026), Awan (Oct 2026, Theorem 1), and Atwell (Nov 2026).
   - **`not_isProperLeafAdjacent_whiskerExtension` and `stanleyTreeConjecture_iff_improperWhiskerClass` (New Strictly Improper Dual to Feng Nov 2026)**: Proves that for every fixed whisker length $m \ge 2$, the $m$-whiskered tree $T \circ (P_{m+1}, 0)$ ($|V(T)| \ge 2$) is strictly improper (`¬ IsProperLeafAdjacent`), yet Stanley's full Tree Isomorphism Conjecture is logically equivalent (`↔`) to CSF-isomorphism restricted to this single fixed-parameter strictly improper class (and to global CSF-reconstruction of trees among all finite simple graphs).

3. **New Sporadic Jumps $\tau(10) \ge 6$, $\tau(11) \ge 6$, $\tau(13) \ge 7$ Above Awan's $\lfloor k / 2 \rfloor$ Spanning-Forest Truncation Bound (`TruncatedForestLayers.lean`)**:
   - `truncatedChromaticPowerSum_eq_iff_forestLayers_eq`: Proves that for any two $k$-vertex acyclic graphs, equality of the $t$-edge-truncated CSF `truncatedChromaticPowerSum t` is equivalent to equality of all spanning-forest partition counts `forestPartitionCount` across layers $0 \le |A| \le t$ ($k - t \le \ell(\mu)$).
   - **`exists_nonisomorphic_10_vertex_trees_matching_half_order_layers`, `exists_nonisomorphic_11_vertex_trees_matching_half_order_layers`, and `exists_nonisomorphic_13_vertex_trees_matching_half_order_layers` (Strict Improvements over Awan 2026 Theorem 3)**: Certifies via a pure-kernel inductive parent-tree engine (`ParentSpec`, `tallyTruncated`, `targetCoeffTruncated`, `0 native_decide`) explicit non-isomorphic tree pairs matching across **all** spanning-forest layers $0 \le |A| \le \lfloor k / 2 \rfloor$ and separating first at $|A| = \lfloor k / 2 \rfloor + 1$:

| Order $k$ | Awan Bound $\lfloor k/2 \rfloor$ | New Certified Bound | Parent Lists $(p_1, \dots, p_{k-1})$ | First Separating Layer & Partition |
| --- | --- | --- | --- | --- |
| $10$ | $5$ | $\mathbf{\tau(10) \ge 6}$ | `[0,0,0,1,2,2,3,4,8]` vs `[0,0,0,1,1,2,4,6,7]` | $\|A\| = 6$ at `[3,3,2,2]` ($-3$ vs $-4$) |
| $11$ | $5$ | $\mathbf{\tau(11) \ge 6}$ | `[0,0,0,0,1,2,2,5,5,8]` vs `[0,0,0,1,2,2,2,4,4,5]` | $\|A\| = 6$ at `[3,3,3,1,1]` ($+8$ vs $+4$) |
| $13$ | $6$ | $\mathbf{\tau(13) \ge 7}$ | `[0,0,0,1,2,2,3,4,4,5,8,11]` vs `[0,1,2,3,3,4,4,5,6,9,9,10]` | $\|A\| = 7$ at `[3,3,3,2,1,1]` ($-29$ vs $-31$) |

   - `exists_nonisomorphic_trees_matching_truncatedLayers_half`: Also formalizes the general all-$k$ baseline $\tau(k) \ge \lfloor k / 2 \rfloor$ for all $k \ge 4$ (Awan 2026, Theorem 3) via an explicit symmetric boundary-cut interval reflection bijection on pointed path trees `pointedPathTree`.

*(Note: Stanley's full Tree Isomorphism Conjecture remains open alongside the open asymptotic threshold problem asking whether $\tau(k) > \lfloor k / 2 \rfloor$ occurs for infinitely many orders $k$.)*

## Module Layout

| File | Description |
| --- | --- |
| `ChromaticForestExpansion.lean` | Stanley's power-sum expansion from `SimpleGraph.Coloring`, Euler's forest identity, global tree rigidity, leaf-cut extraction, and global CSF-reconstruction of stars and paths |
| `RootedProductPlethysm.lean` | Universal rooted-product plethysm & bidirectional cancellation, global recognizability and iterated lifting of uniform leaf extensions, and the strictly improper $m$-whiskered dual equivalence |
| `TruncatedForestLayers.lean` | Truncated spanning-forest layer equivalence, pure-kernel `ParentSpec` engine proving $\tau(10) \ge 6$, $\tau(11) \ge 6$, $\tau(13) \ge 7$, and symmetric-cut reflection proving $\tau(k) \ge \lfloor k / 2 \rfloor$ for all $k \ge 4$ |
| `Statement.lean` / `Solution.lean` | Core definitions, closed `Claim.*` statements, and public theorem exports for the 4 settled structural/threshold theorems |

## Verification

```bash
python3 tools/check_submission.py TruthMines/Results/StanleyTreeChromaticFrontiers
```

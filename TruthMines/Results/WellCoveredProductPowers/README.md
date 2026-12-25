# Well-Covered Powers of Heterogeneous Cartesian Products

Pure-kernel Lean 4 advances on **Question 1.1** of Haobo Ma, Thanh Vu, and Wenlin Zhang, *Well-Covered Powers: Cartesian Products and Cayley Graphs* ([arXiv:2611.03956v1](https://arxiv.org/abs/2611.03956), November 2026), building on `TruthMines.Results.WellCoveredCartesianSquares`, `TruthMines.Results.WellCoveredPrisms`, and the Cartesian-product factor theorems of Bert L. Hartnell and Douglas F. Rall (*Electron. J. Combin.* 20(2), Paper P21, 2013; [arXiv:1204.6681v1](https://arxiv.org/abs/1204.6681)) and Bert L. Hartnell, Douglas F. Rall, and Kirsti Wash (*Graphs and Combinatorics* 34, 1259–1268, 2018; [arXiv:1703.08716v1](https://arxiv.org/abs/1703.08716)).

## Background and Prior Work

A finite simple graph $G$ is **well-covered** (Plummer, 1970) if all maximal independent sets of $G$ have equal cardinality, and has the **well-covered powers property** (`HasWellCoveredPowers G`) if every positive distance power $G^k$ ($k \ge 1$) is well-covered (My Hanh Pham and Thanh Vu, [arXiv:2610.09300v1](https://arxiv.org/abs/2610.09300), October 2026).

- **Ma–Vu–Zhang Question 1.1 (`arXiv:2611.03956v1`, Section 1)**: *Suppose that the Cartesian product $G \square H$ of two connected finite simple graphs has the well-covered powers property. Must at least one of $G$ and $H$ also have the well-covered powers property?*
- **Prior Classifications and Constructions**:
  - **Cartesian squares (`TruthMines.Results.WellCoveredCartesianSquares`)**: Ma, Vu, and Zhang posed Question 1.2 asking whether a connected graph $G$ whose square $G \square G$ has well-covered powers must be complete, proving this for chordal graphs and abelian Cayley graphs. On `main`, `hasWellCoveredPowers_square_iff_eq_top` settles Question 1.2 for all connected finite graphs: $G \square G$ has well-covered powers if and only if $G = \top$ (every complete graph $K_n$, $n \ge 1$).
  - **Prisms and non-well-covered factors (`TruthMines.Results.WellCoveredPrisms`; Ma–Vu–Zhang Theorem 2.10)**: On `main`, `isWellCovered_prism_iff` and `isWellCovered_prism_iff_of_connected` classify well-covered prisms $G \square K_2$ of triangle-free graphs via isolatable vertices. Beyond triangle-free graphs (such as $K_2$ and $C_4$), every complete graph $K_n$ ($n \ge 1$) gives a prism $K_n \square K_2$ with well-covered powers, and Ma–Vu–Zhang (Theorem 2.10) showed via the $6$-vertex three-sun graph $S$ that $S \square K_2$ has well-covered powers even though $S$ itself is not well-covered (here the second factor $K_2$ has well-covered powers).
  - **Arbitrary-diameter construction (Ma–Vu–Zhang Theorem 2.11, Lemma 2.12, and Corollary 2.13)**: Pham and Vu (`arXiv:2610.09300v1`, Section 5) asked whether every connected graph with well-covered powers has diameter at most $3$. Ma, Vu, and Zhang answered this negatively by proving that for $t \ge \max(\alpha(G), \Delta(G) + 1)$, $G \square K_t$ has well-covered powers if and only if $G$ does, and iterating $G \mapsto G \square K_t$ starting from $K_2$ (where both factors at each step have well-covered powers) to construct connected graphs with well-covered powers of every diameter $D \ge 1$.

## Summary of Formalized Results

1. **Hartnell–Rall Factor Theorem and Rectangle-Swap Obstruction (`HartnellRallFactor.lean` — prior work formalization)**:
   - `not_isWellCovered_boxProd_of_isIsolatable`: If $G$ admits an isolatable vertex and $H$ is not well-covered, then $G \square H$ is not well-covered (Hartnell–Rall 2013, Theorem 4).
   - `card_eq_or_of_disjoint_maxIndepIn` and `isWellCovered_or_of_isWellCovered_boxProd`: Formalizes Hartnell–Rall 2013, Theorem 2 (answering Topp and Volkmann 1992) via a direct rectangle-swap argument: for arbitrary finite graphs $G$ and $H$, well-coveredness of $G \square H$ forces $G$ or $H$ to be well-covered.

2. **Triangle-Free Resolution of Question 1.1 (`TriangleFreeProducts.lean`)**:
   - `not_isWellCovered_boxProd_of_triangleFree_card_ge_3` and `card_eq_2_or_of_isWellCovered_boxProd_triangleFree`: Formalizes Hartnell–Rall–Wash 2018, Corollary 3.6 that if $G$ and $H$ are connected nontrivial triangle-free graphs and $G \square H$ is well-covered, then $|V(G)| = 2$ or $|V(H)| = 2$.
   - `hasWellCoveredPowers_or_of_triangleFree`: Deduces an affirmative answer to Ma–Vu–Zhang Question 1.1 whenever both $G$ and $H$ are connected nontrivial triangle-free graphs (of arbitrary diameter).

3. **New Exact Penultimate-Power Pairwise-Minima Spectrum (`PenultimatePower.lean`)**:
   - `dist_boxProd`, `graphEcc_boxProd`, `graphDiam_boxProd`, `isSelfCentered_of_penultimatePower_wellCovered`, and `isSelfCentered_factors_of_hasWellCoveredPowers_boxProd`: Formalizes distance/diameter additivity (Ma–Vu–Zhang Lemma 2.8), Pham–Vu Lemma 2.5, and Ma–Vu–Zhang Corollary 2.9 (self-centeredness of both nontrivial connected factors).
   - **`penultimatePower_maxIndep_card_iff` (New Exact Pairwise-Minima Spectrum Theorem)**: For connected nontrivial finite graphs $G, H$ of diameters $D_G, D_H \ge 1$, a natural number $k$ is the size of a maximal independent set of $(G \square H)^{D_G + D_H - 1}$ if and only if $k = \min(|I_A|, |J_B|)$ for some maximal independent sets $I_A$ of $G^{D_G - 1}$ and $J_B$ of $H^{D_H - 1}$:
     $$\mathcal{M}\bigl((G \square H)^{D_G + D_H - 1}\bigr) = \bigl\{\min(a, b) : a \in \mathcal{M}(G^{D_G - 1}),\; b \in \mathcal{M}(H^{D_H - 1})\bigr\}.$$
   - **`isWellCovered_penultimatePower_or`**: Deduces from the pairwise-minima spectrum that if $(G \square H)^{D_G + D_H - 1}$ is well-covered, then $G^{D_G - 1}$ is well-covered or $H^{D_H - 1}$ is well-covered.

4. **New Unconditional Resolution for $\operatorname{diam}(G \square H) \le 5$, Exact Equivalence Reduction, and Formalization of Ma–Vu–Zhang Theorem 2.11 / Corollary 2.13 (`Question1_1.lean`)**:
   - **`hasWellCoveredPowers_or_of_diam_le_2_le_3`** and **`hasWellCoveredPowers_or_of_diam_boxProd_le_5`**: Combines Hartnell–Rall factor inheritance at power $1$, self-centeredness, and `isWellCovered_penultimatePower_or` at power $D_G + D_H - 1$ to settle Ma–Vu–Zhang Question 1.1 **unconditionally** whenever $\operatorname{diam}(G \square H) \le 5$ (as well as `hasWellCoveredPowers_of_isIsolatable_of_diam_le_2` when one factor has an isolatable vertex and the other has diameter at most $2$).
   - **`maVuZhangQuestion1_1_iff_reduced`**: Proves without weakening any hypothesis that `MaVuZhangQuestion1_1` is logically equivalent (`↔`) to `ReducedHeterogeneousWcpQuestion`, restricting to connected self-centered factors with $\operatorname{diam}(G), \operatorname{diam}(H) \ge 2$ and $\operatorname{diam}(G \square H) \ge 6$, not both triangle-free, where at least one base factor is well-covered (permitting both bases to be well-covered), at least one penultimate power $G^{D_G - 1}$ or $H^{D_H - 1}$ is well-covered, and neither factor has an isolatable vertex when its partner base is not well-covered.
   - `isWellCovered_distancePower_boxProd_top_iff`, `hasWellCoveredPowers_boxProd_top_iff`, and `exists_connected_hasWellCoveredPowers_of_diam`: Formalizes Ma–Vu–Zhang Lemma 2.12, Theorem 2.11, and Corollary 2.13 (iterating $G \mapsto G \square K_{|V(G)| + 1}$ from $K_2$, where both factors have well-covered powers, to construct connected graphs with well-covered powers of every diameter $D \ge 1$).

## Module Layout

| File | Description |
| --- | --- |
| `HartnellRallFactor.lean` | Isolatable-vertex obstruction and rectangle-swap proof of Hartnell–Rall Theorems 4 and 2 |
| `TriangleFreeProducts.lean` | Triangle-free Cartesian-product factor theorem (Hartnell–Rall–Wash Corollary 3.6) and Question 1.1 for triangle-free factors |
| `PenultimatePower.lean` | Distance/diameter additivity, self-centeredness inheritance, and the new exact $\min(a,b)$ penultimate-power spectrum theorem |
| `Question1_1.lean` | Unconditional $\operatorname{diam}(G \square H) \le 5$ resolution of Question 1.1, exact equivalence reduction, and formalization of Ma–Vu–Zhang Theorem 2.11 & Corollary 2.13 |
| `Questions.lean` | `#frontier` registry declarations (4 settled theorems and 1 open general formulation of Ma–Vu–Zhang Question 1.1) |

## Verification

```bash
python3 tools/check_submission.py TruthMines/Results/WellCoveredProductPowers
```

## Consolidation Note

Migrated from `TruthMines/WellCoveredProductPowers/` to `TruthMines/Results/WellCoveredProductPowers/` (`Statement.lean` + `Solution.lean` + internal proof modules). The unproved retired open-question alias `MaVuZhangQuestion1_1General` is omitted from `Statement.lean` (while `MaVuZhangQuestion1_1` remains in `Statement.lean` because it appears in the proved equivalence `Claim.unboundedDiameterWcpAndQuestion1_1Reduction_proved`) and preserved in prose above.

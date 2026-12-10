# Well-Covered Powers of Heterogeneous Cartesian Products

Pure-kernel Lean 4 advances on **Question 1.1** of Haobo Ma, Thanh Vu, and Wenlin Zhang, *Well-Covered Powers: Cartesian Products and Cayley Graphs* ([arXiv:2611.03956v1](https://arxiv.org/abs/2611.03956), November 2026), together with the diameter-three question of My Hanh Pham and Thanh Vu, *On graphs whose powers are well-covered* ([arXiv:2610.09300v1](https://arxiv.org/abs/2610.09300), October 2026), and the Cartesian-product factor theorems of Bert L. Hartnell and Douglas F. Rall (*Electron. J. Combin.* 20(2), Paper P21, 2013; [arXiv:1204.6681v1](https://arxiv.org/abs/1204.6681)) and Bert L. Hartnell, Douglas F. Rall, and Kirsti Wash (*Graphs and Combinatorics* 34, 1259–1268, 2018; [arXiv:1703.08716v1](https://arxiv.org/abs/1703.08716)).

## Background and Open Problems

A finite simple graph $G$ is **well-covered** (Plummer, 1970) if all maximal independent sets of $G$ have equal cardinality, and has the **well-covered powers property** (`HasWellCoveredPowers G`) if every positive distance power $G^k$ ($k \ge 1$) is well-covered.

- **Ma–Vu–Zhang Question 1.1 (`arXiv:2611.03956v1`, Section 1)**: *Suppose that the heterogeneous Cartesian product $G \square H$ of two connected finite simple graphs has the well-covered powers property. Must at least one of $G$ and $H$ also have the well-covered powers property?*
  Ma, Vu, and Zhang classified well-covered powers for homogeneous squares $G \square G$ ($K_1$ and $K_2$ only) and prisms $G \square K_2$ ($K_1$, $K_2$, and $C_4$ only), while leaving general heterogeneous products $G \square H$ open.
- **Pham–Vu Diameter-Three Question (`arXiv:2610.09300v1`, Section 5)**: *Does every connected graph with the well-covered powers property have diameter at most $3$?*

## Main Results

1. **Hartnell–Rall Factor Theorem and Rectangle-Swap Obstruction (`HartnellRallFactor.lean`)**:
   - `not_isWellCovered_boxProd_of_isIsolatable`: If both $G$ and $H$ admit isolatable vertices (maximal independent sets $M$ with a vertex $u \in M$ isolated from $M \setminus \{u\}$ in $G^2$), then $G \square H$ is **not** well-covered (Hartnell–Rall 2013, Theorem 4).
   - `card_eq_or_of_disjoint_maxIndepIn` and `isWellCovered_or_of_isWellCovered_boxProd`: Direct rectangle-swap proof avoiding recursive greedy decompositions that if every pair of maximal independent sets in $G$ is non-disjoint (and likewise in $H$), or unconditionally for arbitrary finite graphs $G$ and $H$, well-coveredness of $G \square H$ forces $G$ or $H$ to be well-covered (Hartnell–Rall 2013, Theorem 2, answering Topp and Volkmann 1992).

2. **Triangle-Free Resolution of Question 1.1 (`TriangleFreeProducts.lean`)**:
   - `not_isWellCovered_boxProd_of_triangleFree_card_ge_three` and `card_eq_two_or_of_isWellCovered_boxProd_triangleFree`: If $G$ and $H$ are connected nontrivial triangle-free graphs and $G \square H$ is well-covered, then $|V(G)| = 2$ or $|V(H)| = 2$ (Hartnell–Rall–Wash 2018, Corollary 3.6).
   - `hasWellCoveredPowers_or_of_triangleFree`: Settles Ma–Vu–Zhang Question 1.1 affirmatively for all connected triangle-free graphs of arbitrary diameter.

3. **Exact Penultimate-Power Maximal-Independent-Set Spectrum (`PenultimatePower.lean`)**:
   - `dist_boxProd`, `graphEcc_boxProd`, `graphDiam_boxProd`: Exact L1 distance, eccentricity, and diameter additivity $\operatorname{diam}(G \square H) = \operatorname{diam}(G) + \operatorname{diam}(H)$ for nonempty connected finite graphs.
   - `isSelfCentered_of_penultimatePower_wellCovered` and `isSelfCentered_factors_of_hasWellCoveredPowers_boxProd`: Formalizes Pham–Vu Lemma 2.5 and deduces that `HasWellCoveredPowers (G □ H)` forces both $G$ and $H$ to be self-centered.
   - **`penultimatePower_maxIndep_card_iff` (New Exact Spectrum Identity)**: For nonempty connected finite graphs $G, H$ of diameters $D_G, D_H \ge 1$ and $D = D_G + D_H$, the maximal-independent-set size spectrum of the penultimate power $(G \square H)^{D - 1}$ satisfies
     $$\mathcal{M}\bigl((G \square H)^{D - 1}\bigr) = \bigl\{\min(a, b) : a \in \mathcal{M}(G^{D_G - 1}),\; b \in \mathcal{M}(H^{D_H - 1})\bigr\},$$
     constructed via maximal bipartite matchings (Kőnig–Hall) between antipodal pairs and coordinate-projection transversals.
   - **`isWellCovered_penultimatePower_or`**: As an immediate corollary of the $\min$-spectrum identity, well-coveredness of $(G \square H)^{D - 1}$ forces at least one of $G^{D_G - 1}$ and $H^{D_H - 1}$ to be well-covered.

4. **Unconditional Resolution for $\operatorname{diam}(G \square H) \le 5$, Complete-Factor Invariance, and Arbitrary-Diameter Answers (`QuestionOneOne.lean`)**:
   - **`hasWellCoveredPowers_or_of_diam_le_two_le_three`** and **`hasWellCoveredPowers_or_of_diam_boxProd_le_five`**: Combines Hartnell–Rall factor inheritance at $k = 1$, isolatable-vertex self-centeredness at diameter $2$, and `isWellCovered_penultimatePower_or` at $k = D - 1$ to settle Ma–Vu–Zhang Question 1.1 **unconditionally** whenever $\operatorname{diam}(G \square H) \le 5$ (covering all factor-diameter pairs with $\min(\operatorname{diam}(G), \operatorname{diam}(H)) \le 2$ and $\max(\operatorname{diam}(G), \operatorname{diam}(H)) \le 3$).
   - `isWellCovered_distancePower_boxProd_top_iff`, `hasWellCoveredPowers_boxProd_top_iff`, and **`exists_connected_hasWellCoveredPowers_of_diam`**: Proves $(G \square K_m)^k$ is well-covered (with $m \ge |V(G)|$) if and only if $G^{k-1}$ is well-covered, so $G \square K_m$ has the well-covered powers property if and only if $G$ does. Iterating $G \mapsto G \square K_{|V(G)|}$ produces connected graphs with the well-covered powers property of **every exact diameter $D \ge 1$**, answering Pham and Vu's diameter-three question in the negative for every $D \ge 4$ (and exhibiting Ma–Vu–Zhang's heterogeneous counterexamples where one factor lacks the well-covered powers property while the other possesses it).
   - **`maVuZhangQuestionOneOne_iff_reduced`**: Exact equivalence reducing Ma–Vu–Zhang Question 1.1 without weakening any hypothesis to self-centered connected non-well-covered or higher-power pairs of combined diameter $\operatorname{diam}(G \square H) \ge 6$ with non-isolatable factors and well-covered penultimate power on at least one side.

## Module Layout

| File | Description |
| --- | --- |
| `HartnellRallFactor.lean` | Isolatable-vertex obstruction and rectangle-swap proof of Hartnell–Rall Theorems 4 and 2 |
| `TriangleFreeProducts.lean` | Triangle-free Cartesian-product factor theorem (Hartnell–Rall–Wash Corollary 3.6) and Question 1.1 for triangle-free factors |
| `PenultimatePower.lean` | Distance/diameter additivity, self-centeredness inheritance, and the exact $\min(a,b)$ penultimate-power spectrum theorem |
| `QuestionOneOne.lean` | Unconditional $\operatorname{diam}(G \square H) \le 5$ resolution of Question 1.1, complete-factor shift theorem, arbitrary-diameter WCP graphs, and exact equivalence reduction |
| `Questions.lean` | `@[frontier]` registry declarations (4 settled theorems and 1 open general formulation of Ma–Vu–Zhang Question 1.1) |

## Verification

```bash
python3 tools/check_submission.py TruthMines/WellCoveredProductPowers --check-frontier
```

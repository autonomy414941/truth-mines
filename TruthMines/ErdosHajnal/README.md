# The Erdős–Hajnal Conjecture (Erdős Problem #61)

This directory contains the Lean 4 campaign on the **Erdős–Hajnal Conjecture** (Erdős and Hajnal, 1989; [Erdős Problem #61](https://www.erdosproblems.com/61)), asserting that for every finite simple graph $H$ there exists an exponent $c_H > 0$ such that every induced-$H$-free graph $G$ on $n \ge 1$ vertices satisfies

$$\max(\omega(G), \alpha(G)) \ge n^{c_H}.$$

## External Frontier (December 2026)

- **Settled induced-forbidden graphs and baseline results (not re-claimed):**
  - All $|V(H)| \le 5$: $|V(H)| \le 4$ (Erdős–Hajnal, 1989), the bull (Chudnovsky–Safra, 2008), $C_5$ (Chudnovsky–Scott–Seymour–Spirkl, *Proc. LMS* 2023), and $P_5, \overline{P_5}$ (Nguyen–Scott–Seymour, 2023/2026; formalized in Lean 4 on Palomar `PALOMAR-2026-12-06-000023`), completed via vertex substitution (Alon–Pach–Solymosi, 2001).
  - All paths $P_k$ and antipaths $\overline{P_k}$ ($k \ge 1$): Nguyen (`arXiv:2610.24887`, Oct 2026) and Huang et al. (`arXiv:2611.01963`, Nov 2026).
  - Six of the 13 complementary pairs of 6-vertex prime graphs: $P_6/\overline{P_6}$, $N/\overline{N}$, $J/\overline{J}$, $E/\overline{E}$, $\mathrm{Bird}/\overline{\mathrm{Bird}}$ (Huang–Ju–Zhou, 2026), and $F/\overline{F}$ (Tran–Nguyen, `arXiv:2608.28551`, Aug 2026).
  - Equivalence between the Erdős–Hajnal property and the edge-density polynomial Rödl property: Bucić–Fox–Pham (`arXiv:2403.08303`, 2024).
  - General arbitrary-$H$ quasi-polynomial bounds: $\exp(c_H \sqrt{\log n})$ (Erdős–Hajnal, 1989) and $\exp(c_H \sqrt{\log n \log \log n})$ (Bucić–Nguyen–Scott–Seymour, `arXiv:2301.10147`, 2023; formalized on Palomar). (Note: the multicolor tournament/edge-coloring generalization for $C \ge 3$ colors was disproved by Hajebi, `arXiv:2612.06264`, Dec 2026; the classical 2-color induced-$H$-free conjecture remains open.)
- **Primary open campaign targets:**
  1. **Single-forbidden $C_6$ (`cycleGraph 6`) and its complement $\overline{C_6}$ (the 3-prism):** smallest open vertex count ($|V(H)| = 6$) and smallest open cycle; Chudnovsky–Scott–Seymour (`arXiv:2102.04994`, Theorem 1.7; published with S. Spirkl in *Proc. LMS* 2023) settled simultaneous $\{C_6, \overline{C_6}\}$-exclusion, while single-forbidden induced-$C_6$-free graphs remain open (with upper exponent barrier $c_{\mathrm{EH}}(C_6) \le \log_{17} 3 \approx 0.38776$ from iterated Paley-$17$ lexicographic powers).
  2. **Polynomial Rödl / iterative sparsification and quantitative blockade reductions** toward single-forbidden $C_6$, remaining 6-vertex prime graphs, trees, and general arbitrary-$H$ bounds beyond $\exp(c_H \sqrt{\log n \log \log n})$.

## Verified Modules (Work in Progress)

- `Defs.lean`: induced-$H$-freeness (`InducedFree H G := IsEmpty (H ↪g G)`), largest homogeneous-set size `homogNum G := max G.cliqueNum G.indepNum`, `HasErdosHajnalProperty H`, `ErdosHajnalConjecture`, complement and isomorphism invariances (`hasErdosHajnalProperty_compl_iff`, `hasErdosHajnalProperty_of_iso`), `cycleGraph k`, pure pairs (`IsCompletePair`, `IsAnticompletePair`, `IsPurePair`), `IsRestrictedSubgraph`, and `HasPolynomialRodlProperty`.
- `Reductions.lean`: constructive greedy independent-set extraction in bounded-degree subsets (`exists_indepSet_subset_of_deg_lt`), restricted-subgraph homogeneous lower bound (`min_card_inv_two_eps_le_homogNum_of_isRestrictedSubgraph`), **Fox–Sudakov polynomial-Rödl-to-Erdős–Hajnal bridge (`hasErdosHajnalProperty_of_hasPolynomialRodlProperty`)**, and complete/anticomplete blockade superadditivity (`sum_card_clique_le_cliqueNum_of_isCompleteBlockade`, `sum_card_indep_le_indepNum_of_isAnticompleteBlockade`).
- `C6Structure.lean`:
  - **Edge-density vs. maximum-degree polynomial Rödl equivalence** (`IsEdgeDensityRestricted`, `exists_isRestrictedSubgraph_of_isEdgeDensityRestricted`, `HasEdgeDensityPolynomialRodlProperty`, `hasPolynomialRodlProperty_iff_hasEdgeDensityPolynomialRodlProperty`) via Markov degree-pruning (`|S| < 2 |S'|`, `(4\varepsilon)`-max-degree restriction), aligning our `HasPolynomialRodlProperty` directly with the Bucić–Fox–Pham (`arXiv:2403.08303`) edge-density formulation.
  - **Quantitative nonempty pure blockades** (`IsQuantitativePureBlockade`, `mul_le_card_biUnion_of_isQuantitativePureBlockade`, `mul_le_cliqueNum_of_isCompleteBlockade`, `mul_le_indepNum_of_isAnticompleteBlockade`) enforcing `2 \le k` and per-block cardinality `|B_i| \ge L \ge 1`.
  - **Single-forbidden $C_6$ (`cycleGraph 6`) structural theorems** (assuming **only** `InducedFree (cycleGraph 6) G`, with zero assumption on $\overline{C_6}$): triangle-freeness (`cycleGraph_six_cliqueFree_three`), universal twin-free induced-$C_6$ embedding detector (`embedding_cycleGraph_six_of_spec`), **bipartite $3 \times 3$ crown ($J_3 - I_3$) exclusion** between any two independent sets (`no_three_crown_of_inducedFree_cycleGraph_six`), **bipartite VC-dimension $\le 2$** between any two independent sets (`not_isShatteredBy_of_inducedFree_cycleGraph_six`), and the dual 3-prism induced-matching exclusion between disjoint cliques (`no_three_matching_cliques_of_inducedFree_prism`).

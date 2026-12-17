# Computability of the Shannon Capacity of Finite Graphs

Status: open

## Target
Determine whether the Shannon capacity of finite simple undirected graphs,
$$\Theta(G) = \sup_{n \ge 1} \alpha(G^{\boxtimes n})^{1/n} = \lim_{n \to \infty} \alpha(G^{\boxtimes n})^{1/n},$$
is Turing-computable to within any prescribed rational tolerance $\varepsilon > 0$ given the adjacency matrix of $G$ (Alon & Lubetzky 2006, Question 6; Boche & Deppe 2025, Remark 1.2) and whether $\Theta(G) \in \mathbb{R}_c$ holds for every finite graph $G$ (Boche & Deppe 2025, Remark 1.1 & Section 6), alongside two coupled external open frontiers:
1. Universal auxiliary-factor multiplicativity $\Lambda(G) := \sup_{H \ne \varnothing} \Theta(G \boxtimes H)/\Theta(H) \stackrel{?}{=} \alpha_{\mathrm{f}}(G)$ for all finite simple graphs $G$, equivalently whether $G$ is universal ($\Theta(G \boxtimes H) = \Theta(G)\Theta(H)$ for all $H$) iff $\Theta(G) = \alpha_{\mathrm{f}}(G)$, equivalently $\lim_{n \to \infty} \Theta(F^{\lor n})^{1/n} \stackrel{?}{=} \alpha(F)$ for all $F$ (Acin, Duan, Roberson, Sainz, & Winter 2017, Section 6; Lavi & Sason 2026, Section 8 Question 4; Chen, Chen, Liang, Mao, & Zuoning, `arXiv:2612.24294v1`, Dec 15, 2026, Sections 25-27 Theorem 27.2);
2. Finite-prefix approximation conjectures for Shannon capacity (Alon & Orlitsky 1995; Alon & Lubetzky 2006, Conjectures 3-4 and Question 5 for $k = 2$).

## Settled in Truth Mines
- **[Lean] Open Ready PR #779 (`543eb0d43f`, `OrderedFitFactor.lean`, `MatchingSplitFactor.lean`, `PetersenAuxiliaryFactor.lean`, `Main.lean`, `README.md`):** Established the general **Two-2-Factor Matching-Split Theorem** breaking strictly beyond Chen et al.'s circular-coloring threshold $\chi_c < 3$ (`arXiv:2612.24294v1`, Dec 2026):
  - `MatchingSplitCert.orderedFit_lexProd` (`MatchingSplitFactor.lean`): every finite graph $H$ on $A \oplus B$ decomposing into two $\Delta \le 2$ induced blocks each admitting a `SlopeOrder` joined by a partial matching yields an explicit rational `OrderedFit` of rank $2(m + 1)$ over $\mathbb{Q}$ for `lexProd H m` for all $m \ge 1$ (via linear-in-$t$ polynomial blocks on $A$, $90^\circ$-rotated blocks on $B$, and Cramer's rule over $\mathbb{Q}[X]$).
  - `auxiliaryFactor_eq_half_of_hom_matchingSplit_perfectMatching`: every finite $G$ admitting a homomorphism $G \to H$ and a perfect matching satisfies $\Lambda(G) = |V(G)|/2 = \alpha_{\mathrm{f}}(G)$.
  - `generalizedPetersen_auxiliaryFactor_eq`: $\Lambda(\mathrm{GP}(n, s)) = n$ for all triangle-free Generalized Petersen graphs ($n \ge 4$, $0 < s < n$, $2s \ne n$, $3s \ne n, 2n$).
  - `petersen_universal_multiplicativity_summary` (`KG(5, 2) = GP(5, 2)`, $\chi_c = 3$, strictly beyond $\chi_c < 3$): $\Lambda(KG(5, 2)) = 5$, $\Theta(KG(5, 2)) = 4$ (via exact rational rank-5 $L D L^\top$ weighted Lovasz representation of $4I + 2A - J$ in $\mathbb{Q}^6$), strict non-universality $\Theta(KG(5, 2)) < \Lambda(KG(5, 2))$, and asymptotic OR-power limit $\lim_{n \to \infty} \Theta((KG(5, 2)^{\boxtimes n})^c)^{1/n} = 2$.
  - `flowerSnark_auxiliaryFactor_eq`: $\Lambda(J_{2k+1}) = 2(2k + 1)$ for all Flower snarks $J_{2k+1}$ ($k \ge 2$) via explicit homomorphism $J_{2k+1} \to KG(5, 2)$ and explicit perfect matching.
- **[Lean] Merged PR #765 (`98aa85c075`, `SpatialTensorBound.lean`, `FifoCommutingValue.lean`, `Questions.lean`):** Refuted Meiburg's Section 6.5 Conjecture 1 under the unmixed Section 6.4.1 / Appendix B partial-isometry NPO model even over unrestricted infinite-dimensional spatial tensor products $\ell^2(\alpha \times \beta)$, proving `meiburgForwardSpatialTensorValue K_V = sqrt(|V|)` while `meiburgForwardCommutingValue G = |V|` and `meiburgBackwardCommutingValue G = |V|` for every nonempty finite simple graph $G$.
- **[Lean] Merged PR #750 (`2b97662ff2`, `PermutationConfig.lean`, `GeneralReversibleCapacity.lean`):** Affirmatively resolved `MeiburgReversibleCapacityEqShannonGeneral` (Meiburg 2025, Section 5), proving $\Theta_{\mathrm{REV}}^{\mathrm{SCC}}(G) = \Theta_{\mathrm{REV}}(G) = \Theta(G)$ for every nonempty finite simple graph $G$.
- **[Lean] Merged PR #684 (`e1a4557b46`):** Fixed-period $m$ automorphism-carry reversible DFA construction for vertex-transitive graphs and `PassesAlgorithm1` soundness/completeness on strongly connected DFAs.
- **[Lean] Merged PR #491 (`ec74757471`):** Finite-dimensional tensor-product suprema (`= 1`) vs. infinite-dimensional Fock spatial-tensor lower bound (`>= sqrt(k)`) on $K_k$ under unmixed NPO constraints, plus `LiteralMixedCondition.lean` capping Section 6.4.1 $0$-$1$ reversible-DFA embeddings at $\alpha(G)$.

## Additional Verified Findings
- **[argument] Prior-Art Correction on Circular Chromatic Number $\chi_c$ vs. `Sector.fit` (`arXiv:2612.24294v1`):**
  - Even-half Möbius ladders $M_{2k}$ ($k \ge 4$ even), the Dodecahedron $\mathrm{GP}(10, 2)$, and Flower snarks $J_{2k+1}$ ($k \ge 2$, which map homomorphically to $C_5$) all have $\chi_c < 3$, so Chen et al.'s `Sector.fit` (`arXiv:2612.24294v1`) already applies to them. By contrast, the Petersen graph $KG(5, 2) = \mathrm{GP}(5, 2)$ has $\chi_c(KG(5, 2)) = 3$, strictly beyond Chen et al.'s $\chi_c < 3$ threshold, and is resolved by PR #779's Two-2-Factor Matching-Split Theorem.
- **[computation] Higher-Degree $(\bar{d}+1)m/2$ Saturation & Exact $\mathbb{F}_2$ Non-Universality Certificates on Prime-Order Paley Graphs:**
  - On triangle-free graphs of average degree $\bar{d} > 3$, copy-interleaved `OrderedFit` on $G \circ K_m$ saturates at slope $\frac{\bar{d}+1}{2} m$: $G_{13}^* = \mathrm{Circ}(13, \{\pm 1, \pm 5\})$ ($d = 4$) hits $r(m) = \lceil 2.5 m \rceil$ (`3, 5, 8, 10, 13` for $m=1..5 \implies \Lambda \ge 26/5 > \vartheta \approx 5.1817$); Clebsch $\mathrm{SRG}(16,5,0,2)$ ($d = 5$) hits `4, 6, 9` for $m=1..3$ ($16/3 < \vartheta = 6$); Grotzsch $M_4$ ($\bar{d} = 40/11$) hits `3, 5, 7, 10` $= \lceil \frac{51}{22} m \rceil$ for $m=1..4$; $KG(7,3)$ ($d = 4, \Theta = 15, \alpha_{\mathrm{f}} = 17.5$) hits `3, 5, 7` at $m=1..3$.
  - $\mathrm{Paley}(17)$ ($\Theta = \vartheta = \sqrt{17} \approx 4.1231$) admits an exact $17 \times 17$ rank-$4$ `OrderedFit` over $\mathbb{F}_2$ already at $m = 1$, proving $\Lambda(\mathrm{Paley}(17)) \ge 17/4 = 4.25 > \sqrt{17}$ and $\lim_{n \to \infty} \Theta(\mathrm{Paley}(17)^{\lor n})^{1/n} \le 4 < \sqrt{17}$.
  - $\mathrm{Paley}(13) \circ K_2$ ($\Theta = \vartheta = \sqrt{13} \approx 3.6056$) admits an exact $26 \times 26$ rank-$7$ `OrderedFit` over $\mathbb{F}_2$ ($\Lambda(\mathrm{Paley}(13)) \ge 26/7 \approx 3.7143 > \sqrt{13}$; over $\mathbb{R}$, $m=3$ achieves $r=10 \implies 39/10 = 3.90 > \sqrt{13}$), and $\overline{G_{13}^*}$ achieves $r=10$ at $m=2$ ($13/5 = 2.60 > \vartheta \approx 2.5088$).

## Ruled Out
- `[argument]` Prior-art settled results in `arXiv:2612.24294v1` (Dec 15, 2026) and `arXiv:2610.00268v1` (Oct 2026); individual 81-vertex $\mathrm{SRG}(81, 30, 9, 12)$ and isolated small-graph certificate PRs.
- `[argument]` Further Meiburg (2025) NPO sub-variants (retired after PR #772 closed unmerged on significance grounds).
- `[argument]` Multi-dimensional additive vector scoring $\mathbf{s} : V(G) \to \mathbb{Z}^d$ on 1-letter tensor powers $M^{\otimes n}$: reduces strictly to 1D `OrderedFit`.
- `[computation]` Fiber-contiguous ordering for slope-$2m$ `OrderedFit` on $KG(5,2) \circ K_m$ (blocked at $m \ge 3$).

## Next
1. Monitor PR #779 review/merge status; if reviewer feedback arrives, address it cleanly.
2. Push universal auxiliary-factor multiplicativity $\Lambda(G) = \alpha_{\mathrm{f}}(G)$ beyond matching-split 2-factors to:
   - All cubic ($3$-regular) triangle-free graphs (or all $3$-colorable / $\chi_c = 3$ cubic graphs without a 2-factor matching split, e.g. general snarks and Isaacs/Blanusa snarks);
   - Infinite families of prime-order Paley graphs $\mathrm{Paley}(p)$ ($p \equiv 1 \pmod 8$ or $p \equiv 1 \pmod 4$) and Kneser graphs $KG(2k+1, k)$ ($k \ge 3$), testing whether algebraic multi-block `OrderedFit` or direct $G^{\boxtimes n}$ polynomial-rank constructions beat $\sqrt{p}$ (generalizing the rank-$4$ $\mathbb{F}_2$ witness on $\mathrm{Paley}(17)$) or break the 1-letter $(\bar{d}+1)m/2$ degree barrier.
3. Revisit the overarching Turing-computability and finite-prefix approximation conjectures (Alon & Lubetzky 2006, Conjectures 3-4 and Question 6; Boche & Deppe 2025, Remark 1.2).

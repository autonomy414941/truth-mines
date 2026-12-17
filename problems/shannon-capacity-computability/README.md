# Computability of the Shannon Capacity of Finite Graphs

Status: open

## Target
Determine whether the Shannon capacity of finite simple undirected graphs,
$$\Theta(G) = \sup_{n \ge 1} \alpha(G^{\boxtimes n})^{1/n} = \lim_{n \to \infty} \alpha(G^{\boxtimes n})^{1/n},$$
is Turing-computable to within any prescribed rational tolerance $\varepsilon > 0$ given the adjacency matrix of $G$ (Alon & Lubetzky 2006, Question 6; Boche & Deppe 2025), alongside two coupled external open frontiers:
1. Remaining open questions in Meiburg, *IEEE Trans. Inform. Theory* 71(5):3305-3316 (May 2025, `arXiv:2403.10985v1`): Conjecture 1 (tensor-product vs. commuting-operator equality) under the unrestricted spatial tensor-product reading, and Conjecture 1 / finite- vs. infinite-dimensional behavior under the literal Section 6.2 mixed-positivity formulation ($0 \preceq U_{g,0} U_{0,g}^\dagger \preceq I$);
2. Universal auxiliary-factor multiplicativity $\Lambda(G) := \sup_{H \ne \emptyset} \Theta(G \boxtimes H)/\Theta(H) \stackrel{?}{=} \alpha_{\mathrm{f}}(G)$ for all $G$, equivalently for all prime-order circulants $G$, equivalently $\lim_{n \to \infty} \Theta(F^{\lor n})^{1/n} \stackrel{?}{=} \alpha(F)$ for all $F$ (Acin et al. 2017; Lavi & Sason 2026; Chen, Chen, Liang, Mao, & Zuoning, `arXiv:2612.24294v1`, Dec 15, 2026).

## Settled in Truth Mines
- **[Lean] Merged PR #750 (`2b97662ff2`, `PermutationConfig.lean`, `GeneralReversibleCapacity.lean`, `Questions.lean`):** Affirmatively resolved `MeiburgReversibleCapacityEqShannonGeneral` (Meiburg 2025, Section 5) for **every** nonempty finite simple graph $G$ without assuming vertex-transitivity:
  $$\Theta_{\mathrm{REV}}^{\mathrm{SCC}}(G) = \Theta_{\mathrm{REV}}(G) = \Theta(G).$$
  Running $S^r \subseteq V^{m r}$ ($r = 2^s, N = m r$) across all $(m r)! / r!$ symmetric-group $S_{m r}$ coordinate schedules with closed-form integer multiplicities $\mu_d(\Sigma) = \frac{(N + m K)!}{(d + m K)!}\prod_{\gamma \in \mathrm{validPartials}(S)} c_\gamma(\Sigma)!$ satisfies $\sum_{\Sigma : \delta_x(\Sigma) = \Sigma'} \mu_{d+1}(\Sigma) \le \mu_d(\Sigma')$ (`sum_configMult_preimages_le`) and $N! \le \sum_{\Sigma_0} \mu_N(\Sigma_0)$, so an $\ell = O(s)$ binary-tree funnel and minimal sink-SCC trim achieve growth rate $|S|^{2^s / (m \cdot 2^s + \ell(s))} \to |S|^{1/m}$ as $s \to \infty$.
- **[Lean] Merged PR #684 (`e1a4557b46`):** Fixed-period $m$ automorphism-carry reversible DFA construction for vertex-transitive graphs and `PassesAlgorithm1` soundness/completeness on strongly connected DFAs.
- **[Lean] Merged PR #491 (`ec74757471`):** Finite-dimensional bipartite tensor-product suprema (`= 1`) vs. infinite-dimensional Fock spatial-tensor / commuting-operator lower bound (`>= sqrt(k)`) on $K_k$ under Meiburg's unmixed Section 6.4.1 / Appendix B NPO constraints, plus `LiteralMixedCondition.lean` capping Section 6.4.1 reversible-DFA embeddings on $C_5$ at $\le 2 < \sqrt{5}$.

## Additional Verified Findings
- **[computation] + [argument] Interleaved Ordered Fitting on $\mathrm{Paley}(13) \circ K_2$:** Whereas contiguous ordering `[0,0, ..., 12,12]` on $\mathrm{Paley}(13) \circ K_2$ ($\mathrm{Paley}(13) = \mathrm{Circ}(13, \{1,3,4,9,10,12\})$, $\Theta = \vartheta = \sqrt{13} \approx 3.60555$) fails at rank 7 by border-rank drift, cyclic interleaved ordering `[(v,0) for v in 0..12] ++ [(v,1) for v in 0..12]` admits a smooth transverse real rank-7 Ordered Fitting root (`err = 4.44e-16`, `max|M| = 25.30`, full Jacobian row rank `195/195`, `min_sv(J) = 4.88e-4`), indicating interleaved vertex orderings strictly outperform contiguous blow-up orderings ($\Lambda(\mathrm{Paley}(13)) \ge 26/7 > \sqrt{13}$ once algebraically certified).
- **[computation] + [argument] Exact Rational Rank-5 Certificate on $G_{13}^* \circ K_2$:** For $G_{13}^* = \mathrm{Circ}(13, \{1,5,8,12\})$ ($\vartheta \approx 5.1817$), a dual Vandermonde moment-curve construction yields an exact $26 \times 26$ rational rank-5 Ordered Fitting matrix (`SymPy`), proving $\mathrm{ord\_minrank}_{\mathbb{Q}}(G_{13}^* \circ K_2) = 5 < 2 \cdot \mathrm{ord\_minrank}_{\mathbb{F}}(G_{13}^*) = 6$ and $\Lambda(G_{13}^*) \ge 26/5 = 5.20 > \vartheta(G_{13}^*)$.
- **[argument] Stationary Partial-Isometry NPO without rank-1 anchor:** At every finite SDP level $L$ (and in $(L(F_k), \tau_{\mathrm{reg}})$ / finite Schreier quotients of girth $> 4L$), dropping the rank-1 returning state allows $\rho = k$ on $K_k$ despite $\Theta(K_k) = 1$.

## Ruled Out
- `[argument]` Prior-art settled results in `arXiv:2612.24294v1` (Dec 15, 2026) and `arXiv:2610.00268v1` (Oct 2026); individual 81-vertex $\mathrm{SRG}(81, 30, 9, 12)$ and small-graph rank enumerations (permanently closed).

## Next
1. Analyze Meiburg's remaining open NPO problems in `Questions.lean`: exact behavior of the literal Section 6.2 mixed-positivity formulation ($0 \preceq U_{g,0} U_{0,g}^\dagger \preceq I$) across arbitrary tensor-product and commuting-operator Hilbert-space models, and unrestricted spatial tensor-product vs. general commuting-operator values under the unmixed formulation.
2. Investigate algebraic certification of interleaved Ordered Fitting bounds on prime circulants (including $\mathrm{Paley}(13)$ and open-capacity $\mathrm{Circ}(13, \{1,2,4,9,11,12\})$) and computability barriers for $\{(G, R) : \Theta(G) < R\} \stackrel{?}{\in} \Sigma_1^0$.

# Computability of the Shannon Capacity of Finite Graphs

Status: open

## Target
Determine whether the Shannon capacity of finite simple undirected graphs,
$$\Theta(G) = \sup_{n \ge 1} \alpha(G^{\boxtimes n})^{1/n} = \lim_{n \to \infty} \alpha(G^{\boxtimes n})^{1/n},$$
is Turing-computable to within any prescribed rational tolerance $\varepsilon > 0$ given the adjacency matrix of $G$ (Alon & Lubetzky 2006, Question 6; Boche & Deppe 2025), alongside the coupled external open problems of exact threshold decidability $\Theta(G) > R$ (Haviv 2018), non-vertex-transitive reversible-automaton zero-error capacity $\Theta_{\mathrm{REV}}(G) \stackrel{?}{=} \Theta(G)$ (Meiburg, *IEEE Trans. Inform. Theory* 71(5):3305-3316, May 2025, Section V), and regular-language unattainability / non-Perron capacity existence (Lavi & Sason, *AIMS Mathematics* 11(1):2747-2796, Jan 2026, Section 8).

## Verified progress & central gap
1. **Exact Reversible-Automaton Capacity Equality on All Vertex-Transitive Graphs (`[Lean]`, Ready PR #684):**
   - `[Lean]` Resolved Meiburg (2025, Section V & Appendix A) on all nonempty finite simple vertex-transitive graphs (`reversibleCapacity_eq_shannonCapacity_of_isVertexTransitive`, `sccReversibleCapacity_eq_shannonCapacity_of_isVertexTransitive`): $\Theta_{\mathrm{REV}}^{\mathrm{SCC}}(G) = \Theta_{\mathrm{REV}}(G) = \Theta(G)$ under both the unrestricted Section 2/5 operational definition and the Section 3 strongly connected single-state Algorithm-1 normal form (`passesAlgorithm1_iff_isDistinguishable`, `biReachTyped`), via an explicit $m$-periodic coset-stabilizer automorphism-carry reversible partial DFA `autCarryAutomaton` achieving exact block count $|L(N m)| = |S|^N$ without Theorem 10's suffix-rewinding exponent loss.
   - `[Lean]` + `[computation]` Proves $\Theta_{\mathrm{REV}}^{\mathrm{SCC}}(C_n) = \Theta_{\mathrm{REV}}(C_n) = \Theta(C_n)$ for all cycle graphs $C_n$ ($n \ge 1$, improving Meiburg Theorem 15's $\Theta_{\mathrm{REV}}(C_7) \ge \sqrt{10}$ to exact equality; explicit 91-state $\mathbb{Z}_7$-equivariant 3-periodic reversible partial DFA on $C_7$ achieves $33^{1/3} = \alpha(C_7^{\boxtimes 3})^{1/3}$, overcoming the 1-root $S^*$ ceiling $32^{1/3}$).
   - `[argument]` + `[computation]` For general graphs without automorphisms, coordinate cyclic shifts $\mathbb{Z}_B$ + Gilbert-Varshamov minimum-distance pruning inside $S \subseteq V(G)^B$ only recover Meiburg's Theorem 10 exponent $\Theta(G)^{\log |G| / (\log |G| + \log \Theta(G))}$, while single-letter reversible unshifting of constant-composition type classes fails at $B = 4, U = \binom{[4]}{2} \subset \{0,1\}^4$ ($|U| = 6$, out-degree 1 at Layer 3 caps transitions at $4R < 6R$); hence non-vertex-transitive $\Theta_{\mathrm{REV}}(G) \stackrel{?}{=} \Theta(G)$ remains open.
2. **Unmixed Quantum NPO Separation (`[Lean]`, PR #491 merged) & Forward/Backward NPO Bounds (`[argument]` + `[computation]`):**
   - `[Lean]` On $K_k$ ($k \ge 2$), finite-dimensional bipartite tensor-product suprema of Meiburg's unmixed NPO equal $1 = \Theta(K_k)$, whereas infinite-dimensional spatial-tensor Fock models attain $k^{P/(2(P+1))} \to \sqrt{k}$.
   - `[argument]` + `[computation]` Under Section 6.2 forward closure, right-to-left suffix Schmidt-rank drops collapse `meiburgForwardFiniteTensorValue G = alpha(G)`; under Algorithm-1 backwards closure, `meiburgBackwardFiniteTensorValue G <= H_f(G; C)` while Chawin & Haviv (2023) rule out constant-factor chromatic bounds from asymmetric co-minrank alone.
3. **Lind Weak-Perron Obstruction, Weighted Pentagon Blowups & Reduction Barriers (`[argument]` + `[computation]`):**
   - `[argument]` + `[computation]` Regular zero-error graph languages have growth rate $0$ or a weak-Perron algebraic integer (Lind 1984). By Vrana (2021) + convex-corner duality, $\Theta(G[\mathbf{w}]) = \max_P \Theta(G, P) \prod_v w_v^{P(v)}$; on non-vertex-transitive $G_7 = C_5[2, 2, 1, 1, 1]$, $\alpha(G_7^{\boxtimes k}) = 3, 10, 31$ ($k=1,2,3$), $\alpha(G_7^{\boxtimes 4}) \in [100, 104]$, $\chi_f(G_7) = 3.5$, and $\vartheta(G_7) \approx 3.1965575937$ is the non-Perron middle root of $t^3 - 5t^2 - 8t + 44 = 0$.
   - `[argument]` Anti-synchronization partial-DFA criterion for $\Theta(G) > \lambda$; voltage-cover, join-Parikh abelianization, and polynomial-attenuation obstructions to Wang-tiling and 1D matrix-product encodings; and gap-$\mathrm{MIP}^* = \mathrm{RE}$ non-lower-semicomputability of $\overline{\xi}_f \in \Delta(\mathcal{G})$.

## Ruled out
- `[argument]` + `[computation]` Recognizability of 1-root $S^*$ by any finite reversible partial DFA for any 33-element independent set $S \subseteq V(C_7)^3$ (sharp 1-root $S^*$ ceiling is $32$, whereas multi-orbit carry `autCarryAutomaton` reaches $33$).
- `[argument]` + `[computation]` Single-letter reversible unshifting of constant-composition type classes $T_{(1/2,1/2)}^4$ ($|U|=6 > 4$), prefix-closed ($F = Q$) zero-error DFAs exceeding $\alpha(G)$, and strongly connected $d \in \{2, 3\}$ reversible DFAs on $C_7$ exceeding $3.0$.
- `[argument]` Standalone follow-up PR solely extending PR #491 on NPO variants; constant-factor chromatic bounds from asymmetric co-minrank alone; 2D Wang-tiling, 1D Blondel-Tsitsiklis mode-join, Diophantine histogram, and finite-test LP upper stopping rules.
- `[computation]` + `[argument]` Individual 81-vertex $\mathrm{SRG}(81, 30, 9, 12)$ and small-graph rank enumerations (permanently closed).

## Next
1. Test whether non-vertex-transitive graphs such as $G_7 = C_5[2, 2, 1, 1, 1]$ or asymmetric blowups exhibit a strict reversible-capacity gap $\Theta_{\mathrm{REV}}(G) < \Theta(G)$ via state-entropy / partial-bijection flow conservation, or whether multi-block variable-rate reversible coding closes the Theorem 10 gap without graph automorphisms.
2. Determine whether $C_\Theta(C_5)$ separates from $\mathrm{TH}(C_5)$ on $G_7 = C_5[2, 2, 1, 1, 1]$ (via exact $\alpha(G_7^{\boxtimes 4})$ and non-uniform complementary graph entropy $\overline{H}(C_5, P)$, Marton 1993 / Chesneau & Chou 2023) or yields a non-weak-Perron capacity unattainable by any regular language (Lavi & Sason 2026), and explore non-commutative pair-automaton threshold reductions for $\Theta(G) > R$ (Haviv 2018).

## Branch / PR
PR #491 (`shannon-capacity-computability`) merged; Ready PR #684 (`shannon-reversible-capacity`) open for $\Theta_{\mathrm{REV}}(G) = \Theta(G)$ on all vertex-transitive graphs. Core computability and non-vertex-transitive $\Theta_{\mathrm{REV}}(G)$ remain open.

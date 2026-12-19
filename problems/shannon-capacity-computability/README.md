# shannon-capacity-computability

Status: open

## Active Target & Scope (value 49)
**Primary open problem:** Turing computability vs. undecidability of the ordinary Shannon zero-error capacity
$$\Theta(G) \;=\; \sup_{n \ge 1} \alpha(G^{\boxtimes n})^{1/n} \;=\; \lim_{n \to \infty} \alpha(G^{\boxtimes n})^{1/n}$$
on exact finite simple graphs $G$ given discretely by their adjacency matrices: given a nonempty finite simple graph $G$ and rational $\varepsilon > 0$ (or precision $2^{-t}$), does a single algorithm always halt and output a rational within $\varepsilon$ of $\Theta(G)$?
- **Canonical references:** Alon & Lubetzky (2006, `arXiv:cs/0608021`); Boche, Schaefer, & Poor / Boche & Deppe (`arXiv:2010.06873v3`, explicitly leaving exact finite graphs open in contrast to computable-real channel matrices); Zuiddam (2019, *Combinatorica*, asymptotic spectrum duality); Meiburg (2025, *IEEE Trans. Inform. Theory* 71(5), `arXiv:2403.10985`).
- **Fundamental recursion-theoretic polarity:** Because $a_n = \alpha(G^{\boxtimes n})$ is supermultiplicative, $\Theta(G) = \sup_{n \ge 1} a_n^{1/n}$ is unconditionally lower semicomputable ($\{(G, q) : \Theta(G) > q\} \in \Sigma_1^0$ and $\{(G, q) : \Theta(G) \le q\} \in \Pi_1^0$ for $q \in \mathbb{Q}_{>0}$). Consequently:
  1. **Computability ($\varepsilon$-approximation)** is equivalent to upper semicomputability ($\{(G, q) : \Theta(G) < q\} \in \Sigma_1^0$), i.e., an effective sequence of rational upper bounds $U_m(G) \ge \Theta(G)$ with $\inf_{m \ge 1} U_m(G) = \Theta(G)$.
  2. **Uncomputability ($\varepsilon$-approximation impossibility)** requires a computable reduction $M \mapsto (G_M, K_{\mathrm{low}}, K_{\mathrm{high}})$ with an explicit rational gap $K_{\mathrm{low}} < K_{\mathrm{high}}$ such that **halting** ($M \in H \in \Sigma_1^0$) implies $\Theta(G_M) \ge K_{\mathrm{high}}$ whereas **non-halting** ($M \notin H \in \Pi_1^0$) implies $\Theta(G_M) \le K_{\mathrm{low}}$ (i.e. $\alpha(G_M^{\boxtimes n}) \le K_{\mathrm{low}}^n$ for all $n \ge 1$). No valid reduction can invert this polarity ("non-halting $\iff \Theta(G_M) > q$" is impossible since $\Theta(G_M) > q$ is $\Sigma_1^0$).
- **Existing repository modules:**
  - `StrongProductCapacity` (`shannonCapacity`, `strongPower`, `shannonCapacity_gt_of_indepSet`).
  - `ShannonCapacityComputability` (`PR #491`, `PR #750`, `PR #765`, `PR #779`, `PR #805`, `PR #822`): includes `sccReversibleCapacity_eq_shannonCapacity` ($\Theta_{\mathrm{REV}}^{\mathrm{SCC}}(G) = \Theta_{\mathrm{REV}}(G) = \Theta(G)$ on all nonempty finite simple graphs) and three-tier separation $1 < \sqrt{k} < k$ of Meiburg's unmixed NPO model.
  - `StrictStability` (`PR #728`) and `SingleFold/CounterMachine`: pure Lean 4 `Mathlib.Computability` (`Primrec`, `Computable`, `REPred`, `halts_re`, `halts_not_computable`) and Minsky counter-machine compilation infrastructure.

## Active Investigation Plan
1. **Two-Sided Mathematical Attack With Strict Self-Falsification:**
   - **Route A (Gap-creating halting reduction $M \mapsto G_M$):** Analyze whether strong-product coordinate symmetry ($S_n$ permutation invariance of $G_M^{\boxtimes n}$ with zero inter-coordinate edges) permits verifying an arbitrarily long finite halting transcript of length $T$ (boosting $\Theta(G_M)$ across a constant/rational factor gap when $M$ halts while bounding $\alpha(G_M^{\boxtimes n}) \le K_{\mathrm{low}}^n$ for all $n$ when $M$ never halts), testing every candidate gadget on small halting/non-halting machines and checking fractional clique cover / Lovasz $\vartheta$ / Haemers rank obstructions.
   - **Route B (Effective upper-bound hierarchy $U_m(G) \downarrow \Theta(G)$):** Analyze Meiburg's literal Section 6.2 mixed-positivity NPO SDP hierarchy ($0 \preceq U_{g,0} U_{0,g}^\dagger \preceq I$, left open in `Questions.lean`), asymptotic-spectrum relative fractional independence LPs, and co-c.e. upper-bound certificates to test whether any computable SDP/LP relaxation converges to $\Theta(G)$ or admits an explicit finite-graph integrality gap.
2. **Submission Discipline:** Once a gap-free proof of computability or uncomputability of $\Theta(G)$ passes computational stress tests, open an early Draft PR with exact Lean 4 theorem statements, proof architecture, and prior-art check before full pure Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms only).

## Archived Findings From Terminated Single-Graph $G_{13}^*$ Exploration (Closed per Owner Pivot)
Single-graph chasing on $G_{13}^* = \mathrm{Circ}(13, \{\pm 1, \pm 5\})$ is permanently closed. Verified results archived for record only:
- Closed-form 6-case multiplier `explicit_u(p, s)` settles $\Lambda(\mathrm{Circ}(p, S)) = \alpha_{\mathrm{f}}(\mathrm{Circ}(p, S))$ for all prime-order circulants of degree $\le 4$ except $(p, s) = (13, 5)$.
- Group-ring upper-triangular circulant rank equivalence $\sup_{r} S^*(r; F)/r = \sup_S 13 S / r_{\mathrm{circ}}^*(S; F)$ over $M_S(F[X]/(X^{13}-1))$; over $\mathbb{F}_{2^{12}}$, $r_{\mathrm{circ}}^*(1) = 4$ (Singer $4$-sets) and $r_{\mathrm{circ}}^*(2) = 6$; over $\mathbb{C}$, $r_{\mathrm{circ}}^*(1..8) = 5, 6, 8, 10, 13, 16, 18, 20$.
- Dual Bootstrap Percolation duality $W_{t+1}(v) = W_t(v) + \bigcap_{u \in N_G(v)} W_t(u)$ on $(F^r)^\vee$; verified $S^*(1..3; F) = 4, 11, 17$, $S^*(4; \mathbb{F}_2) = 24$ (`176,380,352`-leaf exhaustive), $S^*(5; F) = 30$, $S^*(6; \mathbb{F}_2) \ge 37$, $S^*(7; F) = 43$, $S^*(21; \mathbb{F}_2) \ge 131$ ($\Lambda(G_{13}^*) \ge 131/21$), and $\alpha((G_{13}^*)^{\boxtimes 2}) \ge 19$.

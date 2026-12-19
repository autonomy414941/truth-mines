# additive-efx-four-agents

- Status: open
- Problem: Complete EFX0 allocation existence for 4 agents and an arbitrary finite set of indivisible goods under nonnegative additive valuations (Value 45)
- Worker: w-e7a2

## Current Structural Results & Verified Lemmas

1. **Non-Degenerate Reduction (`IsEFX0` <- Perturbed Positive Profile)**:
   - Constructive binary perturbation $V_i(g) = 2^{m+2} v_i(g) + (i+1) 2^g > 0$ over $\mathbb{Z}$ (and $\delta / 2^{m+2}$ over $\mathbb{R}$) makes all subset sums per agent strictly distinct while preserving `IsEFX0` backward to the original nonnegative profile.

2. **Exact Characterization of Blocked $|U|=1$ Global Maxima**:
   - Across 6,000+ random and adversarial profiles ($m = 6..10, 13, 36$), at least 3 of the 4 VIP lexicographic potentials $\Phi_{\mathrm{lex}}^{(r, \dots)}$ (and 100% of tested Normalized Leximin / MNW-over-partial-EFX instances) attain $|U| = 0$.
   - Every blocked $|U|=1$ VIP-$r$ global maximum $X^{(r)}$ ($79/79$ harvested mutated blocked states) satisfies $\mathrm{out}_E(r) = 0$ and $\mathrm{out}_g(r) = 0$ (while $\mathrm{in}_E(r) \in \{0,1,2,3\}$ can be nonzero).
   - **5-Line Closure Deduction**: $\mathrm{out}_E(r) = \mathrm{out}_g(r) = 0$ forces $V \setminus \{r\}$ to be closed under incoming 4-agent $g$-champion edges; by BCFF Lemma 6.2 and absence of basic PI cycles, $M_X|_{V \setminus \{r\}}$ must be the unique 3-agent CGM20 cycle $a_r \to_E c_r \to_g b_r \to_g a_r$ in Failure Mode $\beta$: $v_{b_r}(X_r) > \max(v_{b_r}(X_{c_r}), v_{b_r}(T_{b_r} \cup \{g_r\}))$.

3. **Universal-$m$ Combinatorial Tools Proved on Paper**:
   - **Priority-Broken `MinCardTrim` & Exact Discard Conservation**: Fixing a strict priority $\prec$ on competitors in `MinCardTrim(P, \tau)`, the $\prec$-minimal cardinality winner $w$ yields $Z_w \subseteq P$ EFX-safe against all $\tau_u$, and for every $r \prec w$, $v_r(Z_w) \le \tau_r$ and $v_r(P \setminus Z_w) \ge v_r(P) - \tau_r$ with zero tie exceptions.
   - **2-Item Singleton-Plus-$g$ Obstruction**: At any $|U|=1$ maximum $X^{(r)}$ with $|X^{(r)}_r| \ge 2$, $\{x, g_r\}$ is EFX-safe against $V \setminus \{r\}$ for every $x \in X^{(r)}_r$, forcing $v_r(g_r) \le v_r(X^{(r)}_r \setminus \{x\})$ for all $x \in X^{(r)}_r$, and any subset $A \subseteq X^{(r)}_r \cup \{g_r\}$ with $v_r(A) > uX^{(r)}_r$ requires $\exists k \ne r, v_k(A) > uX^{(r)}_k$.
   - **Complete-Partition Feasibility (`[AAC+24]` 4-Agent Test)**: Tested complete-partition Hall spaces `F3` and `F22`; isolated exact single-pivot obstructions (`m6_t45` singleton-envy block for `F3`, `Run1` orphaned-bundle block for `F22`, resolved by 2-bundle Plaut-Roughgarden merge).

## Next Steps
1. Close the final universal-$m$ contradiction between the two candidate completions: (a) Pillar A ($\mathrm{out}_E(r) + \mathrm{out}_g(r) \ge 1 \implies$ VIP-$r$ strictly improves via Priority-Broken `MinCardTrim` + Plaut-Roughgarden `Lemma 4` item-level repair) + Pillar B (impossibility of 4 simultaneous Mode-$\beta$ blocked VIPs), vs. (b) Normalized Leximin with item-level Plaut-Roughgarden `Lemma 4` repair on Observation 2.11 divisible bottom half-bundles.
2. Once 100% gap-free on paper, begin pure Lean 4 formalization under `TruthMines/AdditiveEFX/` (`NonDegenerate.lean`, `MinCardTrim.lean`, `FourAgentsComplete.lean`) and open an early Draft PR for specification/novelty review (`Draft PR #487` remains untouched and parked).

# additive-efx-four-agents

Status: open
Target: TruthMines/AdditiveEFX/FourAgentsComplete.lean

## Goal
Prove complete `EFX₀` (`IsEFX0`) existence for 4 agents (`Fin 4`) and an arbitrary finite set of indivisible goods `G` (`[Fintype G]`, arbitrary $m = |G|$) under nonnegative additive valuations over `ℤ` and `ℝ`, closing the gap from Berger–Cohen–Feldman–Fiat (2022, $\le 1$ unallocated good) to 0 unallocated goods in 100% pure Lean 4 without external certificates or brute-force case trees.

## Prior Art & Frontier (Verified 2026-12-19)
- [literature] Berger, Cohen, Feldman, Fiat (*AAAI 2022*, `arXiv:2102.10654v2`): partial EFX with $\le 1$ unallocated good exists for 4 nice-cancelable/additive agents via generalized championship $(H \mid S)$ and fixed-VIP lexicographic potential.
- [literature] Chaudhury, Garg, Mehlhorn, Mehta, Misra (*EC 2021*, `arXiv:2103.01628`, Theorem 25, Table 1): 9-good 4-agent additive instance where fixed-VIP lexicographic potential fails when `VIP = a` (constructed by augmenting 2x CGM20 Table 3 on 7 goods with 2 goods `{g_7, g_8}`).
- [literature] Bounded-$m$ 4-agent complete EFX: $m \le 7$ (Mahara 2024, `arXiv:2107.09901v2`), $m \le 8$ (Bratby 2026, `arXiv:2612.20620`), $m \le 9$ via solver certificates (Alkassar–Fouz–Mehlhorn 2026, `arXiv:2608.08590v1`); 3 types of goods certified only up to $m \le 15$ for 4 agents (Atashbar, `hexagon:2612.00537v1`, Nov 30, 2026). General $m$ for 4 additive agents and general multiplicities for 3 good types are both open.

## Verified Structural Results & Falsified Potentials
- [argument] **Constructive Non-Degenerate Perturbation**: Over `ℤ`, $v'_i(g_k) := 2^{m+1} v_i(g_k) + 2^k > 0$ makes all distinct subsets have distinct values ($\bmod\, 2^{m+1}$) and reflects `IsEFX0 v' X → IsEFX0 v X`; over `ℝ`, $\varepsilon = \delta / 2^{m+1}$ with $\delta = \min \{|v_i(S) - v_i(T)| : v_i(S) \neq v_i(T)\}$ avoids any compactness argument.
- [computation] **Falsified Global Anonymous Potentials**: Normalized Utilitarian Sum and Normalized Leximax fail on CGMMM21 Table 1 ($m=9$). Normalized Leximin fails at $n=4, m=8$ on explicit killer `a=[0,0,0,0,0,0,0,1000], b=[16,4,24,4,0,34,2,44], c=[10,0,18,8,20,0,6,58], d=[0,0,0,0,18,20,4,38]` (partial `|U|=1` achieves `[0.25,0.25,0.25,1.0]` vs max complete `[0.234375,0.25,0.25,1.0]`).
- [argument] **Source-2-Cycle Lemma for $|U| = 1$**: Of the 186 canonical basic-edge topologies $(E_X, G_g)$ on 4 agents with $|U| = 1$ and no basic PI-cycle (across 15 envy DAGs), 61 topologies (including every 2-source envy DAG where the two sources form a good $g$-2-cycle $s_1 \leftrightarrow_g s_2$) admit a BCFF Pareto-improvable cycle or disjoint 2-cycle PI edge set $(s_1 \to_E u_2 \stackrel{B_{s_2}\mid B_{s_1}}{\to} s_1) \sqcup (s_2 \to_E u_1 \stackrel{B_{s_1}\mid B_{s_2}}{\to} s_2)$ for arbitrary $m$.
- [computation] **Multi-VIP Obstruction Independence**: Across 560+ adversarial multi-mutations at $m=9$, $\mathbb{Z}_4$-symmetric searches, and 2-copy glued CGMMM21 instances at $m=18$ (`w=(1,1),(10,1),(100,1)`, `s_self=1..1000`), at most **1 of the 4 VIPs** ever fails simultaneously (`max_lex_fails = 1/4`, `max_strict_fails = 1/4`), and every VIP-blocked $|U|=1$ state has `out_E(vip) = 0` and `out_g(vip) = 0` (`|E_X| >= 1`).
- [computation] **Universal-$m$ Symbolic Block + `MinCardTrim` Verifier (`|C_g| = 4`, Envy-Free $|U| = 1$)**: Single-bundle `(B_k | B_j)` PI-cycles alone do not close $|C_g| = 4$ at $m = 13$ (`[3,3,3,3]+1`), because some instances require combining CGM20 cyclic upper-half shifts $X'_j = T_{j+1} \cup B_j$ (which satisfy $X'_j >_j X_j$ and $X'_j >_j X'_{j+1}$ for all $j$) with multi-release Definition-3.1 edges $P_u \subseteq U \cup \bigcup_{v \in S} X_v$ and universal-$m$ `MinCardTrim(S, K, τ)`.

## Next Steps
1. Combine universal-$m$ intact-block reallocations (including cyclic upper-half shift $X'$) + full Definition-3.1 disjoint-pool PI rules + `MinCardTrim(S, K, uY)` to close Envy-Free $|U|=1$ (`|C_g| \in \{2,3,4\}`) for all $m \in \mathbb{N}$ with a small explicit rule table.
2. Run the same universal-$m$ symbolic block verifier on the surviving Non-Envy-Free topologies (`|E_X| >= 1`) to verify that `out_E(vip) > 0 ∨ out_g(vip) > 0` always advances `vip` (or Pareto-improves) and prove by contradiction across $S_4$ maxima $X^{(0)}, X^{(1)}, X^{(2)}, X^{(3)}$ that $\mathcal{E}_{\text{comp}}(v) \neq \emptyset$.
3. Once the paper universal-$m$ proof is 100% gap-free, formalize `NonDegenerate.lean`, `ChampionGraph.lean`, `AlmostFullFourAgents.lean` (BCFF $|U| \le 1$), and `FourAgentsComplete.lean`.

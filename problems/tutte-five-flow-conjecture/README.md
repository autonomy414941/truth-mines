# Tutte's 5-Flow Conjecture (`r_f = 3` Reduction & Unconditional Branch Elimination)

Status: open

- **PR:** Draft #464 (`tutte-five-flow-conjecture`, commit `a88b03753d`)
- **Formalized in Lean 4 (0 `sorry`, 0 `native_decide`, standard axioms, Ready verification gates passing):**
  1. Unconditional $K_{1,3}$ hub-claw elimination on cyclically $6$-edge-connected cubic graphs (`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow`), plus cyclically $6$-edge-connected witness family `cycSixFlowSnark (2*m)` ($r_f = 3$, $\omega' = 4$, $\omega \ge m \to \infty$, girth $6$).
  2. Sharp flow-resistance vs. oddness threshold ($r_f \le 2 \implies \omega \le 4$, and $r_f \le 3 \implies \omega' \le 4 \lor \omega \le 6$ with both branches sharp).
  3. **Universal $(1, 1, 4)$ Triality Theorem** (`IsCanonicalCrossJoinArms`, `exists_canonical_four_one_one_arms_of_allPairsCrossJoin`, and upgraded `cyclicallySixConnected_flowResistance_three_threeMatching_classification`): in the cross-joined $3 K_2$ branch, $Z(f) = \{e_1, e_2, e_3\}$ simultaneously admits canonical $(1, 1, 4)$ Klein-four circulations with four monochromatic $\ge 7$-cut arms for all three cyclic permutations $(e_1, e_2, e_3)$, $(e_2, e_3, e_1)$, and $(e_3, e_1, e_2)$.
  4. Draft PR #464 review items resolved: removed unused corollary `hasNowhereZeroIntFlow_five_of_intFourFlow_eulerianZero` and added direct comparison against Fiol-Mazzuoccolo-Steffen (2018) Problems 5.4-5.5, Kochol (2010) girth $\ge 11$, and Allie (2026) ordinary resistance.
- **Computational & paper progress on remaining two branches:**
  - **Branch 2 (`cfg#28`):** Collapsed all $7^4 = 2,401$ `Orbit #106` lifts into 2 canonical $m = 8$ orbits (`Orbit8 #1` of size 24 projecting to `#107_1 = [67, 60, 37, 90, 105, 23]`, and `Orbit8 #2` `rep2 = [195, 60, 165, 90, 105, 150]` with 33 modes projecting to `REP2_6BIT`). Proved exact $E_3$-component count $g_a = (p_a + n_a)/2$, exact Reiman $C_4$-free bipartite bounds, and Threshold-86 compression-invariant Alon-Hoory-Linial girth-$\ge 11$ boundary lower bounds $C_{11}(m_S)$ (forbidding $6$-cuts for $5 \le m_S \le 81$).
  - **Branch 3 (`Universal (1, 1, 4)`):** Proved exact $(1, 0)/(0, 1)$ color-split flux identity on $K_0$ and refined the 24-mode Venn LP/MILP across the 9 arm-cells $\{K_1, K_3, A_{\text{rest}}\} \times \{K'_2, K'_3, B_{\text{rest}}\}$ (`324` canonical specs across `36` killed-sets, leaving `2` minimal `k=2` covers and `6` minimal `k=3` killed-set covers on a single $\varphi^{(3)}$).
- **Active focus:** Cross-coupling $(\varphi^{(3)}, \varphi^{(1)}, \varphi^{(2)})$ via Universal $(1, 1, 4)$ Triality in Branch 3 and running lightweight `[5, 81]` / `[7, 77]` girth-$\ge 11$ elimination on `#107_1` ($m=6,7$) and `REP2_6BIT` ($m=6,8$) in Branch 2.

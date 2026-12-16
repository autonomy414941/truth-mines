Status: open

# Tutte's 5-Flow Conjecture (`r_f = 3` Reduction & Unconditional Branch Elimination)

- **PR:** Draft #464 (`tutte-five-flow-conjecture`, commit `ad3ba2fcdc`)
- **Formalized in Lean 4 (0 `sorry`, standard axioms):**
  1. Unconditional elimination of the $K_{1,3}$ hub-claw branch on cyclically $6$-edge-connected cubic graphs (`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow`), plus cyclically $6$-edge-connected witness family `cycSixFlowSnark (2*m)` ($r_f = 3$, $\omega' = 4$, $\omega \ge m \to \infty$).
  2. Sharp flow-resistance vs. oddness threshold ($r_f \le 2 \implies \omega \le 4$, and $r_f \le 3 \implies \omega' \le 4 \lor \omega \le 6$ with both branches sharp).
  3. Reduction of remaining $r_f = 3$ cyclically $6$-edge-connected counterexamples to Branch 2 ($6$-disjoint-arm $3 K_2$) and Branch 3 (canonical $(1, 1, 4)$ cross-joined $3 K_2$).
- **Latest paper + computational advances:**
  - **Branch 2 (`cfg#28`, zero direct $E_3$-edges):** Proved Threshold-8 dipole compression (preserving all $\text{girth} \ge 6$ bipartite-forest and $z=1$ cuts for arbitrary $|V|$). Eliminated 9 of 10 remaining `Orbit #107` combinations completely and 728 of 729 modes on the 10th (`[67, 60, 37, 90, 105, 23]`, leaving only the all-$c_{3,8}$ mode with zero cross-region $E_3$-edges); reduced `Orbit #106` single-bit lifts to 7 exact-4 survivors per uncovered mode and pair `(0,1)` to `17/49`.
  - **Branch 3 (`canonical (1, 1, 4)`):** Proved the Universal $(1, 1, 4)$ Triality Theorem on paper (every zero edge $e_1, e_2, e_3$ admits a canonical $(1, 1, 4)$ Klein-four lift $\varphi^{(1)}, \varphi^{(2)}, \varphi^{(3)}$ in both 1-swap and 3-join subcases, ruling out same-edge $(1,1,4)$ cross-joins by minimal-zero separation) and classified all 52 single-mode / 324 split-$(K_0, C_{\text{extra}})$ Bondy-Jaeger cut specs.
- **Next steps:** Finish the single remaining mode of `Orbit #107` + `Orbit #106` pairwise sweep, close the 3-way coupled $(\varphi^{(3)}, \varphi^{(1)}, \varphi^{(2)})$ Venn contradiction (including $w_3 = w_3'$ vs $w_3 \neq w_3'$), and apply Draft review cleanups (`BalancedZeroDoubleAugmentation.lean` unused corollary removal and `README.md` Fiol-Mazzuoccolo-Steffen comparison).

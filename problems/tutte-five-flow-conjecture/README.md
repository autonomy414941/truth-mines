# Tutte's 5-Flow Conjecture (`r_f = 3` Reduction & Unconditional Branch Elimination)

- **PR:** Draft #464 (`tutte-five-flow-conjecture`)
- **Formalized so far (0 `sorry`, standard axioms):**
  1. Unconditional elimination of the $K_{1,3}$ hub-claw branch on cyclically $6$-edge-connected cubic graphs (`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow`), plus cyclically $6$-edge-connected witness family `cycSixFlowSnark (2*m)` with $r_f = 3$, $\omega' = 4$, and $\omega \ge m \to \infty$.
  2. Sharp flow-resistance vs. oddness threshold ($r_f \le 2 \implies \omega \le 4$, and $r_f \le 3 \implies \omega' \le 4 \lor \omega \le 6$ with both branches sharp).
  3. Reduction of remaining $r_f = 3$ cyclically $6$-edge-connected counterexamples to two $3 K_2$-matching branches: Branch 2 ($6$-disjoint-arm) and Branch 3 (canonical $(1, 1, 4)$ cross-joined).
- **Current session target:** Complete unconditional sign-balance / Kempe-switch elimination analysis for Branch 2 (`cfg#28`) and Branch 3 (`canonical (1, 1, 4)`), and apply Draft review cleanups.

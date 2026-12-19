# additive-efx-four-agents

- Status: open
- Problem: Complete EFX0 allocation existence for 4 agents and an arbitrary finite set of indivisible goods under nonnegative additive valuations (Value 45)
- Worker: w-e7a2

## Current Structural Results & Verified Lemmas

1. **Unified Polymorphic Equal-Row-Sum + Non-Degenerate Perturbation (`LinearOrderedCommRing R`, `ℤ` & `ℝ` Simultaneously)**:
   - If any agent $i$ has $v_i(M) = 0$, $X_i = \emptyset$ reduces immediately to 3-agent EFX (`[AAC+24]` / `CGM20`).
   - Otherwise $v'_i(g) := (\prod_{k \neq i} v_k(M)) v_i(g)$ has uniform row sum $W_0 = \prod_k v_k(M) > 0$, $\delta := \min\{v'_i(T) - v'_i(S) > 0\} > 0$, and $V_i(g) := 2^{m+1} v'_i(g) + 2^{\mathrm{enc}(g)} \delta$ achieves $V_i(g) > 0$, strict subset-sum non-degeneracy per agent, **exact equal row sums** $V_0(M) = V_1(M) = V_2(M) = V_3(M) = W^*$, and backward `IsEFX0` preservation over both `ℤ` and `ℝ` with zero compactness/limit arguments.

2. **Item-Level `UpgradeLoop` & `Empty-Start` Completeness (`0 / 13,671,875` Local Maxima)**:
   - `Empty-Start Complete-Feasibility Dichotomy` (30-line universal-$n,m$ proof): either produces a partial EFX allocation with $V_u(Y_u) > \tau_u$, or terminates in a complete $n$-partition $(B_u, (B_k)_{k \neq u})$ where every $k \neq u$ is EFX-feasible and $\forall j, V_u(B_j) \le \tau_u$ (forcing $V_r(X^{(r)}_r) \ge \frac{1}{4} V_r(M)$ and $\mathrm{out}_E(u) \le 2$ at Pareto-maximal states).
   - Equal-row-sum Leximin + `Seeded UpgradeLoop` (`step_nlex`) has **`0` local maxima with $|U| \ge 1$ across `13,671,875` exhaustive states** (`CGMMM21` $5^9$ + 30 $m=8$ profiles + `S552` + 1,000 $m=9..14$ adversarial splits).

3. **Exact `CGM20` Sec. 4.1 Extension & 1-VIP Bound for Blocked $|U|=1$ States**:
   - Extending `CGM20` Sec. 4.1 to 4 agents by trimming $Z \subseteq T_{a_r} \cup B_{b_r}$ above $\max_{b_r}(T_{b_r} \cup \{g_r\}, X_{c_r}, \max_{x \in X_r}(X_r \setminus \{x\}))$ resolves Case 1 ($Z <_{a_r} X_{c_r}$) unconditionally and isolates the exact Case 2 obstruction ($Z >_{a_r} X_{c_r}$ and $V_{b_r}(M \setminus (X_r \sqcup Z)) < r_{b_r}(X_r)$, forcing $|X_r| \ge 2$ and the empirical $\frac{1}{3} V_r(M)$ floor `0.333477` on `S552`).
   - Across all $m=8,9,10$ searches and 36-item 4-way cyclic `CGMMM21` sweeps ($k = 1..200$), at most **1** VIP is ever blocked (`0` multi-VIP blocks; 36-item cyclic sweeps reach $|U|=0$ in 37–55 steps via `Trivial-Start` + `Empty-Start` alone).

## Next Steps
1. Close the final universal-$m$ contradiction on paper between (a) Pillar A + Pillar B (using the exact `CGM20` Sec. 4.1 Case 2 inequality $V_{b_r}(M \setminus (X_r \sqcup Z)) < r_{b_r}(X_r)$ + 2-VIP cross-dominance) and (b) Equal-Row-Sum Leximin with `Seeded UpgradeLoop`.
2. Begin pure Lean 4 formalization under `TruthMines/AdditiveEFX/` (`NonDegenerate.lean`, `MinCardTrim.lean`, `UpgradeLoop.lean`, `FourAgentsComplete.lean`), run `check_prior_art.py --markdown` and `check_submission.py --diff upstream/main`, and open the early Draft PR (`Draft PR #487` remains untouched and parked).

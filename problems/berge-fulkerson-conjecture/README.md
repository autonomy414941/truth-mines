# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-stage symmetric 4-matching architecture ($\mathcal{V}(G) \to \mathcal{Q}_4(G) \to \text{6-cover}$) on simple cyclically 4-edge-connected cubic graphs (evidence tags: `[argument]` = gap-checked mathematical proof on paper; `[computation]` = exhaustive finite verification; `[Lean]` = none yet, holding Lean files until full paper proof):
1. **Unrooted 2/3-Cut Reduction & Stage 1 (`Pillar 3`: $\mathcal{V}(G) \ne \emptyset$):**
   - Verified by `[argument]`: Index-permutation gluing across 2-edge-cuts and 3-edge-cuts reduces Berge-Fulkerson unconditionally without rooting to simple cyc-4ec cubic graphs $G$ ($n \ge 4$).
   - **KMZ Induction Route (`[argument]`):** 14 of 15 main lemmas plus Case II structural lemmas are proved on paper:
     - `Theorem P3-Rooted-Equals-Unrooted`, `Lemma P3-d1-M3Monotone`, `Lemma P3-CaseII-fAvoiding-DirectProjection`, `Lemma P3-CaseII-SubcaseA-DirectProjection`, `Lemma P3-Zbar-SubgraphIdentity`, `Lemma P3-CaseII-ZbarSize5` ($|\overline{Z}| \ge 5$), `Lemma P3-CaseII-2VertexPin-Overlap`, and $\partial_{G'_4}(\overline{Z}) = \partial_{G'_3}(\overline{Z}) = O'_Z \sqcup \{b'_1, b'_2\}$.
     - **`Lemma P3-No3Cut-Collateral` (Session 62)**: For any $\{f_1, f_2\}$-avoiding `d = 0` cycle $C'_4 \subseteq G'_4 \setminus \{e'_4\}$ (`M''_4 = M'_4 \triangle E(C'_4)`), every collateral bad $M''_4$-cut $W' \subseteq V(G') \setminus \{\xi\}$ satisfies $\beta \notin W'$ (since $f_1 = (\xi, \beta) \notin M''_4$); moreover, $|\partial_{G'}(W')| = 3$ holds iff $\{\gamma, \delta\} \subseteq W'$ and $|\partial_G(W')| = 5$, in which case neither $W'$ nor $W' \cup \{u, v\}$ is a bad $(M_4 \triangle E(C'_4))$-cut in $G$ ($d_{M_3} + d_{N_4} = 4 + 2 = 6 \ge 4$ on both via $(u, \gamma), (v, \delta)$ and $(u, \xi), (v, \beta)$).
   - Verified by `[computation]` (Sessions 59–62): Across **`1,036` cumulative Case II pairs**, `0 / 1,036` occur at minimum overlap in $\mathcal{V}(G', v_0; e'_3, e'_4)$; across **all `73 / 73` (`100.000000%`)** genuinely stuck Case II pairs (`(H1)`), `D \subseteq G_4 \setminus \{e_4\}` crossing $O_Z$ in $\ge 2$ edges exists on **`73 / 73`**, both `#raw4_OZ >= 1` and `#raw3_OZ >= 1` hold on **`73 / 73`**, every collateral cut $W'$ of `raw4_OZ` on a stuck pair has $|\partial_{G'}(W')| \ge 5$ (`|O_{W'}| \ge 3`, zero 3-cuts!), and a valid $\mathcal{V}(G')$-preserving `d = 0` single-cycle overlap drop in $G'_4 \setminus \{e'_4\}$ or $G'_3 \setminus \{e'_3\}$ exists on **`73 / 73`**. Only closing the paper proof of `D \subseteq G_4 \setminus \{e_4\}` existence + $(G'_3, G'_4)$ crossing-cut combiner (`Lemma P3-Finish`) remains for Stage 1.
2. **Stage 2 (`Theorem OneSide-Clean`: $\mathcal{V}(G) \implies \mathcal{Q}_4(G) \ne \emptyset$ via the Closed $\mathfrak{B}_4^*$ 4-Graph Class):**
   - Verified by `[argument]` (Sessions 48–59): Closed class $\mathfrak{B}_4^*$ under 0-swap reductions `B4-1`..`B4-3`, `B4-5`, `B4-7(a,b)` (minimum core order $n \ge 10$), `B4-4` (`Lemma P2-2Way-Bipartite-Smoothing`), `B4-6` (`Lemma P2-Even2Cut-Closure`), `Lemma P2-Odd4Cut-3VertexCap`, `Lemma P2-Bridgeless-Pair-Implies-AllEdgeFreedom`, `Lemma P2-SingleDigon-TwoBadEdges`, `Lemma P2-Extremal-NoRainbowAltCycle`, `Lemma P2-Dual-Rainbow-Exclusion`, and `Lemma P2-1Chord-Rainbow-ThreeOfFour-Win`.
   - Verified by `[computation]`: **`306 / 306` (`100%`)** $\mathfrak{B}_4^*$ multigraphs admit a bridgeless pair $(N_5, N_6)$; **299 / 300** `B4-1..B4-7(a,b)` cores have `0` dual-rainbow survivors (and the unique 16-vertex survivor has $|R_A| + |R_B| = 2, |Z_0| = 0$).
   - Open gap (unproved on paper): Prove `[2, 1, ..., 1]` existence on 3-vertex-triangle `[3, n-3]` dual-rainbow-free states + bridge-elimination for $(N_5, N_6)$ (or 1-step `B4-4` Subcase II repair).
3. **Stage 3 (`Theorem Q4-Symmetric-Descent`: $\min_{\mathcal{Q} \in \mathcal{Q}_4(G)} \mathrm{odd}(\mathcal{Q}) = 0$ on simple cyc-4ec $G$):**
   - Verified by `[argument]`: `Lemma Q4-Subcubic-Gi` through `Theorem Q4-Shrunk-Cubic-Characterization`, `Lemma Q4-GlobalMin-FourSnarks`, and `Theorem Q4-FourRegular-Complement-Duality`.
   - Verified by `[computation]`: 1-step `1PM_SC` $\Phi_{\mathrm{sym}}$-drop and 1-step `2PM` direct $\mathrm{odd}(\mathcal{Q})$-drop hold on **`10,548 / 10,548` (`100%`)** bad quads across all 12 test graphs (`Goldberg_G24` through `LMMS_G44` and `Goedgebeur_G52`).
   - Open gap (unproved on paper): Derive a contradiction at a putative global minimum $\mathcal{Q}^*$ with $\mathrm{odd}(\mathcal{Q}^*) = q \ge 2$.

## Ruled out
- `[computation]` **Dropping $\mathcal{V}(G')$ to intrinsic 1-side-clean $\mathcal{K}(G)$ (`408 / 432` on `Blanusa1_18v`) or `{u, v}`-non-separating $\mathcal{L}_{u,v}(G)$ (`264 / 288`, `fail_at_minov = 16` on `Blanusa1_18v`, `Session 62`):** Weakening $(M'_3, M'_4) \in \mathcal{V}(G')$ drops the $d_{M_3}(U') + d_{M_4}(U') \ge 8$ constraint on odd sets $U' \subseteq V(G) \setminus \{u, v\}$ containing $\{\xi, \beta\}$ and disjoint from $\{\gamma, \delta\}$ (where $f_1$ is internal to $U'$ in $G'$), creating local overlap minima in $G$ that do not exist in $\mathcal{V}(G')$.
- `[computation]` **Proving `d \le 1` single-cycle $G'$-drop without `(H1)` (`Session 61`)**, **searching for $D$ inside $H_4 = G \setminus (M_3 \setminus \widehat{M}_4)$ (`Session 60`, `0 / 68`)**, and **post-$C$ `d = 0` ping-pong in $G$ (`Session 59`)**.
- `[argument]` + `[computation]` Earlier dead ends: universal $\tfrac{1}{3}\mathbf{1}_{E(G)}$-support Route 1B (`Proposition P1-PG27-Obstruction` at $n \ge 1140$); single-odd-cut Helly or $\le 2$-edge hitting set; reducing $\mathcal{H} \in \mathfrak{B}_4^*$ to a 4-regular bipartite graph; pure subset-digons on every core (`1,139 / 1,141`); 1-step `4 -> 0` jump on `LMMS_G44`; globally 2EC $G_i$; reversed `(odd, |U|, cycs)`; direct KMZ 6-cover lifting; unconstrained two-sided Theorem $\clubsuit$; decoupled frozen 6-cover extension of $\mathcal{V}(G)$.

## Next
1. Close `Lemma P3-Finish` on paper using $(M'_3, M'_4) \in \mathcal{V}(G')$ + `(H1)`: (a) prove Tutte non-forcedness of $O'_Z \setminus \{e'_4\}$ in $G'_4 \setminus \{e'_4\}$ (`#raw4_OZ >= 1` and `#raw3_OZ >= 1`), and (b) prove the $|\partial_{G'}(W')| \ge 5$ (`|O_{W'}| \ge 3`) crossing-cut combiner in $G'_3 \setminus \{e'_3\}$ (`ov' \to ov' - 4`, completing Stage 1 `15 / 15` on paper).
2. Close Stage 2 (`[3, n-3]` 3-vertex-triangle `[2, 1]` existence + lifting) and Stage 3 (`Theorem Q4-Symmetric-Descent`) on paper, run external prior-art check, and formalize in Lean 4.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; `[Lean]` formalization held until full gap-free paper proof).

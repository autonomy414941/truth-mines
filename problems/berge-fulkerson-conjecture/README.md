# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-stage symmetric 4-matching architecture ($\mathcal{V}(G) \to \mathcal{Q}_4(G) \to \text{6-cover}$) on simple cyclically 4-edge-connected cubic graphs (evidence tags: `[argument]` = gap-checked mathematical proof on paper; `[computation]` = exhaustive finite verification; `[Lean]` = none yet, holding Lean files until full paper proof):
1. **Unrooted 2/3-Cut Reduction & Stage 1 (`Pillar 3`: $\mathcal{V}(G) \ne \emptyset$):**
   - Verified by `[argument]`: Index-permutation gluing across 2-edge-cuts and 3-edge-cuts reduces Berge-Fulkerson unconditionally without rooting to simple cyc-4ec cubic graphs $G$ ($n \ge 4$).
   - **KMZ Induction Route:** 14 of 15 main lemmas plus Session 59 Case II sub-lemmas (`Lemma P3-Zbar-SubgraphIdentity`, `Lemma P3-CaseII-ZbarSize5` proving $|\overline{Z}| \ge 5$ and $\ge 5$ distinct boundary vertices in $\overline{Z}$, and `Lemma P3-CaseII-2VertexPin-Overlap` proving $|V(P_{\mathrm{in}})| = 2 \implies E(P_{\mathrm{in}}) \subseteq M'_3 \cap M'_4$) are proved on paper.
   - Verified by `[computation]` (Session 59): Across **all `488 / 488` (`100.000000%`)** Case II $(M'_3, M'_4)$ pairs (`Blanusa2_18v: 32`, `Goldberg_G24: 204`, `Dot3_Petersen_26v: 252`), a raw $e'_4$-avoiding `d = 0` overlap-dropping cycle $C'_4 \subseteq G'_4 \setminus \{e'_4\}$ exists on **`488 / 488`**, and a $\mathcal{V}(G')$-preserving `d = 0` single-cycle overlap drop in $G'_4 \setminus \{e'_4\}$ or $G'_3 \setminus \{e'_3\}$ exists on **`488 / 488`** (`0` Case II occurrences at minimum overlap in $\mathcal{V}(G')$; whenever $C'_4$ creates a collateral cut $W'$ containing root edge $e'_3 = e'_4$, $\{c_1, c_2\} = E(C'_4) \cap \partial_{G'}(W') \subseteq E(G'_3)$ bridges $W'$ in $G'_3$ to drop overlap directly into $\mathcal{V}(G')$). Only the general paper proof of this $(G'_3, G'_4)$ crossing-cut dichotomy (`Lemma P3-Finish`) remains.
2. **Stage 2 (`Theorem OneSide-Clean`: $\mathcal{V}(G) \implies \mathcal{Q}_4(G) \ne \emptyset$ via the Closed $\mathfrak{B}_4^*$ 4-Graph Class):**
   - Verified by `[argument]` (Sessions 48–59):
     - Closed class $\mathfrak{B}_4^*$ (loopless 4-regular 4-graphs with bipartite $C_{\mathrm{odd}}(\mathcal{H}) = \{e : \mathrm{mult}_{\mathcal{H}}(e) \in \{1, 3\}\}$), closed under 0-swap reductions `B4-1` (mult 4), `B4-2` (same-side midpoint), `B4-3` (100% mult 3), `B4-5` (adjacent midpoints), `B4-7(a,b)` (0-swap Bowtie & Doubled-Tip 3-vertex triangle contractions, eliminating all $n = 6$ and $n = 8$ cores), plus `B4-4` (`Lemma P2-2Way-Bipartite-Smoothing`), `B4-6` (`Lemma P2-Even2Cut-Closure`), and **`Lemma P2-Odd4Cut-3VertexCap` (Session 59: every non-trivial odd 4-edge-cut caps with $+1$ vertex in cases `4A`/`4B` or $+3$ triangle vertices in case `2A+2B` whenever $|U|, |\overline{U}| \ge 5$)**.
     - `Lemma P2-Bridgeless-Pair-Implies-AllEdgeFreedom`, `Lemma P2-SingleDigon-TwoBadEdges`, `Lemma P2-Extremal-NoRainbowAltCycle`, `Lemma P2-Dual-Rainbow-Exclusion`, and `Lemma P2-1Chord-Rainbow-ThreeOfFour-Win`.
   - Verified by `[computation]` (Sessions 57–59):
     - **`306 / 306` (`100.000000%`)** $\mathfrak{B}_4^*$ multigraphs admit a bridgeless pair $(N_5, N_6)$ (`fin = 0, fout = 0` on all edges).
     - Across `300` `B4-1..B4-7(a,b)` cores (`7,519` bad 2-factors, all $n \ge 10$), **299 / 300 cores have `0` dual-rainbow survivors**, and the unique surviving core (`CORE #196`, $n = 16$, `4` symmetric `[3, 13]` states) has $|R_A| + |R_B| = 2$ and $0$ midpoints (already covered by `Lemma P2-SingleDigon-TwoBadEdges` whenever a single digon is used, and dropping `[3, 13] -> [16]` via `[2, 1]` 6-cycles).
   - Open gap (unproved on paper): Prove `[2, 1, ..., 1]` existence on 3-vertex-triangle `[3, n-3]` dual-rainbow-free states + bridge-elimination for $(N_5, N_6)$ (or 1-step `B4-4` Subcase II repair).
3. **Stage 3 (`Theorem Q4-Symmetric-Descent`: $\min_{\mathcal{Q} \in \mathcal{Q}_4(G)} \mathrm{odd}(\mathcal{Q}) = 0$ on simple cyc-4ec $G$):**
   - Verified by `[argument]`: `Lemma Q4-Subcubic-Gi` through `Theorem Q4-Shrunk-Cubic-Characterization`, `Lemma Q4-GlobalMin-FourSnarks`, and `Theorem Q4-FourRegular-Complement-Duality`.
   - Verified by `[computation]`: 1-step `1PM_SC` $\Phi_{\mathrm{sym}}$-drop and 1-step `2PM` direct $\mathrm{odd}(\mathcal{Q})$-drop hold on **`10,548 / 10,548` (`100.000000000%`)** bad quads across all 12 test graphs (`Goldberg_G24` through `LMMS_G44` and `Goedgebeur_G52`).
   - Open gap (unproved on paper): Derive a contradiction at a putative global minimum $\mathcal{Q}^*$ with $\mathrm{odd}(\mathcal{Q}^*) = q \ge 2$.

## Ruled out
- `[computation]` **Post-$C$ `d = 0` Ping-Pong in $G$ for Case II (`Session 59`):** Fails on `12/48` `Blanusa2_18v`, `24/204` `Goldberg_G24`, and `20/320` `Dot3_Petersen_26v` because flipping $C$ destroys $E(P_{\mathrm{in}}) \cap M'_3 \cap M'_4$; the overlap-dropping reroute must be executed in $G'$ before flipping $C$ (`488 / 488` = `100%`).
- `[argument]` + `[computation]` Earlier dead ends: universal $\tfrac{1}{3}\mathbf{1}_{E(G)}$-support Route 1B (`Proposition P1-PG27-Obstruction` at $n \ge 1140$); single-odd-cut Helly or $\le 2$-edge hitting set; reducing $\mathcal{H} \in \mathfrak{B}_4^*$ to a 4-regular bipartite graph; pure subset-digons on every core (`1,139 / 1,141`); 1-step `4 -> 0` jump on `LMMS_G44`; globally 2EC $G_i$; reversed `(odd, |U|, cycs)`; direct KMZ 6-cover lifting; unconstrained two-sided Theorem $\clubsuit$; decoupled frozen 6-cover extension of $\mathcal{V}(G)$.

## Next
1. Complete the paper proof of `Lemma P3-Finish` (closing Stage 1 `15 / 15` on paper!) via the $(G'_3, G'_4)$ crossing-cut construction between $\overline{Z}$ and $W'$.
2. Close Stage 2 (`[3, n-3]` 3-vertex-triangle `[2, 1]` existence + lifting) and Stage 3 (`Theorem Q4-Symmetric-Descent`) on paper, run external prior-art check, and formalize in Lean 4.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; `[Lean]` formalization held until full gap-free paper proof).

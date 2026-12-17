# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-stage symmetric 4-matching architecture ($\mathcal{V}(G) \to \mathcal{Q}_4(G) \to \text{6-cover}$) on simple cyclically 4-edge-connected cubic graphs (evidence tags: `[argument]` = gap-checked mathematical proof on paper; `[computation]` = exhaustive finite verification; `[Lean]` = none yet, holding Lean files until full paper proof):
1. **Unrooted 2/3-Cut Reduction & Stage 1 (`Pillar 3`: $\mathcal{V}(G) \ne \emptyset$):**
   - Verified by `[argument]`: Index-permutation gluing across 2-edge-cuts and 3-edge-cuts reduces Berge-Fulkerson unconditionally without rooting to simple cyc-4ec cubic graphs $G$ ($n \ge 4$).
   - **KMZ Induction Route:** 14 of 15 lemmas (`Lemma P3-KMZ-Bridgeless` through `Lemma P3-Gprime-M3Monotone`, `Lemma P3-Zbar-SubgraphIdentity`, and `Lemma P1-Edmonds-HalfComplement`) are proved on paper (`13,636 / 13,636` `(f, way)` and `680 / 680` Case II verified by `[computation]`); only Case II rerouting (`Lemma P3-Finish`) remains.
2. **Stage 2 (`Theorem OneSide-Clean`: $\mathcal{V}(G) \implies \mathcal{Q}_4(G) \ne \emptyset$ via the Closed $\mathfrak{B}_4^*$ 4-Graph Class):**
   - Verified by `[argument]` (Sessions 48–58):
     - Closed class $\mathfrak{B}_4^*$ (loopless 4-regular 4-graphs with bipartite $C_{\mathrm{odd}}(\mathcal{H}) = \{e : \mathrm{mult}_{\mathcal{H}}(e) \in \{1, 3\}\}$), closed under 0-swap reductions `B4-1` (mult 4), `B4-2` (same-side midpoint), `B4-3` (100% mult 3), `B4-5` (adjacent midpoints), **`B4-7(a,b)` (Session 58: 0-swap Bowtie & Doubled-Tip 3-vertex triangle $\{u_1, u_2, y\} \to v^*$ contractions, eliminating all $n = 6$ and $n = 8$ cores and raising minimum non-trivial core order to $n = 10$)**, plus `B4-4` (`Lemma P2-2Way-Bipartite-Smoothing`) and `B4-6` (`Lemma P2-Even2Cut-Closure`).
     - **`Lemma P2-Bridgeless-Pair-Implies-AllEdgeFreedom` (Session 58):** By Petersen/Schönberger ($\tfrac{1}{3}\mathbf{1}_{E(G_k)} \in \mathcal{P}_{\mathrm{PM}}(G_k)$), whenever $\mathcal{H} \in \mathfrak{B}_4^*$ admits disjoint 1-factors $(N_5, N_6)$ such that both $\mathcal{H} \setminus N_5$ and $\mathcal{H} \setminus N_6$ are bridgeless (proved in 2 lines for Kőnig's base case $\mathcal{H} = M_1 \sqcup M_2 \sqcup M_3 \sqcup M_4$), **every edge $e^* \in E(\mathcal{H})$ and every $\sigma \in \{0, 1\}$** admits an even 2-factor $Y'$ with $\mathbf{1}_{e^* \in Y'} = \sigma$ (making `B4-4` and `B4-6` lift in 0 swaps).
     - **`Lemma P2-Extremal-NoRainbowAltCycle`, `Lemma P2-Dual-Rainbow-Exclusion`, `Lemma P2-1Chord-Rainbow-ThreeOfFour-Win`, `Lemma P2-Odd4Cut-Mod8-Parity` & `Lemma P2-TwoAttachment-Closure` (Sessions 57–58):** Modulo-8 parity on odd 4-cuts (`4A`/`4B` vs `2A+2B`), $\mathfrak{B}_4^*$-closure of 2-attachment odd-cycle capping $\widehat{\mathcal{H}}_O$, dual $(Y^*, \overline{Y}^*)$ rainbow exclusion at any minimum $Y^*$ with $\mathrm{odd}(Y^*) = q^* \ge 2$, and 3-of-4 orientation parity win for `[2, 1, ..., 1]` cycles.
   - Verified by `[computation]` (Sessions 57–58):
     - **Bridgeless-Pair & ALL-Edge-Freedom:** **`306 / 306` (`100.000000%`)** $\mathfrak{B}_4^*$ multigraphs (including `Rizzi_raw`, `ed12`, `N14_K0_3ec`, `10v_Sample_Fail`, and `300` random graphs) admit a bridgeless pair $(N_5, N_6)$ and satisfy `fin = 0, fout = 0` on **all** edges (`1,262 / 1,262` on $(A, B)$-edges).
     - **Core Elimination:** Across `300` `B4-1..B4-6` cores (`3,708` bad 2-factors) and `300` `B4-1..B4-7(a,b)` cores (`7,519` bad 2-factors, all $n \ge 10$), Dual Rainbow Exclusion eliminates **`99.89%`–`99.95%` (`7,515 / 7,519`)**, and `[2, 1, ..., 1]` (`Lemma P2-1Chord-Rainbow-ThreeOfFour-Win`) eliminates **`100.000000%` (`0` exceptions)**!
   - Open gap (unproved on paper): Prove existence of a winning `[2, 1, ..., 1]` cycle on the remaining symmetric dual-rainbow-free `[3, n-3]` configurations on $n \ge 10$ cores, and close bridge-elimination for $(N_5, N_6)$ (or 1-step `B4-4` Subcase II repair).
3. **Stage 3 (`Theorem Q4-Symmetric-Descent`: $\min_{\mathcal{Q} \in \mathcal{Q}_4(G)} \mathrm{odd}(\mathcal{Q}) = 0$ on simple cyc-4ec $G$):**
   - Verified by `[argument]`: `Lemma Q4-Subcubic-Gi` through `Theorem Q4-Shrunk-Cubic-Characterization`, `Lemma Q4-GlobalMin-FourSnarks`, and `Theorem Q4-FourRegular-Complement-Duality`.
   - Verified by `[computation]`: 1-step `1PM_SC` $\Phi_{\mathrm{sym}}$-drop and 1-step `2PM` direct $\mathrm{odd}(\mathcal{Q})$-drop hold on **`10,548 / 10,548` (`100.000000000%`)** bad quads across all 12 test graphs (`Goldberg_G24` through `LMMS_G44` and `Goedgebeur_G52`).
   - Open gap (unproved on paper): Derive a contradiction at a putative global minimum $\mathcal{Q}^*$ with $\mathrm{odd}(\mathcal{Q}^*) = q \ge 2$.

## Ruled out
- `[argument]` + `[computation]` Universal $\tfrac{1}{3}\mathbf{1}_{E(G)}$-support Route 1B for large $n$ (`Proposition P1-PG27-Obstruction`: 20-vertex internally cyc-4ec $C_5$ 4-cycle plug-in gadget + 57 lines of $\mathrm{PG}(2, 7)$ gives a simple cyc-4ec cubic graph at $n \ge 1140$ with a $\tfrac{1}{3}$-decomposition containing zero $\mathcal{V}(G)$-pairs).
- `[argument]` + `[computation]` Earlier dead ends: single-odd-cut Helly or $\le 2$-edge hitting set in Route 1B; reducing $\mathcal{H} \in \mathfrak{B}_4^*$ to a 4-regular bipartite graph; pure subset-digons on every core (`1,139 / 1,141`); 1-step `4 -> 0` jump on `LMMS_G44`; globally 2EC $G_i$; reversed `(odd, |U|, cycs)`; direct KMZ 6-cover lifting; unconstrained two-sided Theorem $\clubsuit$; decoupled frozen 6-cover extension of $\mathcal{V}(G)$.

## Next
1. Inspect the 4 remaining dual-rainbow-free symmetric `(2, 2)` states on $n = 16$ `B4-1..B4-7(a,b)` cores to complete the paper proof of `[2, 1, ..., 1]` existence + Stage 2 lifting.
2. Close Stage 1 (`Lemma P3-Finish` in KMZ induction) and Stage 3 (`Theorem Q4-Symmetric-Descent`) on paper, run external prior-art check, and formalize in Lean 4.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; `[Lean]` formalization held until full gap-free paper proof).

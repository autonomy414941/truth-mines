# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-stage symmetric 4-matching architecture ($\mathcal{V}(G) \to \mathcal{Q}_4(G) \to \text{6-cover}$) on simple cyclically 4-edge-connected cubic graphs (evidence tags: `[argument]` = gap-checked mathematical proof on paper; `[computation]` = exhaustive finite verification; `[Lean]` = none yet, holding Lean files until full paper proof):
1. **Unrooted 2/3-Cut Reduction & Stage 1 (`Pillar 3`: $\mathcal{V}(G) \ne \emptyset$):**
   - Verified by `[argument]`: Index-permutation gluing across 2-edge-cuts and 3-edge-cuts reduces Berge-Fulkerson unconditionally without rooting to simple cyc-4ec cubic graphs $G$ ($n \ge 4$).
     - **Route 1A (KMZ Induction):** 14 of 15 lemmas (`Lemma P3-KMZ-Bridgeless` through `Lemma P3-Gprime-M3Monotone` and `Lemma P3-Zbar-SubgraphIdentity`) are proved on paper (`13,636 / 13,636` `(f, way)` verified by `[computation]`); only Case II rerouting (`Lemma P3-Finish`) remains.
     - **Route 1B (Edmonds Polytope Half-Complement Identity, Session 56):** Proved `Lemma P1-Edmonds-HalfComplement` & `Lemma P1-FiveThirds-Slack`: on simple cyc-4ec $G$, every non-trivial odd set $U$ ($3 \le |U| \le n - 3$) has $|\partial_G(U)| \ge 5$, and $(M_3, M_4) \in \mathcal{V}(G) \iff \tfrac{1}{4}(2\mathbf{1}_{E(G)} - \mathbf{1}_{M_3} - \mathbf{1}_{M_4}) \in \mathcal{P}_{\mathrm{PM}}(G) \iff d_{M_3}(U) + d_{M_4}(U) \ge 4$ for all non-trivial odd $U$ (where $d_M(U) = |\partial_G(U)| - |\partial_G(U) \cap M| \in 2\mathbb{Z}_{\ge 0}$).
   - Verified by `[computation]` (Session 56): Across **`1,500+` maximal non-$\mathcal{V}(G)$ cliques (`0` exceptions)** — exhaustive Bron-Kerbosch on all 8 graphs up to $n = 24$ (`Goldberg_G24` `500/500`, `G14dotP10_#1` `60/60`) plus `373` cliques (up to size `104`) on 44v `LMMS_G44` and `400` cliques (up to size `247`) on 52v `Goedgebeur_G52` — **every convex decomposition of $\tfrac{1}{3}\mathbf{1}_{E(G)} \in \mathcal{P}_{\mathrm{PM}}(G)$ contains a pair $(M^{(a)}, M^{(b)}) \in \mathcal{V}(G)$ in its support** (`bad_1/3_decomp = 0`).
2. **Stage 2 (`Theorem OneSide-Clean`: $\mathcal{V}(G) \implies \mathcal{Q}_4(G) \ne \emptyset$ via the Closed $\mathfrak{B}_4^*$ 4-Graph Class):**
   - Verified by `[argument]` (Sessions 48–56):
     - `Lemma P1-Edmonds-Interior`, `Lemma P2-Q4-Equivalence`, `Lemma P2-ClosedR-Even`, `Lemma P2-4Graph-Equivalence`, `Lemma P2-SameSide-Midpoint-Contraction`, `Lemma P2-2Way-Bipartite-Smoothing` (20-line submodularity proof), `Lemma P2-4Reg-Matching-Cycle-Structure`, `Lemma P2-Digon-Pinch-ParityInverter`, and `Lemma P2-SingleDigon-TwoBadEdges`.
     - **`Lemma P2-EvenMonochromatic-ClosedClass`, `Lemma P2-DoubleMidpoint-Suppression` & `Lemma P2-NoMonochromatic2Cut` (Session 56):** Refining $\mathfrak{B}_4$ to $\mathfrak{B}_4^*$ (loopless 4-regular 4-graphs whose odd-multiplicity subgraph $C_{\mathrm{odd}}(\mathcal{H}) = \{e : \mathrm{mult}_{\mathcal{H}}(e) \in \{1, 3\}\}$ is bipartite) forces every multiplicity-3 edge to cross $(A, B)$ with opposite-side fourth neighbors (so `B4-3` eliminates 100% of multiplicity-3 edges in 0 swaps), guarantees $\mathrm{mult}_{\mathcal{H}}(u, w) = 0$ automatically at every same-side midpoint $z$, suppresses adjacent midpoints $u \stackrel{2}{=} z_1 \stackrel{2}{=} z_2 \stackrel{2}{=} w \mapsto 2(u, w)$ in 0 swaps (`B4-5`), and proves by modulo-4 degree balance on $U \cap A$ vs $U \cap B$ that no monochromatic doubled edge can ever be a 2-edge-cut of $\mathcal{H}$. Every connected `B4-1..B4-5`-irreducible core thus consists of a connected simple bipartite $C = E_1(A_0, B_0)$, matchings $2 R_{A_0}, 2 R_{B_0}$, and isolated $(A_0, B_0)$-midpoints $Z_0$ at pairwise distinct vertices.
   - Verified by `[computation]`: 2 disjoint 1-factors exist on **`3,734 / 3,734`** $\mathfrak{B}_4$ multigraphs + **`8,075 / 8,075`** original instances; 1-step `SC_lex` $(\mathrm{odd}(Y), \mathrm{cycs}(Y))$ descent holds on **`456 / 456` (`100.000000%`)** bad canonical 2-factors; `0 / 554` smoothings have all $\mathcal{H}'$-solutions stuck in Case B anti-parallel.
   - Open gap (unproved on paper): Prove extremal $(Y, \overline{Y})$ descent (or core existence + 1-swap anti-parallel repair) on `B4-1..B4-5`-irreducible $\mathfrak{B}_4^*$ cores.
3. **Stage 3 (`Theorem Q4-Symmetric-Descent`: $\min_{\mathcal{Q} \in \mathcal{Q}_4(G)} \mathrm{odd}(\mathcal{Q}) = 0$ on simple cyc-4ec $G$):**
   - Verified by `[argument]`: `Lemma Q4-Subcubic-Gi`, `Lemma Q4-DoubleFloor-Merge`, `Lemma Q4-Cubic-Cycle-Xor`, `Lemma Q4-DoubleFloor-2EC`, `Lemma Q4-Degree2-Path-Pigeonhole`, `Theorem Q4-Shrunk-Cubic-Characterization`, `Lemma Q4-GlobalMin-FourSnarks`, `Lemma Q4-Spanning-InterCycle-Pigeonhole`, and `Theorem Q4-FourRegular-Complement-Duality`.
   - Verified by `[computation]`: Both 1-step `1PM_SC` $\Phi_{\mathrm{sym}}$-drop and 1-step `2PM` direct $\mathrm{odd}(\mathcal{Q})$-drop hold on **`10,548 / 10,548` (`100.000000000%`)** bad quads across all 12 test graphs (`Goldberg_G24` through `LMMS_G44` and `Goedgebeur_G52`).
   - Open gap (unproved on paper): Derive a contradiction at a putative global minimum $\mathcal{Q}^*$ with $\mathrm{odd}(\mathcal{Q}^*) = q \ge 2$ from `Lemma Q4-GlobalMin-FourSnarks` and `Theorem Q4-FourRegular-Complement-Duality`.

## Ruled out
- `[computation]` Single-odd-cut Helly property (`237 / 492` on `Goldberg_G24`) or $\le 2$-edge hitting set (`372 / 400` on `Goedgebeur_G52`) alone killing every maximal non-$\mathcal{V}(G)$ clique in Route 1B: both edge caps ($\le 1/3$) and odd-cut deficits ($\ge \tfrac{2}{3}|\partial_G(U)|$) participate in the Farkas dual certificate of `bad_1/3_decomp = 0`.
- `[argument]` + `[computation]` Earlier dead ends: reducing general $\mathcal{H} \in \mathfrak{B}_4$ to a 4-regular bipartite graph (`ed12` has $\mathrm{odd}(Y) + \mathrm{odd}(\overline{Y}) = 2$); pure subset-digons on every `B4-1..B4-4` core (`1,139 / 1,141`); 1-step `4 -> 0` jump on `LMMS_G44`; globally 2EC $G_i$; reversed `(odd, |U|, cycs)`; direct KMZ 6-cover lifting; unconstrained two-sided Theorem $\clubsuit$; decoupled frozen 6-cover extension of $\mathcal{V}(G)$.

## Next
1. Close Stage 1 on paper via either `Lemma P3-Finish` (Route 1A) or laminar Farkas duality for $\tfrac{1}{3}\mathbf{1}_{E(G)}$-support in $\mathcal{V}(G)$ (Route 1B).
2. Close Stage 2 (`Theorem B4*-Even2Factor`) and Stage 3 (`Theorem Q4-Symmetric-Descent`) on paper, run external prior-art check, and formalize in Lean 4.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; `[Lean]` formalization held until full gap-free paper proof).

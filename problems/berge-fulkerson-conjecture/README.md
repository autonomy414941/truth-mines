# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-stage symmetric 4-matching architecture ($\mathcal{V}(G) \to \mathcal{Q}_4(G) \to \text{6-cover}$) on simple cyclically 4-edge-connected cubic graphs (evidence tags: `[argument]` = gap-checked mathematical proof on paper; `[computation]` = exhaustive finite verification; `[Lean]` = none yet, holding Lean files until full paper proof):
1. **Unrooted 2/3-Cut Reduction & Stage 1 (`Pillar 3`: $\mathcal{V}(G) \ne \emptyset$):**
   - Verified by `[argument]`: Index-permutation gluing across 2-edge-cuts and 3-edge-cuts reduces Berge-Fulkerson unconditionally without rooting to simple cyc-4ec cubic graphs $G$ ($n \ge 4$).
   - **KMZ Induction Route (`[argument]`):** 14 of 15 main lemmas plus Case II structural lemmas are proved on paper (`Theorem P3-Rooted-Equals-Unrooted`, `Lemma P3-d1-M3Monotone`, `Lemma P3-CaseII-fAvoiding-DirectProjection`, `Lemma P3-CaseII-SubcaseA-DirectProjection`, `Lemma P3-No3Cut-Collateral`, `Lemma P3-Zbar-SubgraphIdentity`, `Lemma P3-CaseII-ZbarSize5`, `Lemma P3-CaseII-2VertexPin-Overlap`, and $\partial_{G'_4}(\overline{Z}) = \partial_{G'_3}(\overline{Z}) = O'_Z \sqcup \{b'_1, b'_2\}$).
   - **Session 63 Structural Dissection (`[argument]` + `[computation]`):**
     - Proved `[argument]` via Tutte–Berge barrier analysis on $H_{\mathrm{out}}^{(4)} = G'_4[Z'] \setminus V(e'_4)$ that a $G'_4$-only proof of non-forcedness of $O'_Z \setminus \{e'_4\}$ is **obstructed in general**: two odd cycles $Q_1, Q_2$ of $G' \setminus M'_3$ each attaching to $\overline{Z}$ by a single edge $e_1, e_2 \in O'_Z \setminus \{e'_4\}$ (with $\ge 4$ remaining boundary edges in $M'_3 \setminus M'_4$) make $e_1, e_2$ simultaneous bridges of $G'_4$ (barrier $S_4 = \emptyset$), whereas all $\ge 4$ edges of $\partial_{G'}(Q_i) \cap (M'_3 \setminus M'_4)$ remain present in $G'_3$ so $e_1, e_2$ can never be bridges of both $G'_4$ and $G'_3$; thus `Lemma P3-Finish` must treat $(G'_3, G'_4)$ symmetrically.
     - Verified `[computation]` across all `548` Case II pairs on `Dot3_A..D_26v`: `D \subseteq G_4 \setminus \{e_4\}` crossing $O_Z$ in $\ge 2$ edges exists on **`548 / 548` (`100.000%`)** (cumulative `616 / 616`), and whenever $f \in E(C)$ (`379 / 379`), a **pure $O'_Z$-crossing `d = 0` cycle in $G'_4 \setminus \{e'_4\}$ avoiding $\{b'_1, b'_2\}$** exists (`379 / 379`, `needs_b12 = 0`; the `6 / 548` cases where `oz_G4'` failed all had $f \notin E(C)$ with $f \in O_Z$, where `C` itself already projected to $G'_4 \setminus \{e'_4\}$ and $C \triangle D$ landed directly in $\mathcal{V}(G)$).
   - Open gap (unproved on paper): Close the symmetric $(G'_3, G'_4)$ non-forcedness + crossing-cut combiner for `Lemma P3-Finish` (completing Stage 1 `15 / 15` on paper).
2. **Stage 2 (`Theorem OneSide-Clean`: $\mathcal{V}(G) \implies \mathcal{Q}_4(G) \ne \emptyset$ via the Closed $\mathfrak{B}_4^*$ 4-Graph Class):**
   - Verified by `[argument]` (Sessions 48–63): Closed class $\mathfrak{B}_4^*$ under 0-swap reductions `B4-1`..`B4-3`, `B4-5`, `B4-7(a,b)` (minimum core order $n \ge 10$), `B4-4`, `B4-6`, `Lemma P2-Odd4Cut-3VertexCap`, `Lemma P2-Bridgeless-Pair-Implies-AllEdgeFreedom`, `Lemma P2-SingleDigon-TwoBadEdges`, `Lemma P2-Extremal-NoRainbowAltCycle`, `Lemma P2-Dual-Rainbow-Exclusion`, `Lemma P2-1Chord-Rainbow-ThreeOfFour-Win`, and **`Lemma P2-3Cycle-NoAdjacentBridge` (Session 63: on any `B4-1..B4-7(a,b)`-irreducible core with $Y^* = O \sqcup L$, $|O| = 3$, the 4 attachments $\{b_1, b_2, a_1, a_2\} \subseteq V(L)$ of $O = \{u_1, u_2, y\}$ are pairwise distinct with $b_1 \ne b_2 \in B, a_1 \ne a_2 \in A$, and neither $b_1$ nor $b_2$ is adjacent on $L$ to any other vertex of $\{b_1, b_2, a_1, a_2\}$)**.
   - Verified by `[computation]`: **`306 / 306` (`100%`)** $\mathfrak{B}_4^*$ multigraphs admit a bridgeless pair $(N_5, N_6)$; **299 / 300** `B4-1..B4-7(a,b)` cores have `0` dual-rainbow survivors (and the unique 16-vertex survivor has $|R_A| + |R_B| = 2, |Z_0| = 0$).
   - Open gap (unproved on paper): Prove `[2, 1, ..., 1]` existence on 3-vertex-triangle `[3, n-3]` dual-rainbow-free states + bridge-elimination for $(N_5, N_6)$ (or 1-step `B4-4` Subcase II repair).
3. **Stage 3 (`Theorem Q4-Symmetric-Descent`: $\min_{\mathcal{Q} \in \mathcal{Q}_4(G)} \mathrm{odd}(\mathcal{Q}) = 0$ on simple cyc-4ec $G$):**
   - Verified by `[argument]`: `Lemma Q4-Subcubic-Gi` through `Theorem Q4-Shrunk-Cubic-Characterization`, `Lemma Q4-GlobalMin-FourSnarks`, and `Theorem Q4-FourRegular-Complement-Duality`.
   - Verified by `[computation]`: 1-step `1PM_SC` $\Phi_{\mathrm{sym}}$-drop and 1-step `2PM` direct $\mathrm{odd}(\mathcal{Q})$-drop hold on **`10,548 / 10,548` (`100%`)** bad quads across all 12 test graphs (`Goldberg_G24` through `LMMS_G44` and `Goedgebeur_G52`).
   - Open gap (unproved on paper): Derive a contradiction at a putative global minimum $\mathcal{Q}^*$ with $\mathrm{odd}(\mathcal{Q}^*) = q \ge 2$.

## Ruled out
- `[argument]` **$G'_4$-only Tutte–Berge non-forcedness of $O'_Z \setminus \{e'_4\}$ (`Session 63`):** Obstructed in general by two odd cycles $Q_1, Q_2$ of $G' \setminus M'_3$ attaching to $\overline{Z}$ via single edges $e_1, e_2 \in O'_Z \setminus \{e'_4\}$ (making $e_1, e_2$ bridges of $G'_4$ while remaining 4-connected into $G'_3$); any general proof must use $(G'_3, G'_4)$ symmetrically.
- `[computation]` **Dropping $\mathcal{V}(G')$ to intrinsic $\mathcal{K}(G)$ or $\mathcal{L}_{u,v}(G)$ (`Session 62`)**, **proving `d \le 1` single-cycle $G'$-drop without `(H1)` (`Session 61`)**, **searching for $D$ inside $H_4 = G \setminus (M_3 \setminus \widehat{M}_4)$ (`Session 60`, `0 / 68`)**, and **post-$C$ `d = 0` ping-pong in $G$ (`Session 59`)**.
- `[argument]` + `[computation]` Earlier dead ends: universal $\tfrac{1}{3}\mathbf{1}_{E(G)}$-support Route 1B (`Proposition P1-PG27-Obstruction` at $n \ge 1140$); single-odd-cut Helly or $\le 2$-edge hitting set; reducing $\mathcal{H} \in \mathfrak{B}_4^*$ to a 4-regular bipartite graph; pure subset-digons on every core (`1,139 / 1,141`); 1-step `4 -> 0` jump on `LMMS_G44`; globally 2EC $G_i$; reversed `(odd, |U|, cycs)`; direct KMZ 6-cover lifting; unconstrained two-sided Theorem $\clubsuit$; decoupled frozen 6-cover extension of $\mathcal{V}(G)$.

## Next
1. Prove symmetric $(G'_3, G'_4)$ non-forcedness + crossing-cut combiner for `Lemma P3-Finish` (completing Stage 1 `15 / 15` on paper).
2. Close Stage 2 (`[3, n-3]` 3-vertex-triangle `[2, 1]` existence via `Lemma P2-3Cycle-NoAdjacentBridge` + lifting) and Stage 3 (`Theorem Q4-Symmetric-Descent`) on paper, run external prior-art check, and formalize in Lean 4.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; `[Lean]` formalization held until full gap-free paper proof).

# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-stage symmetric 4-matching architecture ($\mathcal{V}(G) \to \mathcal{Q}_4(G) \to \text{6-cover}$) on simple cyclically 4-edge-connected cubic graphs (evidence tags: `[argument]` = gap-checked mathematical proof on paper; `[computation]` = exhaustive finite verification; `[Lean]` = none yet, holding Lean files until full paper proof):
1. **Unrooted 2/3-Cut Reduction & Stage 1 (`Pillar 3`: $\mathcal{V}(G) \ne \emptyset$):**
   - Verified by `[argument]`: Index-permutation gluing across 2-edge-cuts and 3-edge-cuts reduces Berge-Fulkerson unconditionally without rooting to simple cyc-4ec cubic graphs $G$ ($n \ge 4$).
   - **KMZ Induction Route:** 14 of 15 lemmas (`Lemma P3-KMZ-Bridgeless` through `Lemma P3-Gprime-M3Monotone` and `Lemma P3-Zbar-SubgraphIdentity`, plus `Lemma P1-Edmonds-HalfComplement`: $(M_3, M_4) \in \mathcal{V}(G) \iff d_{M_3}(U) + d_{M_4}(U) \ge 4$ for all non-trivial odd $U$) are proved on paper (`13,636 / 13,636` `(f, way)` and `680 / 680` Case II verified by `[computation]`); only Case II rerouting (`Lemma P3-Finish`) remains.
2. **Stage 2 (`Theorem OneSide-Clean`: $\mathcal{V}(G) \implies \mathcal{Q}_4(G) \ne \emptyset$ via the Closed $\mathfrak{B}_4^*$ 4-Graph Class):**
   - Verified by `[argument]` (Sessions 48–57):
     - `Lemma P1-Edmonds-Interior`, `Lemma P2-Q4-Equivalence`, `Lemma P2-ClosedR-Even`, `Lemma P2-4Graph-Equivalence`, `Lemma P2-EvenMonochromatic-ClosedClass` ($\mathfrak{B}_4^*$: loopless 4-regular 4-graphs with bipartite $C_{\mathrm{odd}}(\mathcal{H}) = \{e : \mathrm{mult}_{\mathcal{H}}(e) \in \{1, 3\}\}$, closed under 0-swap `B4-1` mult-4, `B4-2` same-side midpoint, `B4-3` 100% mult-3, and `B4-5` adjacent-midpoint reductions plus `B4-4` 2-way $(A, B)$-bipartite doubled-edge smoothing `Lemma P2-2Way-Bipartite-Smoothing`), and `Lemma P2-NoMonochromatic2Cut`.
     - **`Lemma P2-Extremal-NoRainbowAltCycle`, `Lemma P2-1Chord-Rainbow-ThreeOfFour-Win` & `Lemma P2-Even2Cut-Closure` (`B4-6`) (Session 57):**
       * At any global minimum $Y^*$ of $(\mathrm{odd}(Y), \mathrm{cycs}(Y))$ on $\mathcal{H} \in \mathfrak{B}_4^*$, no rainbow simple $(Y^*, \overline{Y}^*)$-alternating cycle (`1` $Y^*$-edge per touched cycle, $\ge 2$ cycles) exists (`Lemma P2-Extremal-NoRainbowAltCycle`).
       * For any two odd cycles $O_1, O_2$ of $Y$, any internal chord/twin $h_1 = (u, v) \in E(\overline{Y}[V(O_1)])$, and any `[2, 1, ..., 1]` simple alternating cycle traversing $(a_1 \to u \to v \to b_2)$ on $O_1$, one $Y$-edge on $O_2$, and one $Y$-edge on $r \ge 0$ even cycles, **3 of the 4** endpoint orientations $(a_1, b_2) \in \{(u^-, v^+), (u^+, v^-), (u^-, v^-)\}$ drop $\mathrm{odd}(Y)$ by $2$ whenever $\{a_1, u, v, b_2\}$ are distinct (`Lemma P2-1Chord-Rainbow-ThreeOfFour-Win`).
       * Every 2-edge-cut $\partial_{\mathcal{H}}(U) = \{(u_1, w_1), (u_2, w_2)\}$ in $\mathcal{H} \in \mathfrak{B}_4^*$ splits into smaller $\mathcal{H}_1 = \mathcal{H}[U] + (u_1, u_2) \in \mathfrak{B}_4^*$ and $\mathcal{H}_2 = \mathcal{H}[\overline{U}] + (w_1, w_2) \in \mathfrak{B}_4^*$ with $(A, B)$-bipartite added edges (`B4-6`), and under strengthened **$\mathfrak{B}_4^*$ $(A, B)$-Edge-Freedom** ($\forall (A, B)\text{-edge } e^*, \forall \sigma \in \{0, 1\}, \exists \text{ even } Y \text{ with } \mathbf{1}_{e^* \in Y} = \sigma$), Kőnig's base case, `B4-1..B4-3`, `B4-5`, and `B4-6` all preserve edge-freedom in 0 swaps while `B4-4` lifts to an even 2-factor in 0 swaps.
   - Verified by `[computation]` (Session 57):
     - Across **`300` non-trivial 4EC `B4-1..B4-6`-irreducible cores** (`3,708` bad 2-factors, `1,062` surviving complement symmetry `Y <= ~Y`), `Lemma P2-Extremal-NoRainbowAltCycle` eliminates `1,045 / 1,062` (`98.40%`), and adding `[2, 1, ..., 1]` (`Lemma P2-1Chord-Rainbow-ThreeOfFour-Win`) eliminates **`1,062 / 1,062` (`100.000000%`, `0` exceptions)**!
     - $\mathfrak{B}_4^*$ $(A, B)$-Edge-Freedom holds on **`1,262 / 1,262` (`100.000000%`, `0` forced-in or forced-out $(A, B)$-edges across `15,000+` edges)** $\mathfrak{B}_4^*$ multigraphs, and **`675 / 675` (`100.000000%`)** `B4-4` Case 2-Subcase II lifted states drop directly to $\mathrm{odd} = 0$ in 1 simple alternating cycle.
   - Open gap (unproved on paper): Prove existence of a `[2, 1, ..., 1]` winning alternating cycle at any rainbow-free, complement-minimal bad 2-factor $Y^*$ (`odd(Y^*) >= 2`), plus 1-step Subcase II repair (or $(A, B)$-Edge-Freedom).
3. **Stage 3 (`Theorem Q4-Symmetric-Descent`: $\min_{\mathcal{Q} \in \mathcal{Q}_4(G)} \mathrm{odd}(\mathcal{Q}) = 0$ on simple cyc-4ec $G$):**
   - Verified by `[argument]`: `Lemma Q4-Subcubic-Gi` through `Theorem Q4-Shrunk-Cubic-Characterization`, `Lemma Q4-GlobalMin-FourSnarks`, and `Theorem Q4-FourRegular-Complement-Duality`.
   - Verified by `[computation]`: 1-step `1PM_SC` $\Phi_{\mathrm{sym}}$-drop and 1-step `2PM` direct $\mathrm{odd}(\mathcal{Q})$-drop hold on **`10,548 / 10,548` (`100.000000000%`)** bad quads across all 12 test graphs (`Goldberg_G24` through `LMMS_G44` and `Goedgebeur_G52`).
   - Open gap (unproved on paper): Derive a contradiction at a putative global minimum $\mathcal{Q}^*$ with $\mathrm{odd}(\mathcal{Q}^*) = q \ge 2$.

## Ruled out
- `[argument]` + `[computation]` **Universal $\tfrac{1}{3}\mathbf{1}_{E(G)}$-Support Route 1B for Large $n$ (`Proposition P1-PG27-Obstruction`, Session 57):** While `bad_1/3_decomp = 0` holds up to $n = 52$, we constructed an explicit 20-vertex internally cyc-4ec triangle-free 4-cycle plug-in gadget containing an internal $C_5$ 5-cut whose $c(C_5) = 5$ and $c(C_5) < 5$ local matching distributions both realize boundary wire distribution $\{0000: \tfrac{2}{3}, 1111: \tfrac{1}{3}\}$ with exact $\tfrac{1}{3}$ load on all 32 edges at $\alpha = \tfrac{8}{57}$; splicing $57$ copies along the $57$ lines of $\mathrm{PG}(2, 7)$ yields a simple cyc-4ec cubic graph ($n \ge 1140$) with a convex decomposition of $\tfrac{1}{3}\mathbf{1}_{E(G)}$ containing zero $\mathcal{V}(G)$-pairs.
- `[argument]` + `[computation]` Earlier dead ends: single-odd-cut Helly or $\le 2$-edge hitting set in Route 1B; reducing $\mathcal{H} \in \mathfrak{B}_4^*$ to a 4-regular bipartite graph; pure subset-digons on every `B4-1..B4-4` core (`1,139 / 1,141`); 1-step `4 -> 0` jump on `LMMS_G44`; globally 2EC $G_i$; reversed `(odd, |U|, cycs)`; direct KMZ 6-cover lifting; unconstrained two-sided Theorem $\clubsuit$; decoupled frozen 6-cover extension of $\mathcal{V}(G)$.

## Next
1. Prove Stage 2 on paper by showing every rainbow-free complement-minimal $Y^*$ with $\mathrm{odd}(Y^*) \ge 2$ on a `B4-1..B4-6`-irreducible core admits one of the 3 winning `[2, 1, ..., 1]` orientations (`Lemma P2-1Chord-Rainbow-ThreeOfFour-Win`), and prove 1-step `B4-4` Subcase II repair (or $(A, B)$-Edge-Freedom).
2. Close Stage 1 (`Lemma P3-Finish` in KMZ induction) and Stage 3 (`Theorem Q4-Symmetric-Descent`) on paper, run external prior-art check, and formalize in Lean 4.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; `[Lean]` formalization held until full gap-free paper proof).

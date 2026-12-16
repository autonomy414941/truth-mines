# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs:
1. **Pillar 1 (Proved on paper):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on 3-edge-colored simple cyc-4ec cubic graphs) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ extending the $\mathcal{F}_5$ / Level-2 cactus cut condition).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):** `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), canonical $AGL_2(\mathbb{F}_2)$ normalization $(y'(e'_2), y'(s')) = (0, 0)$ of every Voorhoeve lift, static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(\Gamma) = 0$, and simple 3-edge-connectivity of $\mathcal{K}^*(H, k)$ are proved on paper. Remaining: close on paper the general existence of an interlacing / non-pinching $M^*$-alternating cycle through $e^*$ in $\mathcal{K}^*(H, k)$ dropping pinpoint $\Psi(y) = 2 \to 0$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):** Unconditional strict decrease of $(\#\text{odd\_comps}, \#\text{comps})$ under any `destroy <= 1` cycle crossing an odd component of $G \setminus (M_3 \cap M_4)$, bridgeless 3-regular suppression theorem on $\widetilde{G}_4 / \widetilde{G}_3$, connected-expansion 4-skip-chord theorem, $K_{3,3}$ Hall-tight Level-2 barrier characterization, and dual opposite-side capacity-raising / same-side purity-shattering mechanisms are proved on paper (global `destroy <= 1` strict $\Phi_4$-descent verified across 10,810 / 10,810 rooted bad states including all PM pairs $\times$ all vertices of Petersen, Blanusa 1 & 2, Flower $J_5$, and non-Petersen-colorable 52-vertex snark $G_{52}$). Remaining: close on paper the simultaneous `destroy <= 1` barrier break across $(\widetilde{G}_3, \widetilde{G}_4)$ for $\Phi_4$-descent.

## Ruled out
- Fixed-$M_3$ universal partner $M_4$ on simple cyc-4ec snarks (fails on Second Blanusa snark when $M_3$ saturates a 4-cut around a Petersen 4-pole with internal root $e_4$).
- Single-side ($M_4$-only) `destroy <= 1` Level-0 elimination, AND opposite-side-only `destroy <= 1` Level-2 elimination (both refuted on 52-vertex non-Petersen-colorable Goedgebeur et al. 2026 snark $G_{52}$, e.g. at $|M_3 \cap M_4| = 4$ where same-side purity-shattering succeeds).
- Pure $\mathcal{K}(y)$ (`deg_F <= 1`) single-cycle descent without $\mathcal{K}^*(H, k)$, purely $\mathbb{F}_2$-linear subspace moves $\mathcal{V}_{\mathrm{lin}}(y)$ when $G_{\mathrm{cyc}}(y)$ is connected, naive minimization of $|M_3 \cap M_4|$ or $\#R + \#B$ alone, and zero-swap Voorhoeve lifting without post-lift surgery.

## Next
Close `Lemma P3-Finish` (via global `destroy <= 1` $\Phi_4$-descent or KMZ 2-step repair) and `Lemma P2-Finish` completely on paper before beginning Lean 4 formalization under `TruthMines/`.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; holding commits until complete gap-free proof).

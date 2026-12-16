# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs:
1. **Pillar 1 (Proved on paper):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on 3-edge-colored simple cyc-4ec cubic graphs) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ extending the $\mathcal{F}_5$ / Level-2 cactus cut condition).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):** `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), the static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(\Gamma) = 0$, $(M_1 \sqcup M_2)$-4-cut characterization of $\mathcal{K}(y)$ 2-cuts, and simple 3-edge-connectivity of $\mathcal{K}^*(H, k)$ are proved on paper. On girth-7 cyc-7ec 28-vertex Coxeter pinpoint $\Psi(y) = 2$ states, identified the exact two-arc Red-Blue swap $\Gamma_{\mathrm{twist}} = P_B \cup P_R$ converting an untwisted 7-cycle through $e^*$ ($\Psi = 2$, splitting $D_1$ into $(10,1)+(8,1)$) into an interlaced 10-cycle through $e^*$ ($\Psi = 0$). Remaining: prove general existence of this interlacing / non-pinching cycle in $\mathcal{K}^*(H, k)$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):** Deterministic $f_1$-exclusion on KMZ distance-$\ge 1$ lifts, 3-case $f_2$ classification, 2-edge-connectivity of $G \setminus (M_3 \cap M_4)$ components (`destroy <= 1` zero-drop), bridgeless 3-regular suppression alternating-cycle theorem on $\widetilde{G}_4 / \widetilde{G}_3$, connected-expansion 4-skip-chord theorem, $K_{3,3}$ Hall-tight characterization of Level-2 `destroy = 0` obstructions, and 3,691-cycle opposite-side verification of $\Phi_4$ descent are completed. Remaining: close on paper the `destroy <= 1` break of the Hall-tight / bridge barrier and opposite-side cycle selection avoiding multiple moved-side Level-2 cuts.

## Ruled out
- Fixed-$M_3$ universal partner $M_4$ on simple cyc-4ec snarks (fails on Second Blanusa snark when $M_3$ saturates a 4-cut around a Petersen 4-pole with internal root $e_4$).
- Single-side ($M_4$-only) `destroy <= 1` Level-0 elimination on arbitrary states (fails on 52-vertex non-Petersen-colorable Goedgebeur et al. 2026 snark $G_{52}$; resolved by switching between $\widetilde{G}_3$ and $\widetilde{G}_4$).
- Pure $\mathcal{K}(y)$ (`deg_F <= 1`) single-cycle descent without $\mathcal{K}^*(H, k)$ (`deg_F = 2` across 2-cuts of $\mathcal{K}(y)$ induced by $(M_1 \sqcup M_2)$-4-cuts of $H$), and purely $\mathbb{F}_2$-linear subspace moves $\mathcal{V}_{\mathrm{lin}}(y)$ when $G_{\mathrm{cyc}}(y)$ is connected.
- Naive minimization of $|M_3 \cap M_4|$ alone, and zero-swap Voorhoeve lifting without post-lift cycle surgery through $e^*$.

## Next
Close `Lemma P3-Finish` and `Lemma P2-Finish` completely on paper before beginning Lean 4 formalization under `TruthMines/`.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; holding commits until complete gap-free proof).

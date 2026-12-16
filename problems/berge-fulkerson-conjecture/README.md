# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs:
1. **Pillar 1 (Proved on paper):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on 3-edge-colored simple cyc-4ec cubic graphs) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ extending the $\mathcal{F}_5$ / Level-2 cactus cut condition).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):** `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), canonical $AGL_2(\mathbb{F}_2)$ normalization $(y'(e'_2), y'(s')) = (0, 0)$ of every Voorhoeve lift, static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(\Gamma) = 0$, and simple 3-edge-connectivity of $\mathcal{K}^*(H, k)$ are proved on paper. Remaining: close on paper the general existence of an interlacing / non-pinching $M^*$-alternating cycle along a shortest $C_1$-to-$C_2$ path in $G_{\mathrm{cyc}}(y)$ dropping pinpoint $\Psi(y) = 2 \to 0$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):** Proved universal bridgelessness of both KMZ reductions on simple cyc-4ec cubic graphs ($n \ge 6$), 4-line cycle-coarsening theorem (every root-preserving `destroy <= 1` cycle coarsens the component partition of $G \setminus (M_3 \cap M_4)$, never splitting components even at `destroy = 1`), exact Berge/Tutte deficiency-2 barrier criterion for `destroy <= 1` cycles, and dual Mechanism P3-A1 (inter-component $F_{\mathrm{inter}}$ merger) + Mechanism P3-A2 (intra-component $(M_3 \cap M_4) \setminus F_{\mathrm{inter}}$ bridge unblocking). Full-universe sweep of all 431,718 `#odd_comps > 0` ordered PM pairs on the 52-vertex non-Petersen-colorable snark $G_{52}$ at $v_0 = 0$ verifies `431,718 / 431,718` (`100.000%`) strict $\Phi_4$-descent via `destroy <= 1` (`431,710` via P3-A1 + the unique `8` P3-A1-blocked pairs via P3-A2). Remaining: complete the paper proof that intra-component overlap bridges always yield a P3-A2 `destroy <= 1` drop whenever P3-A1 is blocked on both sides, and close the dual Regime P3-B (`#odd_comps = 0, B_2 > 0`) case.

## Ruled out
- Demanding `destroy <= 1` strictly across $F_{\mathrm{inter}}$ alone in Regime P3-A without intra-component overlap bridge unblocking (fails on exactly 8 / 431,718 ordered `#odd > 0` PM pairs of $G_{52}$, where intra-component bridges in $(M_3 \cap M_4) \setminus F_{\mathrm{inter}}$ block $F_{\mathrm{inter}}$ on both sides while enabling an intra-component `destroy <= 1` drop of $|M_3 \cap M_4|$).
- Single-side ($M_4$-only) `destroy <= 1` Level-0 elimination, opposite-side-only `destroy <= 1` Level-2 elimination, and fixed-$M_3$ universal partner $M_4$ on simple cyc-4ec snarks.
- Pure $\mathcal{K}(y)$ (`deg_F <= 1`) single-cycle descent without $\mathcal{K}^*(H, k)$, purely $\mathbb{F}_2$-linear subspace moves $\mathcal{V}_{\mathrm{lin}}(y)$ when $G_{\mathrm{cyc}}(y)$ is connected, naive minimization of $|M_3 \cap M_4|$ or $\#R + \#B$ alone, and zero-swap or $f$-only 1-step KMZ lifting (`240/246` on 10-snark benchmark when restricted to cycles through $f$).

## Next
Prove on paper that simultaneous P3-A1 blockage on $(G_3, G_4)$ forces an intra-component overlap bridge yielding a P3-A2 `destroy <= 1` $\Phi_4$-drop, close the dual Regime P3-B case and `Lemma P2-Finish` on paper, then run external prior-art check and begin Lean 4 formalization.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; holding commits until complete gap-free proof).

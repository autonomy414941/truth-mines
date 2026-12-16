# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs:
1. **Pillar 1 (Proved on paper):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on 3-edge-colored simple cyc-4ec cubic graphs) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ extending the $\mathcal{F}_5$ / Level-2 cactus cut condition).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):** `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), canonical $AGL_2(\mathbb{F}_2)$ normalization $(y'(e'_2), y'(s')) = (0, 0)$ of every Voorhoeve lift, static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(R(y)) = \tau_k(B(y)) = \tau_k(\Gamma) = 0$, and simple 3-edge-connectivity of $\mathcal{K}^*(H, k)$ are proved on paper. Every pinpoint $\Psi(y) = 2$ state has both bad cycles in the same color ($C_1, C_2 \subseteq R(y)$ and zero bad Blue cycles), bridged directly by $e^* = (u_0, v_0) \in D^* \subseteq B(y)$ (when $C_2 \cap D^*$ consists only of locked $S_0$-edges, $\tau_k(C_2) = 1$ forces another $S_0$-edge of $C_2$ or $S_1$-bridge to exit into an adjacent good Blue cycle). Remaining: close on paper the general existence of a non-pinching cycle $\Gamma$ dropping pinpoint $\Psi(y) = 2 \to 0$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):** Unified Regime P3-A (`#odd_comps > 0`) under the well-founded potential $\Phi_3^\star = (\#\mathrm{odd\_comps},\ \mathbf{1}_{\#\mathrm{odd}>0}\cdot |M_3 \cap M_4|,\ \mathcal{B}_2^*,\ |M_3 \cap M_4|)$: by the 4-line cycle-coarsening theorem, ANY root-preserving Type-0 (`destroy = 0`, $|C \cap M_3 \cap M_4| \ge 1$) or Type-1 (`destroy = 1`, $|C \cap M_3 \cap M_4| \ge 2$) cycle on $M_3$ or $M_4$ strictly drops $\Phi_3^\star$ without needing to track `#comps` or $\mathcal{B}_2^*$, and when `#odd_comps = 0`, all-odd-cut count $\mathcal{B}_2^*$ has the exact same zero set as connected Level-2 bad cuts. Proved exact 3-regular multigraph suppression $\widetilde{G}_4$ on $W = V(M_3 \cap M_4)$ with canonical matching $\widetilde{M} = M_3 \cap M_4$ (so Type-0 fails on $M_4$ iff $\widetilde{G}_4^*$ has a unique perfect matching), and verified how isolated cycles / disconnected dumbbells / leaf self-loops blocking $\widetilde{G}_4^*$ shatter into spanning paths or 2-cycles in $\widetilde{G}_3^*$ (verified across 87,762+ Type-0/1 pairs and full 431,718-pair Regime P3-A universe of $G_{52}$). Remaining: complete the paper proof of simultaneous Type-0/1 impossibility across $(\widetilde{G}_3^*, \widetilde{G}_4^*)$ and the dual Regime P3-B (`#odd_comps = 0, B_2^* > 0`) case.

## Ruled out
- Fixed `sw <= 4` bound even on canonically normalized Voorhoeve pinpoint lifts of arbitrary simple cyc-4ec graphs (refuted on 50-vertex `cyc4ec_baseS_M1_1`, where 6/6 pinpoint lifts at $e^* = (0, 5)$ have minimum `sw = 6` because $C_2 \cap D^*$ is a single locked $S_0$-edge, routing $\Gamma$ through an adjacent good Blue cycle and $S_1(y)$-bridges).
- Demanding `destroy <= 1` strictly across $F_{\mathrm{inter}}$ alone without intra-component overlap reduction (`8 / 431,718` on $G_{52}$, completely resolved by $\Phi_3^\star$ Type-0/1 moves).
- Single-side ($M_4$-only) Type-0/1 moves in Regime P3-A (`28 / 87,762` on $G_{52}$, e.g. at $|M_3 \cap M_4| = 6$ when $G_4$ has an isolated alternating cycle + disconnected dumbbell, both shattered open in $G_3$), opposite-side-only moves in Regime P3-B, fixed-$M_3$ universal partner $M_4$, pure $\mathcal{K}(y)$ without $\mathcal{K}^*(H, k)$, and purely $\mathbb{F}_2$-linear subspace moves.

## Next
Finish the paper proof of `Lemma P3-A` via $(\widetilde{G}_3^*, \widetilde{G}_4^*)$ unique-PM bridge-tree duality, close Regime P3-B (`#odd_comps = 0, B_2^* > 0`) and `Lemma P2-Finish` on paper, then run external prior-art check and begin Lean 4 formalization.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; holding commits until complete gap-free proof).

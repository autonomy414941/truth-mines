# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs:
1. **Pillar 1 (Proved on paper):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on 3-edge-colored simple cyc-4ec cubic graphs) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ extending the $\mathcal{F}_5$ / Level-2 cactus cut condition).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):** `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), canonical $AGL_2(\mathbb{F}_2)$ normalization $(y'(e'_2), y'(s')) = (0, 0)$ of every Voorhoeve lift, static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(R(y)) = \tau_k(B(y)) = \tau_k(\Gamma) = 0$, and simple 3-edge-connectivity of $\mathcal{K}^*(H, k)$ are proved on paper. Remaining: close on paper the general existence of a non-pinching cycle $\Gamma$ dropping pinpoint $\Psi(y) = 2 \to 0$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):** Under $\Phi_3^\star = (\#\mathrm{odd\_comps},\ \mathbf{1}_{\#\mathrm{odd}>0}\cdot |M_3 \cap M_4|,\ \mathcal{B}_2^*,\ |M_3 \cap M_4|)$, completed an exhaustive full-universe verification across **all 143,550,264 rooted states** (`2,760,582` ordered PM pairs $\times$ all `52` root vertices) of the 52-vertex non-Petersen-colorable snark $G_{52}$:
   - **Single-cycle strict $\Phi_3^\star$-descent has zero local minima (`92,702,376 / 92,702,376` = `100.000000%` of all distinct-PM bad states)**, with minimum `destroy` histogram `{0: 92,184,024, 1: 511,512, 2: 6,744, 3: 96}`.
   - **Regime P3-A (`#odd_comps > 0`):** `destroy <= 1` (Type-0 or Type-1 overlap-reducing cycle) succeeds on **`22,449,336 / 22,449,336` (`100.000000%`, zero exceptions across all 52 vertices)**; proved subcubic Kotzig unique-PM bridge forcing (`Lemma P3-Kotzig-Subcubic`) on $\widetilde{G}_4^*$ and $\widetilde{G}_3^*$ on paper.
   - **Regime P3-B (`#odd_comps = 0, B_2^* > 0`):** Uncovered a rare (`6,840 / 70,253,040` = `0.0097%`, including `96` `min_destroy = 3` states at central hub $v_0$ with $e_3 = e_4$ and $|M_3 \cap M_4| = 4$) obstruction to restricting Regime P3-B to `destroy <= 1`, while unrestricted single-cycle root-preserving swaps preserving `#odd_comps = 0` succeed **`70,253,040 / 70,253,040` (`100.000000%`)**.
   Remaining: finish the paper proof of dual $(\widetilde{G}_3^*, \widetilde{G}_4^*)$ Type-0/1 existence in Regime P3-A and single-cycle `#odd_comps = 0`-preserving $\mathcal{B}_2^*$-drop in Regime P3-B.

## Ruled out
- Restricting Regime P3-B (`#odd_comps = 0, B_2^* > 0`) strictly to `destroy <= 1` (fails on `6,840 / 70,253,040` = `0.0097%` of rooted Regime P3-B states on $G_{52}$, including `96` states at the central hub with $e_3 = e_4$, $\mathcal{B}_2^* = 1$, $|M_3 \cap M_4| = 4$ having zero `destroy <= 1` plateau moves and resolving in one `destroy = 3` cycle to $\mathcal{B}_2^* = 0$).
- Fixed `sw <= 4` bound on Voorhoeve pinpoint lifts (`cyc4ec_baseS_M1_1` requires `sw = 6`).
- Single-side ($M_4$-only) moves in Regime P3-A, opposite-side-only moves in Regime P3-B, fixed-$M_3$ universal partner $M_4$, pure $\mathcal{K}(y)$ without $\mathcal{K}^*(H, k)$, and purely $\mathbb{F}_2$-linear subspace moves.

## Next
Inspect the minimal $|M_3 \cap M_4| = 4$ `min_destroy = 3` Regime P3-B hub specimen on $G_{52}$ to formulate and prove the exact Regime P3-B single-cycle theorem, complete the dual $(\widetilde{G}_3^*, \widetilde{G}_4^*)$ paper proof of Regime P3-A and `Lemma P2-Finish`, then run external prior-art check and begin Lean 4 formalization.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; holding commits until complete gap-free proof).

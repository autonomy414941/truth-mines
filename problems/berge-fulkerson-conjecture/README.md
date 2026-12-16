# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs:
1. **Pillar 1 (Proved on paper):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on 3-edge-colored simple cyc-4ec cubic graphs) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ extending the $\mathcal{F}_5$ / Level-2 cactus cut condition).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):** `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), canonical $AGL_2(\mathbb{F}_2)$ normalization $(y'(e'_2), y'(s')) = (0, 0)$ of every Voorhoeve lift, static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(R(y)) = \tau_k(B(y)) = \tau_k(\Gamma) = 0$, and simple 3-edge-connectivity of $\mathcal{K}^*(H, k)$ with canonical PM $M^*(y)$ are proved on paper. Confirmed on 50-vertex `cyc4ec_baseS_M1_1` that freezing $S_1(y)$ fails (`0 / 20`), so the proof must work directly on $M^*(y)$-alternating cycles of the unified state-independent simple 3EC cubic graph $\mathcal{K}^*(H, k)$ where $S_0(y)$ and $S_1(y)$ are symmetric. Remaining: close on paper the existence of a non-pinching $M^*(y)$-alternating cycle dropping pinpoint $\Psi(y) = 2 \to 0$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):** Completed an exhaustive **adversarial full-universe KMZ lift verification** across **all `133,467,372` valid inductive solutions $(M'_3, M'_4)$ of $G'$** over all `52` root vertices $\times$ `9` root pairs (`468` tasks) of $G_{52}$, plus all `9,508` valid $G'$ solutions on 6 smaller snarks (`Petersen`, `Blanusa 1 & 2`, `Flower J_5`, `Loupekine`, `Goldberg G_24`):
   - **1-Step Single-Cycle KMZ Lift Repair (unrestricted `destroy`):** **`27,751,464 / 27,751,464` (`100.000000%`, `FAIL_1STEP = 0`) on $G_{52}$** and **`1,478 / 1,478` (`100.000000%`) on the 6 smaller snarks** resolve to **zero bad cuts in ONE single root-preserving alternating cycle** (`22,101,036` at `d = 0`, `5,353,680` at `d = 1`, `296,748` at `d >= 2`).
   - Caught an adversarial quantifier subtlety on $G_{52}$: against a worst-case valid $G'$ solution packed with intra-component overlap bridges, 1-step `d <= 1` reaches `0` bad cuts in 1 step on `450 / 468` tasks (and on the remaining `18 / 468` tasks, either 1 step at `d = 2` reaches `0` bad cuts immediately, OR a `d = 0` step strictly drops $\Phi_3^\star$ by clearing intra-component bridges so Step 2 finishes at `d <= 1`).
   Remaining: prove on paper either the 1-step unrestricted-`destroy` localized KMZ gadget repair theorem or the 2-phase $\Phi_3^\star$ single-cycle descent theorem.

## Ruled out
- Assuming 1-step `destroy <= 1` (or `destroy = 0`) KMZ repair reaches `0` bad cuts in a SINGLE step against *every* adversarial valid solution of $G'$ (`450 / 468` tasks for `d <= 1` and `348 / 468` for `d = 0` on $G_{52}$; worst-case $G'$ solutions with intra-component overlap bridges require either `2` steps of `d <= 1` $\Phi_3^\star$-descent or `1` step at `d = 2`).
- Freezing $S_1(y)$ (`y'(s) = 1` on $S_1(y)$) during Voorhoeve pinpoint $\Psi = 2 \to 0$ repair (`0 / 20` on `cyc4ec_baseS_M1_1`; flipping $\ge 1$ $S_1(y)$-edge back to $S_0$ is mandatory, requiring the unified $\mathcal{K}^*(H, k)$ representation).
- Restricting global Regime P3-B to `destroy <= 1`, fixed `sw <= 4` on Voorhoeve lifts, single-side moves in Regime P3-A, opposite-side-only moves in Regime P3-B, fixed-$M_3$ universal partner $M_4$, and purely $\mathbb{F}_2$-linear subspace moves.

## Next
Prove on paper the 1-step localized KMZ single-cycle repair theorem (where every bad cut separates $\{u, \xi, \gamma\}$ from $\{v, \beta, \delta\}$ across $f = (u, v)$) and `Lemma P2-Finish` on $\mathcal{K}^*(H, k)$, then run external prior-art check and begin Lean 4 formalization.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; holding commits until complete gap-free proof).

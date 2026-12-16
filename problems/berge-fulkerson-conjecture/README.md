# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs:
1. **Pillar 1 (Proved on paper, base cases audited):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on simple cyc-4ec 3-edge-colored cubic graphs $H$ of order $n \ge 4$, with base case $K_4$ satisfying $\Psi(0) = 0$ for both $k=(0,0)$ and $k=(1,1)$, avoiding the odd-$k$ $\Theta_2$ obstruction) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ on all bridgeless cubic multigraphs of order $n \ge 2$, with base case $\Theta_2$ and $K_4$ valid even for $e_3 = e_4$ via $M_3 = M_4$).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):** `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), canonical $AGL_2(\mathbb{F}_2)$ normalization $(y'(e'_2), y'(s')) = (0, 0)$ of every Voorhoeve lift, static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(R(y)) = \tau_k(B(y)) = \tau_k(\Gamma) = 0$, and surjective PM projection $\pi: \mathcal{P}\mathcal{M}(\mathcal{K}^*(H, k)) \twoheadrightarrow \mathcal{Y}(H, k)$ on the simple 3EC cubic graph $\mathcal{K}^*(H, k)$ are proved on paper. Remaining: close on paper the existence of a non-pinching $M^*(y)$-alternating cycle in $\mathcal{K}^*(H, k)$ dropping pinpoint $\Psi(y) = 2 \to 0$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):** Verified **Fixed-$f$ Pairing Duality** across all `3,936 / 3,936` (`100.000%`) fixed-$f$ reduction pairs $\{G'_{\parallel}, G'_{\times}\}$ over every vertex and root pair of all 7 snarks (including all `1,248` fixed-$f$ pairs of $G_{52}$): for *every* fixed local KMZ edge $f = (u, v)$, at least one of $\{G'_{\parallel}, G'_{\times}\}$ lifts every minimum-overlap inductive solution $(M'_3, M'_4) \in \arg\min_{\mathcal{V}(G')} |M'_3 \cap M'_4|$ in $\le 1$ `destroy <= 1` step (`1,476 / 1,476` tasks overall: `97.02%` in `0` steps, `2.85%` in 1 `d = 0` step, `0.14%` in 1 `d = 1` step). Remaining: complete the concise paper proof of this minimum-overlap KMZ lift step.

## Ruled out
- Claiming Theorem $\clubsuit$ down to $n = 2$ ($\Theta_2$ with $k(s) = 1$ fails because $\{0\} \mid \{1\}$ is an odd-$k$ 3-edge-cut with two $(M_1 \sqcup M_2)$-edges and one $k=1$ edge; simple cyc-4ec reduction stops cleanly at $n = 4$ [$K_4$], where $\Psi(0) = 0$ holds for all even-sum $k$).
- Lifting an unminimized arbitrary valid solution of $G'$ while demanding 1-step `destroy <= 1`, freezing $S_1(y)$ during Voorhoeve pinpoint $\Psi = 2 \to 0$ repair, fixed `sw <= 4` on Voorhoeve lifts, restricting global Regime P3-B to `destroy <= 1`, single-side moves in Regime P3-A, opposite-side-only moves in Regime P3-B, fixed-$M_3$ universal partner $M_4$, and purely $\mathbb{F}_2$-linear subspace moves.

## Next
Write out the complete paper proofs of `Lemma P3-Finish` (via fixed-$f$ $\{G'_{\parallel}, G'_{\times}\}$ minimum-overlap KMZ lift + $\{u, \xi, \gamma\} | \{v, \beta, \delta\}$ cut localization) and `Lemma P2-Finish` on $\mathcal{K}^*(H, k)$, then run external prior-art check and begin Lean 4 formalization.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; holding commits until complete gap-free proof).

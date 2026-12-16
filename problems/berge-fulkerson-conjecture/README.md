# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs (evidence tags: `[argument]` = gap-checked mathematical proof on paper; `[computation]` = exhaustive finite verification; `[Lean]` = none yet, holding Lean files until full paper proof):
1. **Pillar 1 (`[argument]`, complete on paper):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on simple cyc-4ec 3-edge-colored cubic graphs $H$ of order $n \ge 4$, base case $K_4$ verified by `[argument]` at $y = 0$ for $k \in \{(0,0), (1,1)\}$) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ on bridgeless cubic multigraphs of order $n \ge 2$, base case $\Theta_2$ verified by `[argument]`).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):**
   - Verified by `[argument]`: `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), canonical $AGL_2(\mathbb{F}_2)$ normalization $(y'(e'_2), y'(s')) = (0, 0)$ of every Voorhoeve lift, static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(R(y)) = \tau_k(B(y)) = \tau_k(\Gamma) = 0$, and simple 3-edge-connectivity of $\mathcal{K}^*(H, k)$ with surjective PM projection $\pi: \mathcal{P}\mathcal{M}(\mathcal{K}^*(H, k)) \twoheadrightarrow \mathcal{Y}(H, k)$.
   - Verified by `[computation]`: Single-cycle $\Psi = 2 \to 0$ drop holds on `64 / 64` pinpoint states of `Coxeter_28` and `162 / 162` states of 50-vertex `cyc4ec_baseS_M1_1`.
   - Open gap (unproved on paper): General existence of a non-pinching $M^*(y)$-alternating cycle in $\mathcal{K}^*(H, k)$ dropping pinpoint $\Psi(y) = 2 \to 0$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):**
   - Verified by `[argument]`: Universal bridgelessness of both KMZ reductions $\{G'_{\parallel}, G'_{\times}\}$ on simple cyc-4ec cubic graphs ($n \ge 6$), deterministic exclusion $f_1 = (\xi, \beta) \notin M'_3 \cup M'_4$, exact gadget localization (`Lemma P3-KMZ-Localization`: every bad cut $X$ of a lifted valid pair satisfies $\{u, \xi, \gamma\} \subseteq X$, $\{v, \beta, \delta\} \subseteq V \setminus X$, and $f \in \partial_G(X)$, giving $0$ bad cuts in Case F1), 4-line cycle-coarsening theorem for `destroy <= 1`, and subcubic Kotzig unique-PM bridge forcing.
   - Verified by `[computation]`: Under lexicographic inductive selection in $\mathcal{V}(G')$ (preferring Case F1 $f_2 \in M'_3 \cap M'_4$ first, then minimizing $|M'_3 \cap M'_4|$, against worst-case tie-breaking), across **all `1,476` rooted tasks** (every vertex $\times$ all $9$ root pairs) of `Petersen_10v`, `Blanusa1_18v`, `Blanusa2_18v`, `Flower_J5_20v`, `Loupekine_22v`, `Goldberg_G24`, and `Goedgebeur_G52`: **`1,446 / 1,476` (`97.97%`, including `1,386 / 1,386` = `100%` of all tasks with $n > 10$) require ZERO post-lift swaps** for a suitable local $(f, \text{way})$, and the remaining `30 / 1,476` ($e_3 = e_4$ on `Petersen_10v`) require 1 pure `destroy = 0` swap (`0 / 1,476` require `destroy >= 1`). Independently, 1-step unrestricted-`destroy` single-cycle repair holds across `133,476,880 / 133,476,880` valid $G'$ lifts, and global single-cycle $\Phi_3^\star$-descent has zero local minima across all `143,550,264` rooted states of $G_{52}$.
   - Open gap (unproved on paper): General `[argument]` proof that lexicographic (Case-F1-first, then minimum-$|M'_3 \cap M'_4|$) KMZ lifting at a suitable local $(f, \text{way})$ always resolves in $\le 1$ `destroy = 0` (or `destroy <= 1`) step.

## Ruled out
- `[argument]` Extending Theorem $\clubsuit$ down to $n = 2$: $\Theta_2$ with $k(s) = 1$ has no solution because $\{0\} \mid \{1\}$ is an odd-$k$ 3-edge-cut with two $(M_1 \sqcup M_2)$-edges and one $k=1$ edge.
- `[computation]` Demanding 1-step `destroy <= 1` from an *unminimized* arbitrary valid solution of $G'$ (`450 / 468` tasks on $G_{52}$), or restricting global Regime P3-B to `destroy <= 1` (`70,246,200 / 70,253,040` on $G_{52}$).
- `[computation]` Freezing $S_1(y)$ (`0 / 20` on `cyc4ec_baseS_M1_1`) or capping `sw <= 4` (`0 / 6` on `cyc4ec_baseS_M1_1`) on Voorhoeve pinpoint lifts, pure $\mathcal{K}(y)$ moves without $\mathcal{K}^*(H, k)$, purely $\mathbb{F}_2$-linear subspace moves, fixed-$M_3$ universal partner $M_4$, and single-side-only moves in Pillar 3.

## Next
Prove on paper why lexicographic (Case-F1-first, then minimum-$|M'_3 \cap M'_4|$) inductive selection across local $(f, \text{way})$ choices forces $\le 1$-step `destroy = 0` (or `destroy <= 1`) validity (`Lemma P3-Finish`), and complete `Lemma P2-Finish` on $\mathcal{K}^*(H, k)$ before running external prior-art check and beginning Lean 4 formalization.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; `[Lean]` formalization not yet started).

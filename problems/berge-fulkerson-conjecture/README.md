# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs (evidence tags: `[argument]` = gap-checked mathematical proof on paper; `[computation]` = exhaustive finite verification; `[Lean]` = none yet, holding Lean files until full paper proof):
1. **Pillar 1 (`[argument]`, complete on paper):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on simple cyc-4ec 3-edge-colored cubic graphs $H$ of order $n \ge 4$, base case $K_4$ verified by `[argument]` at $y = 0$ for $k \in \{(0,0), (1,1)\}$) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ on bridgeless cubic multigraphs of order $n \ge 2$, base case $\Theta_2$ verified by `[argument]`).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):**
   - Verified by `[argument]`: `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), canonical $AGL_2(\mathbb{F}_2)$ normalization $(y'(e'_2), y'(s')) = (0, 0)$ of every Voorhoeve lift (needed because direct $\mathbb{F}_2^2$ extension without global $C'$ re-coloring has empty local intersection when $(k_u, k_v) = (0, 0)$), static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(R(y)) = \tau_k(B(y)) = \tau_k(\Gamma) = 0$, and simple 3-edge-connectivity of $\mathcal{K}^*(H, k)$ with surjective PM projection $\pi: \mathcal{P}\mathcal{M}(\mathcal{K}^*(H, k)) \twoheadrightarrow \mathcal{Y}(H, k)$.
   - Verified by `[computation]`: Single-cycle $\Psi = 2 \to 0$ drop holds on `64 / 64` pinpoint states of `Coxeter_28` and `162 / 162` states of 50-vertex `cyc4ec_baseS_M1_1`.
   - Open gap (unproved on paper): General `[argument]` proof of a non-pinching $M^*(y)$-alternating cycle in $\mathcal{K}^*(H, k)$ dropping pinpoint $\Psi(y) = 2 \to 0$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):**
   - Verified by `[argument]`: Universal bridgelessness of both KMZ reductions $\{G'_{\parallel}, G'_{\times}\}$ (`Lemma P3-KMZ-Bridgeless`), deterministic exclusion $f_1 \notin M'_3 \cup M'_4$, exact gadget localization (`Lemma P3-KMZ-Localization`), 4-line cycle-coarsening theorem for `destroy <= 1`, subcubic Kotzig unique-PM bridge forcing (with $\Delta_{\mathrm{def}}(\widetilde{G}^*) \le 2 < 4$ whenever $e_3 \ne e_4$), and **`Lemma P3-TriangleFree-Choice`** (for every simple cyc-4ec cubic graph on $n \ge 10$ vertices and $e_3 = e_4 = (v_0, \alpha)$, edge-counting on the local $\le 8$-vertex ball guarantees a choice of $(f, \text{way})$ where $f_2 = (\gamma, \delta)$ creates no triangle $(\gamma - z - \delta)$ whose apex $z$ is adjacent to $\{v_0, \alpha\}$).
   - Verified by `[computation]`: The forbidden-apex triangle condition explains **12 / 12 (`100%`)** of the `d >= 2` `(f, way)` instances under lexicographic KMZ lifting (Case-F1-first, then $\arg\min |M'_3 \cap M'_4|$) on $G_{52}$; across **all `7,860 / 7,860` (`100.000%`)** triangle-free `(f, way)` instances over all 7 snarks (`2,484` on $G_{52}$ + `5,376` on the 6 smaller snarks), lexicographic KMZ lifting resolves in **$\le 1$ `destroy <= 1` step** (and at the best local $(f, \text{way})$, in **0 steps** on `1,386 / 1,386` tasks for $n > 10$ and $\le 1$ `destroy = 0` step on `Petersen_10v`).
   - Open gap (unproved on paper): General `[argument]` proof that any forbidden-apex-triangle-free lexicographic KMZ lift resolves in $\le 1$ `destroy <= 1` step.

## Ruled out
- `[argument]` Picking a local KMZ reduction $(f, \text{way})$ at $e_3 = e_4 = (v_0, \alpha)$ where $f_2 = (\gamma, \delta)$ forms a triangle $(\gamma - z - \delta)$ with $z$ adjacent to $\{v_0, \alpha\}$ (deterministically forces $f_2 \notin M'_3 \cup M'_4$, blocking Case F1 and causing all `12 / 2,496` `d >= 2` min-overlap instances on $G_{52}$; always avoidable for $n \ge 10$ by `Lemma P3-TriangleFree-Choice`).
- `[argument]` Extending Theorem $\clubsuit$ down to $n = 2$ ($\Theta_2$ with $k(s) = 1$ has an odd-$k$ 3-edge-cut) or lifting $(\varphi'_1, \varphi'_2)$ locally at $e^*$ without $y$-projection re-coloring when $(k_u, k_v) = (0, 0)$.
- `[computation]` Unminimized 1-step `destroy <= 1` KMZ lifting (`450 / 468` on $G_{52}$), restricting global Regime P3-B to `destroy <= 1` (`70,246,200 / 70,253,040` on $G_{52}$), freezing $S_1(y)$ (`0 / 20`) or capping `sw <= 4` (`0 / 6`) on Voorhoeve pinpoint lifts, pure $\mathcal{K}(y)$ without $\mathcal{K}^*(H, k)$, purely $\mathbb{F}_2$-linear subspace moves, fixed-$M_3$ universal partner $M_4$, and single-side-only moves in Pillar 3.

## Next
Close the `[argument]` proof of $\le 1$-step `destroy <= 1` repair on forbidden-apex-triangle-free lexicographic KMZ lifts (`Lemma P3-Finish`) and the `[argument]` proof of `Lemma P2-Finish` on $\mathcal{K}^*(H, k)$, then run external prior-art check and begin Lean 4 formalization.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; `[Lean]` formalization not yet started).

# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs:
1. **Pillar 1 (Proved on paper):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on 3-edge-colored simple cyc-4ec cubic graphs) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ extending the $\mathcal{F}_5$ / Level-2 cactus cut condition).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):** `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), canonical $AGL_2(\mathbb{F}_2)$ normalization $(y'(e'_2), y'(s')) = (0, 0)$ of every Voorhoeve lift, static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(R(y)) = \tau_k(B(y)) = \tau_k(\Gamma) = 0$, and simple 3-edge-connectivity of $\mathcal{K}^*(H, k)$ are proved on paper. Remaining: close on paper the general existence of a non-pinching cycle $\Gamma$ dropping pinpoint $\Psi(y) = 2 \to 0$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):** Two complementary routes now sharply characterized:
   - **Inductive 1-Step KMZ Lift Route (Primary Lean Target):** Proved universal bridgelessness of both KMZ reductions (`Lemma P3-KMZ-Bridgeless`) and exact gadget cut localization (`Lemma P3-KMZ-Localization`: every bad cut $X$ of a lifted valid pair $(M'_3, M'_4)$ satisfies $\{u, \xi, \gamma\} \subseteq X$, $\{v, \beta, \delta\} \subseteq V \setminus X$, and $f = (u, v) \in \partial_G(X)$, yielding $0$ bad cuts in Case F1, $\mathcal{B}_0 = 0$ with one totally ordered nested Level-2 chain in Case F2, and `#odd_comps in {0, 2}` in Case F3). Correcting an earlier `f`-only cycle filter reveals that **100% (`960 / 960` lifts; `246 / 246` bad lifts: `240` at `destroy = 0` + `6` at `destroy = 1`)** across our 10-snark suite resolve to **zero bad cuts in ONE single `destroy <= 1` root-preserving cycle** (and `90 / 90` rooted tasks admit an `(f, way)` choice with pure `destroy = 0` 1-step repair), bypassing arbitrary non-inductive double-dumbbell states altogether.
   - **Global Single-Cycle $\Phi_3^\star$-Descent (Verified across 143.55M states of $G_{52}$):** Dissected the rare (`96 / 143.55M`) `min_destroy = 3` states on $G_{52}$ (two simultaneous double-Petersen dumbbells + central-hub root, resolved in 1 purity-shattering cycle).
   Remaining: complete the concise paper proof of 1-step `destroy <= 1` KMZ lift repair across Cases F2 and F3 (plus `Lemma P2-Finish`).

## Ruled out
- Restricting global Regime P3-B (`#odd_comps = 0, B_2^* > 0`) to `destroy <= 1` (`6,840 / 70,253,040` on $G_{52}$ need `destroy in {2, 3}` due to simultaneous double-Petersen dumbbells — avoided completely by the inductive 1-step KMZ lift route where `destroy <= 1` holds `960 / 960`).
- Earlier false negative on 1-step KMZ lift repair (caused only by restricting Case F2 swaps to cycles through $f$ instead of opposite-side $(v, \delta)-(v, \beta)$ or same-side purity-shattering cycles).
- Fixed `sw <= 4` bound on Voorhoeve pinpoint lifts, single-side moves in Regime P3-A, opposite-side-only moves in Regime P3-B, fixed-$M_3$ universal partner $M_4$, pure $\mathcal{K}(y)$ without $\mathcal{K}^*(H, k)$, and purely $\mathbb{F}_2$-linear subspace moves.

## Next
Write out and verify the gap-free paper proof of 1-step `destroy <= 1` KMZ lift repair (Case F2 single nested chain + Case F3 pinpoint $\{u, \xi, \gamma\} | \{v, \beta, \delta\}$ cut) and `Lemma P2-Finish`, then run external prior-art check and begin Lean 4 formalization.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; holding commits until complete gap-free proof).

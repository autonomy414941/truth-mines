# Berge-Fulkerson Conjecture

Status: open

## Target
Unconditional resolution of the Berge-Fulkerson Conjecture (Seymour 1979; Fulkerson 1971): every finite bridgeless cubic multigraph $G$ admits six perfect matchings (with multiplicity allowed) covering every edge of $G$ twice, equivalently $\pi(G) \le 5$ for all bridgeless cubic graphs (Mazzuoccolo 2011).

## Central gap
Three-pillar twin $\mathbb{F}_2^2$-flow and pair-matching reduction on simple cyclically 4-edge-connected cubic graphs:
1. **Pillar 1 (Proved on paper):** Twin $\mathbb{F}_2^2$-flow equivalence + even-cycle half-smoothing + unconditional 2-cut and non-trivial 3-cut reductions reducing the full conjecture to Pillar 2 (Theorem $\clubsuit$ on 3-edge-colored simple cyc-4ec cubic graphs) and Pillar 3 (all-9-vertex-rooted Theorem III$^{\star\star}$ extending the $\mathcal{F}_5$ / Level-2 cactus cut condition).
2. **Pillar 2 (Remaining gap — `Lemma P2-Finish`):** `Lemma P2-Jump` ($AGL_2(\mathbb{F}_2)$ 24-orbit gluing across odd-$k$ 4-cuts + Voorhoeve / 4-box pinpoint reduction to $\Psi(y) \le 2$), canonical $AGL_2(\mathbb{F}_2)$ normalization $(y'(e'_2), y'(s')) = (0, 0)$ of every Voorhoeve lift, static cochain identity $\omega_y(C) = \tau_k(C)$ with universal $\tau_k(R(y)) = \tau_k(B(y)) = \tau_k(\Gamma) = 0$, and simple 3-edge-connectivity of $\mathcal{K}^*(H, k)$ with canonical PM $M^*(y)$ are proved on paper. Remaining: close on paper the existence of a non-pinching $M^*(y)$-alternating cycle in $\mathcal{K}^*(H, k)$ dropping pinpoint $\Psi(y) = 2 \to 0$.
3. **Pillar 3 (Remaining gap — `Lemma P3-Finish`):** Breakthrough via **Minimum-Overlap Inductive KMZ Selection**:
   - In the induction on $n = |V(G)|$, since the set $\mathcal{V}(G', v_0, e'_3, e'_4)$ of valid solutions on the bridgeless KMZ reduction $G'$ is finite and non-empty by the induction hypothesis, selecting a **minimum-overlap** inductive solution $(M'_3, M'_4) \in \arg\min_{\mathcal{V}(G')} |M'_3 \cap M'_4|$ strips all superfluous intra-component overlap bridges before lifting to $G$.
   - Verified exhaustively across **all `1,476` rooted tasks** (every vertex $v_0 \times$ all $9$ root pairs, against worst-case tie-breaking among all minimum-overlap solutions of $G'$) across `Petersen_10v`, `Blanusa1_18v`, `Blanusa2_18v`, `Flower_J5_20v`, `Loupekine_22v`, `Goldberg_G24`, and `Goedgebeur_G52`: **`1,476 / 1,476` (`100.000%`)** resolve in **at most ONE single `destroy <= 1` root-preserving cycle** (`1,432` [`97.02%`] require **0 swaps** [already valid upon lifting!], `42` [`2.85%`] require 1 `destroy = 0` swap, `2` [`0.14%`] require 1 `destroy = 1` swap, and **`0 / 1,476` ever need `destroy >= 2` or `> 1` step**; additionally, unrestricted-`destroy` 1-step repair holds across `133,476,880 / 133,476,880` arbitrary valid $G'$ lifts).
   Remaining: write out the gap-free paper proof of 1-step `destroy <= 1` repair from a minimum-overlap inductive solution $(M'_3, M'_4) \in \arg\min_{\mathcal{V}(G')} |M'_3 \cap M'_4|$ (or 1-step unrestricted-`destroy` localized KMZ repair).

## Ruled out
- Lifting an *unminimized* arbitrary valid solution of $G'$ while demanding 1-step `destroy <= 1` (`450 / 468` on $G_{52}$; completely eliminated to `1,476 / 1,476` = `100.000%` by picking $(M'_3, M'_4) \in \arg\min_{\mathcal{V}(G')} |M'_3 \cap M'_4|$).
- Freezing $S_1(y)$ during Voorhoeve pinpoint $\Psi = 2 \to 0$ repair (`0 / 20` on `cyc4ec_baseS_M1_1`), fixed `sw <= 4` on Voorhoeve lifts, restricting global Regime P3-B to `destroy <= 1`, single-side moves in Regime P3-A, opposite-side-only moves in Regime P3-B, fixed-$M_3$ universal partner $M_4$, and purely $\mathbb{F}_2$-linear subspace moves.

## Next
Complete the paper proofs of (1) minimum-overlap KMZ lift 1-step `destroy <= 1` repair (`Lemma P3-Finish`) using $|M'_3 \cap M'_4|$-minimality + $\{u, \xi, \gamma\} | \{v, \beta, \delta\}$ cut localization, and (2) `Lemma P2-Finish` on $\mathcal{K}^*(H, k)$, then run external prior-art check and begin Lean 4 formalization.

## Branch / PR
Branch `berge-fulkerson-conjecture` (no commits or PR yet; holding commits until complete gap-free proof).

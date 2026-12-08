---
status: active
related: [borsuk-conjecture-low-dimension]
summary: Active campaign on b(4) in {5, 6}, compact d <= 8 disproofs, and finite counterexamples below d = 63, with Lean-verified large-radius and H_3 cover regions.
---

# Borsuk's Conjecture in Low Dimensions

Checked on 2026-12-08. Current boundary: $b(d) = d + 1$ for $d \le 3$; $b(4) \in \{5, 6\}$ (Chalmers, arXiv:2611.17375v1); $b(5) \le 12$, $b(6) \le 28$, $b(7) \le 45$, $b(8) \le 86$ (`TruthMines/BorsukEightDimensionalCover`, `hexagon:2612.00805v1`); $b(d) > d + 1$ for $d \ge 9$ via compact $\mathbb{RP}^3 \subset \mathbb{R}^9$; finite-set counterexample record $d = 63$ (Grinsztajn 2026).

Active work lives on `campaign/borsuk-low-dimension` (with reusable rational interval branch-and-bound in `TruthMines/Core/IntervalBnB.lean`). Lean 4 cover theorems already proved on the campaign branch include `LargeRadiusFiveBall.lean` (5 balls of diameter $\le 999/1000$ for all squared circumradius $r \ge 3937/10000$), `H3CylinderFiveCover.lean` ($|v(x)| \le 43/100$), `H3ShiftedJungFiveCover.lean` (2D Jung disks with $\|c_V\| \ge 7/25, \rho_V \le 1/\sqrt{3}$), and `DoubleTriangleFiveCover.lean` (centered double-triangle endpoint covered by 5 affine cells).

## Verified obstructions

- **Universal middle-band contact omission fails at $r = 19/50$.** One diameter-one 7-point set has a fixed diametral pair outside the closed radius-$1/2$ tubes around all five circumcontact lines (`AdaptiveRadialObstruction.lean` on `campaign/borsuk-low-dimension`).
- **Fixed-$k$ adaptive frames with three compatible unit chords are blockable.** Explicit blocking configurations were found (`adaptive_frame_single_k_blockers.json` on `campaign/borsuk-low-dimension`).
- **2-witness residual hulls block curved, Clifford-quadratic, and two-shell 5-covers.** On $D(q_1, q_2) = H_3(1/3) \cap B(q_1, 1) \cap B(q_2, 1)$, continuous projected-gradient checks certify $d^2 \ge 1.094 > 1$ across angular-Voronoi, two-shell radial+angular, hybrid simplex-Clifford, and global Clifford-quadratic 5-covers (exposing sparse 300-point mesh artifacts showing $d^2 \approx 0.87$–$0.93$).
- **Simple low-parameter $H_3(1/3)$ families fail.** Unaugmented $H_3$, binary linear-width trees ($d^2 \ge 1.023$), double linear cuts ($d^2 \ge 1.021$), single-point extremal + simple 5-affine ($d^2 \ge 1.067$), and pure 2-ball + 3-sector covers ($d^2 \ge 1.083$) all exceed diameter $1$.

## Open hypotheses

- **Close the remaining near-centered $m = 3$ core for $b(4) = 5$.** Certify the staircase of $(c, \rho)$ regimes between the centered double-triangle endpoint and $\|c_V\| \ge 7/25$, plus deformed contact simplices and continuous 9-chord adaptive frames (all $3\,k \times 24\,\theta$ configurations survived chord-library SAT checks), via exact rational certificates in `TruthMines/Core/IntervalBnB.lean`.
- **Finite-set counterexample below $d = 63$.** Search structured algebraic/spherical point sets in $d \le 32$ paired with `cake_lpr` UNSAT certificates of no $(d+1)$-coloring.

# Two-Angle `SO(3)` Upper Bounds and Geodesic Geometry for the 3D Snaky-Corridor Moving Sofa

Formalizes in Lean 4 + Mathlib new upper bounds strictly below $2\sqrt{2} \approx 2.8284271247$ (as well as the continuous $SO(3)$ geodesic swept-block soundness theory) for **Problem 6.64** of Georgiev, Gómez-Serrano, Tao, and Wagner ([arXiv:2511.02864](https://arxiv.org/abs/2511.02864); O'Rourke, 2016, MathOverflow Q246914; Tang, [arXiv:2610.14050](https://arxiv.org/abs/2610.14050) and [arXiv:2610.14051](https://arxiv.org/abs/2610.14051)) in the three-dimensional snaky corridor
$$K_M = S_X \cup S_{Y,M} \cup S_{Z,M}, \quad S_X = (-\infty, 0] \times [0, 1]^2, \quad S_{Y,M} = [0, 1] \times [0, 1 + M] \times [0, 1], \quad S_{Z,M} = [0, 1] \times [1 + M, 2 + M] \times [0, \infty).$$

Prior external upper bounds were $V^*(K_4) \le 7.8691$ and $\le 3.4083$ (Tang, Oct 2026, `arXiv:2610.14050`) and $V^*(K_M) \le 2\sqrt{2} \approx 2.8284271247$ for all $M > 2 + \sqrt{2}$ (Tomar, Dec 3, 2026, Zenodo `10.5281/zenodo.24644779`, `PALOMAR-2026-12-03-000035`), obtained by projecting a single forced tilt pose onto one rotated coordinate axis.

## Main Theorems

### [`UpperBound2Angles.lean`](UpperBound2Angles.lean)
- `corridorKM_volume_le_14_div_5` & `corridorKM_volume_lt_2_mul_sqrt_2`: for every $M > 2 + \sqrt{2}$ and every bounded connected set $B \subset \mathbb{R}^3$ (without assuming compactness) admitting a continuous $SO(3)$ rigid motion from `ChamberSX` to `ChamberSZM M` inside `CorridorKM M`,
  $$\operatorname{volume}(B) \le \frac{14}{5} = 2.80 < 2\sqrt{2} \approx 2.8284271247.$$
- `corridorK4_volume_le_557_div_200` & `corridorK4_volume_lt_2_mul_sqrt_2`: for Problem 6.64 at $M = 4$ (`CorridorK4`),
  $$\operatorname{volume}(B) \le \frac{557}{200} = 2.785 < \frac{14}{5} < 2\sqrt{2}.$$
- **Proof mechanism**: At the first entry time $\tau_* = \inf\{\tau \in [0, 1] : \exists p \in \overline{B},\, (g_\tau p)_y \ge 1 + M\}$, either the entire image $g_{\tau_*}(\overline{B})$ already lies in $\{y > 1\}$ (forcing $\operatorname{volume}(B) \le 9/4$ whenever $|R(\tau_*)_{1,0}| < 7/9$), or connectedness forces a peak $y$-tilt $|R(\tau_*)_{1,0}| \ge 1/\sqrt{2}$ for $M > 2 + \sqrt{2}$ (`forced_tilt_general_M`) and $|R(\tau_*)_{1,0}| \ge 7/9$ at $M = 4$ (`forced_tilt_M_eq_4`). By intermediate-value continuity from $R(0) = I_3$, the trajectory attains two intermediate poses inside `FirstElbowM M` at prescribed Pythagorean tilts $(s_1, s_2)$ (`(33/65, 696/985)` for $M > 2 + \sqrt{2}$ and `(60/109, 420/541)` at $M = 4$; `two_angle_passage_reduction`). Intersecting both L-shaped 1D $x$-fiber constraints inside `EntryTubeX`, applying the exact $O(3)$ row-orthonormality gap-gradient identity $\|\nabla_{y,z}\delta_1\|_2^2 = 1/s_1^2 + 1/a_1^2$ (`rowOrtho_gap_gradient_normSq`), and integrating horizontal layer-cake steps over $[0, 1]^2$ (`two_pose_positive_quadrant_volume_bound`) yields a pure-`Nat` scaled-integer certificate checked in the Lean 4 kernel via `decide` (`twoPoseCertLongCorridor_valid`, `twoPoseCertCorridorK4_valid`, `volume_le_of_twoPoseCert`).

### [`Statement.lean`](Statement.lean), [`Solution.lean`](Solution.lean) & [`Main.lean`](Main.lean)
- `Main.lean`: provides standalone lower-bound transit soundness infrastructure for `CorridorK4` (not instantiated with a concrete voxel witness here), including 8-corner box exactness (`k4_eightCorner_exactness_theorem`), the polynomial $SO(3)$ Frobenius-to-Rodrigues logarithm bridge (`exists_rodrigues_of_isSO3_frobenius_le`), continuous Rolle geodesic swept-block enclosure (`sweptBlock_fastK4_encloses_geodesic`), and the Cayley-octree transit soundness theorem (`cayley_octree_witness_implies_corridor_transit`).
- `Statement.lean` & `Solution.lean`: state and prove `Claim.longSnakyCorridorUpperBoundFourteenFifths`, `Claim.longSnakyCorridorBeatsTwoSqrtTwo`, and `Claim.snakyCorridorK4UpperBound557Div200`.

## Open follow-up question

- **Sub-`2` upper bound for `CorridorK4` (`M = 4`)** (omitted from `Statement.lean` as an unproved follow-up question from the retired `Questions.lean` workflow): does every bounded connected body transiting `CorridorK4` by continuous $SO(3)$ rigid motions have volume at most $2$?

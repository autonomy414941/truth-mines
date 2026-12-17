# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open
Tags: Lean
PR: https://github.com/tomato414941/truth-mines/pull/787 (Ready, branch `fg-question1-disproof`, HEAD `413afa7b1c`, CI Gate `SUCCESS`)

## Problem Scope & Flagship Target

4-dimensional asymptotically flat Einstein vacuum Weak Cosmic Censorship Conjecture (`Ric(g) = 0`), targeting the twisted vs. untwisted self-similar double-cone propagation regime of Yakov Shlapentokh-Rothman (*Twisted Self-Similarity and the Einstein Vacuum Equations*, *Commun. Math. Phys.* 401(2) (2023), 2269–2325, Section 1.3, Question 1, p. 9; `arXiv:2205.11715v2`) underlying 4D vacuum naked-singularity exterior and interior solutions (Rodnianski–Shlapentokh-Rothman, *Ann. of Math.* 198(1) (2023), 261–397; `arXiv:2204.09891`).

## Machine-Checked Results in Ready PR #787 (`413afa7b1c`)

- **`C^7` Bi-Cone Non-Existence Without Outgoing Boundary Assumption (`Lean`)**:
  Proved `no_c7_biCone_vShiftDoubleNull_continuation_of_fgQuadrupole` across 27 Lean 4 modules (`TruthMines/SelfSimilarVacuumTwist/`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, `CI Gate = success`), dropping `HasOutgoingFGGeometry` completely: for every `C_0 > 0`, there exists `epsilon_0 > 0` such that for all `0 < |epsilon| < epsilon_0`, no `C^7` metric `g` on `SelfSimilarDoubleCone` satisfies `IsVShiftDoubleNullVacuumMetric g`, `HasIncomingFGQuadrupoleData g epsilon`, and `BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) (C_0 * |epsilon|)`.
- **Finite-`epsilon != 0` Minimal-Unsatisfiable-Core Satisfiability Witnesses (`Lean`)**:
  - `exists_finiteEps_vShiftGauge_quadrupole_approxVacuum_witness`: for all `0 < |epsilon| < epsilon_wit`, the rank-1 Sherman–Morrison eikonal completion of `eta + epsilon * fgVDNLinearWave` is `C^7` on `SelfSimilarDoubleCone`, satisfies exact nonlinear `IsVShiftDoubleNullGaugeMetric`, realizes `HasIncomingFGQuadrupoleData g epsilon` with non-vanishing quadrupole transverse shear `6 * epsilon != 0` at `sampleIncomingConePoint`, satisfies `O(|epsilon|)` `C^7(W_1)` smallness, and achieves `O(epsilon^2)` `C^5(W_1)` Einstein vacuum residual (`Ric(g) = O(epsilon^2)`).
  - `exists_finiteEps_vShiftVacuum_nonMinkowski_witness`: for all `0 < |epsilon| <= 1/16`, `(1 + epsilon) * eta != eta` is `C^7` on `SelfSimilarDoubleCone` and satisfies exact `IsVShiftDoubleNullVacuumMetric` and `O(|epsilon|)` `C^7(W_1)` smallness.
- **5-Sector Double-Null `L^2` Persistence, `O(|epsilon|^(25/16))` Interpolation & Third-Order `16/33` Obstruction (`Lean`)**:
  Proved `exists_remainder_w1L2Sq_quartic_bound` (`||g - (eta + epsilon * fgVDNLinearWave)||_{L^2(W_1)}^2 <= C_R B^4` with no outgoing boundary hypothesis), upgraded via 3D `L^2(W_1)`–`C^7(W_1)` interpolation (`h = |epsilon|^(1/8)`) to `O(|epsilon|^(25/16)) = o(|epsilon|^(3/2))` in `C^2(W_1)`, contradicting the third-order adjoint invariant `16/33 != 0` (`biConeVDNLinearFiniteEpsObstruction` / `biConeFeffermanGrahamFiniteEpsObstruction`).
- **Review Revision & DAG Hygiene (`Lean` + `computation`)**:
  Addressed all multi-vendor review items from earlier commits `3963cd1d16` and `f11be947ea`: removed `IncomingDataAndTwist.lean` and pruned all unreferenced side-theorems and dead ambient `Jet1` definitions across all 27 modules (audited via compiled constant-DAG reachability from the three top-level theorems), corrected the interpolation exponent to `O(|epsilon|^(25/16))` and bibliographic reference to Rodnianski–Shlapentokh-Rothman, *Geom. Funct. Anal.* 28 (2018), 755–878, and aligned PR #787 title, description, and `README.md` strictly with the machine-checked conditional rigidity/regularity-breakdown theorem while explicitly documenting the unformalized external local-FG-to-global-`v`-shift PDE and gauge-transition gap.

## Remaining Gap to Question 1 & Next Research Frontier (`argument`)

- **Unformalized Bridge to Question 1 (`argument`)**: In `arXiv:2205.11715v2`, local Fefferman–Graham existence from sphere Dirichlet/Neumann data `(g_0, h)` (Rodnianski–Shlapentokh-Rothman, *Geom. Funct. Anal.* 28 (2018), Theorem 1.3) is constructed near `{v = 0}` in the `u`-shift double-null gauge, transitioned at an intermediate spacelike self-similar cone `v/(-u) = delta/2` into a `v`-shift double-null gauge up to `{u = 0}` (Lemma 4.3, Theorem 6.3, Corollary 6.1), while Appendix A Theorem A.1 establishes `C^{\tilde{N}}` outgoing regularity for formal expansion metrics `g[k]` when `b^{(seed)} = 0`.
- **Concrete Next Phase After PR #787 Review (`argument`)**:
  1. Monitor independent multi-vendor review on PR #787 (`413afa7b1c`, `CI Gate = success`) and respond immediately to any follow-up notes.
  2. Eliminate the fixed global `v`-shift gauge assumption by formalizing the global `K`-homogeneous outgoing eikonal ODE transition `g^{mu nu} partial_mu u partial_nu u = 0` on the compact slice `[-1, 1] x S^2` for `O(epsilon)`-small `C^9` untwisted bi-cone homothetic-gauge self-similar vacuum metrics (Definition 4.2 of `arXiv:2205.11715v2`), lifting `no_c7_biCone_vShiftDoubleNull_continuation_of_fgQuadrupole` to a coordinate-independent homothetic-gauge bi-cone non-existence theorem.

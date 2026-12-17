# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open
Tags: Lean, computation, argument
PR: none active (closed PR #787 `413afa7b1c` and PR #578 preserved on `fork/fg-question1-disproof`)

## Problem Scope & Flagship Target

4-dimensional asymptotically flat Einstein vacuum Weak Cosmic Censorship Conjecture (`Ric(g) = 0`, Value `86`, Difficulty `D` in `reference/open-problems.md`), covering future null infinity completeness criteria, trapped-surface formation vs. naked-singularity interiors/exteriors, and self-similar / axisymmetric 4D Einstein vacuum regimes.

## Preserved Machine-Checked Assets on `fork/fg-question1-disproof` (`413afa7b1c`)

- **27-Module `TruthMines/SelfSimilarVacuumTwist/` Build (`Lean`)**:
  Compiled cleanly with zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, and `CI Gate = success` on commit `413afa7b1c`:
  - `no_c7_biCone_vShiftDoubleNull_continuation_of_fgQuadrupole`: proves that no `C^7` metric `g` on `SelfSimilarDoubleCone` satisfies `IsVShiftDoubleNullVacuumMetric g`, `HasIncomingFGQuadrupoleData g epsilon`, and `O(|epsilon|)` `C^7(W_1)` smallness for `0 < |epsilon| < epsilon_0` (dropping any outgoing FG hypothesis via 5-sector double-null `L^2(W_1)` persistence `O(B^4)` + 3D `L^2`–`C^7` interpolation `O(|epsilon|^(25/16))` + third-order `16/33 != 0` multivariable IBP invariant).
  - `exists_finiteEps_vShiftGauge_quadrupole_approxVacuum_witness` (Sherman–Morrison eikonal witness with exact `v`-shift double-null gauge, exact quadrupole incoming data `6 * epsilon != 0`, and `Ric(g) = O(epsilon^2)`) and `exists_finiteEps_vShiftVacuum_nonMinkowski_witness` (`(1 + epsilon) * eta`).

## Ruled-Out Approaches & Review Diagnostics (`argument`)

- **PR #787 Closed by Multi-Vendor Adjudication (`2026-12-17T17:38:57Z`, `CLOSE`) (`argument`)**:
  1. *Unbridged repository-defined proxy class (`AGENTS.md:5`, `REVIEW.md` items 2–3)*: Without formalizing the `[RSR18]` local Fefferman–Graham vacuum existence theorem (`Geom. Funct. Anal.` 28 (2018), Theorem 1.3), interior propagation to `{u = 0}` (`Theorem 6.3` / `Corollary 6.1` of `arXiv:2205.11715v2`), and the outgoing gauge transition (`Theorem 6.2`, stated without proof on p. 8 of `arXiv:2205.11715v2`; Appendix A `Theorem A.1` applies only to formal expansion truncations `g[k]`), a conditional non-existence theorem on `IsVShiftDoubleNullVacuumMetric` does not resolve Question 1 unconditionally.
  2. *Non-flat exact vacuum (`Ric(g) = 0`) witness gap*: `(1 + epsilon) * eta` is isometric to Minkowski and has zero incoming quadrupole shear, while the Sherman–Morrison completion has `Ric(g) = O(epsilon^2)`. Without an exact `Ric(g) = 0` existence proof up to `{u = 0}` for `epsilon != 0` quadrupole data, universal non-existence on a fixed global `v`-shift gauge is vulnerable to overdetermined-gauge vacuity.
  3. *Why naive Cauchy–Kowalewski power series at `{v = 0}` cannot bypass `[RSR18]` (`argument`)*: Even for polynomial (`l = 2, m = 0`) sphere data on `{v = 0}`, each radial integration step `int_0^rho drho'` gains `1/k` while `Delta_{S^2}` at harmonic degree `l ~ 2k` multiplies by `l(l+1) ~ 4k^2`, producing Gevrey-2 factorial growth `4^k k!`. Thus local exact vacuum existence from `{v = 0}` genuinely requires full hyperbolic double-null energy + commuted Bianchi PDE estimates (`[RSR18]`, 124 pp.), making an unbridged proxy resubmission of `SelfSimilarVacuumTwist` a dead end.
  4. *Constant-DAG audit lesson (`computation`)*: Lean 4 `Name.isInternalDetail` returns `true` on `_private.<Module>...` declarations; future constant-DAG reachability checks must never filter by `!cname.isInternalDetail` so unreferenced `private` helpers are also caught.

## Active Investigation (`argument`)

- Conducting primary-literature survey on 4D Einstein vacuum Weak Cosmic Censorship (starting with Y. Shlapentokh-Rothman's 2025 survey `Comptes Rendus. Mecanique` 353 (2025), 379–410, `arXiv:2101.02687`, `arXiv:2506.16117`, and exact 4D Einstein vacuum / initial-data open conjectures) to identify a self-contained, non-vacuous open problem or sharp conjecture advance where genuine exact `Ric(g) = 0` vacuum solutions (or exact vacuum constraint data) are constructed and verified end-to-end in Lean 4 without unformalized external PDE bridges.

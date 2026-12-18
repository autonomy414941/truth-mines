# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open
Tags: Lean, computation, argument
PR: https://github.com/tomato414941/truth-mines/pull/808 (Ready PR #808 `c1a6b8ac8d`, `CI Gate = pass`; earlier closed PR #787 `413afa7b1c` and PR #578 preserved on `fork/fg-question1-disproof`)

## Problem Scope & Flagship Target

4-dimensional asymptotically flat Einstein vacuum Weak Cosmic Censorship Conjecture (`Ric(g) = 0`, Value `86`, Difficulty `D` in `reference/open-problems.md`), covering future null infinity completeness criteria, scale-critical 3D Einstein vacuum trapped-surface formation/non-existence thresholds, and self-similar / axisymmetric 4D Einstein vacuum naked-singularity vs. interior regimes.

## Active Ready PR #808 (`c1a6b8ac8d`, `CI Gate = pass`): Scale-Critical 3D Einstein Vacuum Trapped-Surface Non-Existence & `H^{3/2}` `L^infty` Sharpness (`Lean`, `argument`)

- **Target External Question**: Advances the non-symmetric scale-critical 3D Einstein vacuum `H^{3/2} x H^{1/2}` trapped-surface question posed by Jonathan Luk and Georgios Moschidis, *On the non-existence of trapped surfaces under low-regularity bounds*, *Pure Appl. Math. Q.* **20** (2024), no. 4, 1511–1531 (`arXiv:2204.09855v3`, Abstract & Section 1, pp. 2–3; see also J. Luk, *Proc. ICM* 2022, and Y. Shlapentokh-Rothman, *C. R. Mecanique* **353** (2025)).
- **6-Module Lean 4 Package `TruthMines/VacuumTrappedSurfaces/` (11,012 lines across 7 files, `0` `sorry`, axioms `[propext, Classical.choice, Quot.sound]`, 100% constant-DAG reachability including `_private.` declarations)**:
  1. `Defs.lean`: nonlinear 3D Einstein vacuum constraints `SatisfiesVacuumConstraints3`, `ClosedSurface3`, `meanCurvature3`, `surfaceTrace3`, and `IsTrappedSurface3`.
  2. `CompensatedIdentities.lean`: `div_harmonicVec3_eq_scalarCurvature_add`, `momentumFlux3_normal_contraction`, `div_momentumFlux3_eq`, universal normal-derivative cancellation `compensatedNormalForm3_normal_eq_zero`, `christoffel_normal_compensated_eq`, and divergence-free `curlGrad3_div_eq_zero`.
  3. `VacuumWitnesses.lean`: global smooth non-flat, non-spherically-symmetric `H^2 x R` horospherical-product 3D vacuum family `(horoVacuumMetric3 alpha, horoVacuumExtrinsic3 alpha)` (`Ric(0) = diag(-alpha^2, -alpha^2, 0) != 0`), small-data ball witness `horoVacuum_small_on_ball`, and explicit trapped closed 2-surface `isTrappedSurface3_horoTrappedSphere3` at `alpha = 1`.
  4. `SobolevEndpoint.lean`: fractional Sobolev spaces `MemDotH12_3`, `MemDotH32_3`, `MemH12_3`, `MemH32_3` on `R^3` and dyadic Littlewood–Paley / Schur-test proofs of `endpoint_sobolev_dotH12_to_L3` (`dotH^{1/2}(R^3) -> L^3(R^3)`) and `endpoint_sobolev_grad_dotH32_to_L3` (`nabla : dotH^{3/2}(R^3) -> L^3(R^3)`).
  5. `CapacitarySharpness.lean`: dyadic Gaussian diffeomorphism pullback vacuum metrics `capacitaryVacuumMetric3 N a` (`Ric = 0`, `k = 0`) with `||g_{N,a} - e||_{H^{3/2}(R^3)}^2 <= C_cap (N a^2 + N^3 a^4)` and `g_{N,a}(0) = (1 + N a)^2 I_3`, proving `capacitary_vacuum_h32_unbounded_metric` and `capacitary_vacuum_h32_inverse_degeneration`.
  6. `Main.lean` (7 headline theorems):
     - `no_trapped_surface_vacuum_w13_l3`: scale-critical `(L^infty(Omega) \cap dotW^{1,3}(Omega)) x L^3(Omega)` trapped-surface non-existence without symmetry for arbitrary-genus compact `C^2` closed 2-surfaces satisfying `UniformC2DomainSurface3 S Omega Lambda` (zero convexity / star-shapedness assumptions).
     - `no_trapped_surface_vacuum_dotH32_dotH12` and `no_trapped_surface_vacuum_h32_h12`: scale-critical `(L^infty(R^3) \cap dotH^{3/2}(R^3)) x dotH^{1/2}(R^3)` and `(L^infty(R^3) \cap H^{3/2}(R^3)) x H^{1/2}(R^3)` trapped-surface non-existence without symmetry.
     - `no_trapped_roundSphere_vacuum_dotH32_dotH12` and `no_trapped_roundSphere_vacuum_h32_h12`: all-centers, all-radii trapped round 2-sphere exclusion across all `x_0 in R^3` and `R > 0` under a single universal threshold `vacuumH32Threshold3 roundSphereShapeConst3 > 0` (`uniformC2DomainSurface3_roundSphere3`).
     - `sharpness_linfty_hypothesis_vacuum_h32`: global `C^infty(R^3)` 3D vacuum `H^{3/2}(R^3)` sharpness of pointwise `L^infty` metric ellipticity (both unbounded metric blow-up and uniform-upper-bounded inverse-metric degeneration `(g(0)^{-1})_{00} > M`).
     - `nonflat_small_and_trapped_vacuum_witnesses3`: non-flat small-data and large-data trapped 3D vacuum witnesses.
- **Remaining Open Frontiers Beyond PR #808**:
  1. In Luk–Moschidis's 3D scale-critical `H^{3/2} x H^{1/2}` problem: removing the collar-shape parameter `Lambda` (`Lambda -> infty` across arbitrarily pinched/rough surfaces under a `Lambda`-independent threshold) and/or establishing an intrinsic global elliptic coordinate gauge theorem deriving `||g - e||_{L^infty} << 1` from coordinate-invariant `H^{3/2} x H^{1/2}` data without symmetry.
  2. Full 4D asymptotically flat Einstein vacuum Weak Cosmic Censorship Conjecture (`Ric(g) = 0`).

## Preserved Machine-Checked Assets on `fork/fg-question1-disproof` (`413afa7b1c`) & Ruled-Out Approaches

- **27-Module `TruthMines/SelfSimilarVacuumTwist/` Build (`Lean`)**:
  Compiled cleanly with zero `sorry` and `CI Gate = success` on `413afa7b1c` (`no_c7_biCone_vShiftDoubleNull_continuation_of_fgQuadrupole` + approximate/conformal witnesses).
- **PR #787 Review Diagnostics (`2026-12-17T17:38:57Z`, `CLOSE`) (`argument`, `computation`)**:
  1. Conditional non-existence on repository-defined `IsVShiftDoubleNullVacuumMetric` without formalizing `[RSR18]` Theorem 1.3 + `[RSR23]` Theorems 6.2–6.3 does not resolve `[RSR23]` Question 1 unconditionally (`AGENTS.md:5`, `REVIEW.md` items 2–3).
  2. Exact SymPy compactified FG normal-form computation (`t = r(1 - sigma), rho = 2 sigma / (1 - sigma)`) proved `A^(3)_2(sigma)` develops a pole `-302656 / (3274425 * (1 - sigma))` at `sigma = 1` (`{u = 0}`), confirming Fuchsian Cauchy–Kowalewski breaks down at `{u = 0}` due to `alpha_bar notin L^2` and the `(-u)^(1 - 2 kappa)` twist.
  3. Lean 4 `Name.isInternalDetail` returns `true` on `_private.<Module>...` declarations; constant-DAG reachability checks must never filter by `!cname.isInternalDetail`.

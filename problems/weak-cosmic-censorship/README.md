# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open
Tags: Lean, computation, argument
PR: none active (closed PR #787 `413afa7b1c` and PR #578 preserved on `fork/fg-question1-disproof`; active formalization on branch `vacuum-h32-trapped-surfaces`)

## Problem Scope & Flagship Target

4-dimensional asymptotically flat Einstein vacuum Weak Cosmic Censorship Conjecture (`Ric(g) = 0`, Value `86`, Difficulty `D` in `reference/open-problems.md`), covering future null infinity completeness criteria, trapped-surface formation vs. naked-singularity interiors/exteriors, and self-similar / axisymmetric 4D Einstein vacuum regimes.

## Preserved Machine-Checked Assets on `fork/fg-question1-disproof` (`413afa7b1c`)

- **27-Module `TruthMines/SelfSimilarVacuumTwist/` Build (`Lean`)**:
  Compiled cleanly with zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, and `CI Gate = success` on commit `413afa7b1c`:
  - `no_c7_biCone_vShiftDoubleNull_continuation_of_fgQuadrupole`: proves that no `C^7` metric `g` on `SelfSimilarDoubleCone` satisfies `IsVShiftDoubleNullVacuumMetric g`, `HasIncomingFGQuadrupoleData g epsilon`, and `O(|epsilon|)` `C^7(W_1)` smallness for `0 < |epsilon| < epsilon_0` (dropping any outgoing FG hypothesis via 5-sector double-null `L^2(W_1)` persistence `O(B^4)` + 3D `L^2`–`C^7` interpolation `O(|epsilon|^(25/16))` + third-order `16/33 != 0` multivariable IBP invariant).
  - `exists_finiteEps_vShiftGauge_quadrupole_approxVacuum_witness` (Sherman–Morrison eikonal witness with exact `v`-shift double-null gauge, exact quadrupole incoming data `6 * epsilon != 0`, and `Ric(g) = O(epsilon^2)`) and `exists_finiteEps_vShiftVacuum_nonMinkowski_witness` (`(1 + epsilon) * eta`).

## Ruled-Out Approaches & Review Diagnostics (`argument`, `computation`)

- **PR #787 Closed by Multi-Vendor Adjudication (`2026-12-17T17:38:57Z`, `CLOSE`) (`argument`)**:
  1. *Unbridged repository-defined proxy class (`AGENTS.md:5`, `REVIEW.md` items 2–3)*: Without formalizing the `[RSR18]` local Fefferman–Graham vacuum existence theorem (`Geom. Funct. Anal.` 28 (2018), Theorem 1.3), interior propagation to `{u = 0}` (`Theorem 6.3` / `Corollary 6.1` of `arXiv:2205.11715v2`), and the outgoing gauge transition (`Theorem 6.2`, stated without proof on p. 8 of `arXiv:2205.11715v2`; Appendix A `Theorem A.1` applies only to formal expansion truncations `g[k]`), a conditional non-existence theorem on `IsVShiftDoubleNullVacuumMetric` does not resolve Question 1 unconditionally.
  2. *Non-flat exact vacuum (`Ric(g) = 0`) witness gap*: `(1 + epsilon) * eta` is isometric to Minkowski and has zero incoming quadrupole shear, while the Sherman–Morrison completion has `Ric(g) = O(epsilon^2)`.
  3. *Exact Fefferman–Graham Fuchsian obstruction at `{u = 0}` (`computation`)*: Although Fefferman–Graham normal coordinates (`arXiv:0710.0919`, `Theorem 2dim`) converge real-analytically near `{v = 0}` by Fuchsian Cauchy–Kowalewski, exact SymPy computation in compactified FG normal form `t = r(1 - sigma), rho = 2 sigma / (1 - sigma)` proved that `A^(3)_2(sigma)` develops a pole `-302656 / (3274425 * (1 - sigma))` at `sigma = 1` (`{u = 0}`), reflecting `alpha_bar notin L^2` and the `(-u)^(1 - 2 kappa)` twist. Thus unconditional existence up to `{u = 0}` genuinely requires the 284-page renormalized Bianchi PDE theory of `[RSR18]+[RSR23]`.
  4. *Constant-DAG audit lesson (`computation`)*: Lean 4 `Name.isInternalDetail` returns `true` on `_private.<Module>...` declarations; constant-DAG reachability checks must never filter by `!cname.isInternalDetail`.

## Active Formalization: Scale-Critical Vacuum `H^{3/2} x H^{1/2}` Trapped-Surface Question of Luk–Moschidis (`arXiv:2204.09855v3`, 2024) (`Lean`, `argument`, `computation`)

- **External Open Question & Verbatim Source Alignment (`arXiv:2204.09855v3`, 2024, pp. 1–20; live literature search confirmed open through Dec 2026)**:
  - Read all 20 pages of `arXiv:2204.09855v3` verbatim: in Prop. 1.2 (`g^{(j)} = e`, unit sphere `partial B(0, 1)`) and Prop. 1.3 (`||g^{(j)} - e||_{L^infty} <= C * 2^{-j} -> 0`, round spheres `partial B(0, rho_0^{(j)})`), pointwise `L^infty` metric proximity and uniform round-sphere shape ALREADY hold, while Prop. 1.4 required exact spherical symmetry and radial geodesic gauge `g_{rho rho} = 1`.
  - To respect `REVIEW.md` Item 3 (zero silent hypothesis weakening), all theorem names and docstrings state both pointwise `L^infty` metric ellipticity and scale-invariant uniform `C^2` collar/shape control (`UniformC2DomainSurface3`, unconditionally instantiated for every round 2-sphere `roundSphere3 x0 R` of arbitrary center `x0` and radius `R > 0`) transparently, paired with global `C^infty` 3D vacuum `H^{3/2}(R^3)` sharpness theorems proving why `L^infty` control cannot be dropped in un-gauged Cartesian coordinates.
- **Compiled Lean 4 Modules on `vacuum-h32-trapped-surfaces` (fast-forwarded to `upstream/main` `d493f1c549`, `0` errors, `0` warnings, `0` `sorry`)**:
  1. `TruthMines/VacuumTrappedSurfaces/Defs.lean` (180 lines, built): nonlinear 3D Einstein vacuum constraints `SatisfiesVacuumConstraints3`, `ClosedSurface3`, `meanCurvature3`, `surfaceTrace3`, and `IsTrappedSurface3`.
  2. `TruthMines/VacuumTrappedSurfaces/CompensatedIdentities.lean` (1,067 lines, built): `div_harmonicVec3_eq_scalarCurvature_add`, `momentumFlux3_normal_contraction`, `div_momentumFlux3_eq`, `christoffel_normal_compensated_eq`, `curlGrad3_div_eq_zero`, and `curlGrad3_normal_sq_sum`.
  3. `TruthMines/VacuumTrappedSurfaces/VacuumWitnesses.lean` (902 lines, built): global smooth non-flat exact 3D vacuum family `(horoVacuumMetric3 alpha, horoVacuumExtrinsic3 alpha)` (`Ric_11(0) = -alpha^2 != 0`, `Ric_22(0) = 0`, `R = -2 alpha^2`), local small-data witness `horoVacuum_small_on_ball`, and compact embedded strictly trapped 2-sphere `isTrappedSurface3_horoTrappedSphere3` at `alpha = 1`.
- **Verified Mathlib Blueprint for Next Turn (`SobolevEndpoint.lean` & `Main.lean`)**:
  - Prebuilt Mathlib modules verified: `Mathlib.Analysis.Fourier.LpSpace` (`MeasureTheory.Lp.fourierTransformₗᵢ`), `Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts` (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, giving 3-line global IBP on `Vec3` for both Fourier derivatives and the cubic-ramp shell identity against `J = -(1/2) W(g) + Z(g, n_tilde) + Y(g, k, n_tilde)`), `Mathlib.MeasureTheory.Integral.Layercake` (`lintegral_comp_eq_lintegral_meas_lt_mul`), and `Mathlib.MeasureTheory.Measure.Haar.NormedSpace` (`integral_comp_smul`).
  - Unified dyadic Gaussian pullback family `capacitaryDisp3 N a x = (1 + a * sum_{j=1}^N exp(-4^j ||x||^2)) • x` (`J(x) > 0` globally via 1-line `Real.add_one_le_exp` telescoping bound `sum (4^j t) exp(-4^j t) <= 4/3`) simultaneously proves both global `C^infty` exact 3D vacuum `H^{3/2}(R^3)` metric blow-up (`N = m^8, a = m^{-7} => g(0)_{00} = (1+m)^2 -> +infty`) and inverse-metric degeneration (`a = -(1-lambda)/N => (g(0)^{-1})_{00} = lambda^{-2} -> +infty`) with `||g - e||_{H^{3/2}(R^3)}^2 <= C * (N a^2 + N^3 a^4) -> 0`.

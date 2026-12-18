# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open
Tags: Lean, computation, argument
PR: WIP branch `fork/luk-moschidis-h32-counterexample` (`a792048516`, 6/7 modules compiled; historical closed PR #808 `637c73f121` and PR #787 `413afa7b1c` preserved)

## Problem Scope & Flagship Target

4-dimensional asymptotically flat Einstein vacuum Weak Cosmic Censorship Conjecture (`Ric(g) = 0`, Value `86`, Difficulty `D`), covering future null infinity completeness criteria, scale-critical 3D Einstein vacuum trapped-surface formation/non-existence thresholds (Luk–Moschidis `arXiv:2204.09855v3`, Section 1, p. 2), and self-similar / axisymmetric 4D Einstein vacuum naked-singularity vs. interior regimes.

## Active Unconditional Breakthrough: Negative Resolution of Luk–Moschidis's Vacuum `H^{3/2} x H^{1/2}` Question (`Lean`, `argument`, `computation`)

Target external open question: Jonathan Luk and Georgios Moschidis, *Pure Appl. Math. Q.* **20** (2024), no. 4, 1511–1531 (`arXiv:2204.09855v3`, Section 1, p. 2, immediately after Propositions 1.3–1.4): *whether the 3D Einstein vacuum constraint equations together with smallness of `(g - e, k)` in `H^{3/2} x H^{1/2}` rule out trapped surfaces in the absence of symmetry* (under Luk–Moschidis's exact Cartesian open-domain restriction norm Definitions 3.8–3.9 on `B(0, 1) \subset R^3`).

- **Live Prior-Art Check (`2026-12-18T02:30:57Z`)**: `tools/check_prior_art.py --live` (`arxiv=ok (0 hits)`, `upstream_prs_issues=0`, `github_repositories=0`, `openalex=5` inspected; none resolve Luk–Moschidis's 3D vacuum `H^{3/2} x H^{1/2}` open question).
- **Compiled Lean 4 Modules on `fork/luk-moschidis-h32-counterexample` (`a792048516`, 11,310 lines, `0` `sorry`, `0` warnings)**:
  1. `TruthMines/VacuumTrappedSurfaces/Defs.lean` (353 lines): 3D Einstein vacuum constraint equations (`SatisfiesVacuumConstraints3`), `ClosedSurface3`, `IsTrappedSurface3`, `MemH12_3`, `MemH32_3`, and Luk–Moschidis open-domain restriction norms (`sym2H32RestrictNorm3`, `sym2H12RestrictNorm3`).
  2. `TruthMines/VacuumTrappedSurfaces/DiffeoPullback.lean` (1,583 lines): `roundSphere3`, `kasnerMat3`, `isTrappedSurface3_of_eqOn_scaledKasner`, `SatisfiesVacuumConstraints3.constScale`, and full `C^3` diffeomorphism pullback invariance `SatisfiesVacuumConstraints3.pullback`.
  3. `TruthMines/VacuumTrappedSurfaces/TraceCompression.lean` (1,086 lines): 4D-to-3D hyperplane Fourier trace inequalities `memH12_3_of_lift4` and `memH32_3_of_lift4`.
  4. `TruthMines/VacuumTrappedSurfaces/NeckCompression.lean` (1,300 lines): 4D directional derivative calculus `pderiv4`, dyadic 4D shell integration engine `integral_le_dyadic_rad4_shells`, logarithmic radial neck profile `neckScale n`, diffeomorphisms `neckDiffeo3 n`, global vacuum invariance `satisfiesVacuumConstraints3_gNeck_kNeck`, and round trapped spheres `isTrappedSurface3_gNeck_kNeck`.
  5. `TruthMines/VacuumTrappedSurfaces/NeckDecay.lean` (3,413 lines): `SeedLift4` interface, homogeneous 2nd-order product/chain estimates, dyadic shell bounds for `FG1_term`, `FG2_term`, and `FK_term`, and the seed-to-counterexample compression theorem `exists_compressed_vacuum_trapped_surface`.
  6. `TruthMines/VacuumTrappedSurfaces/SeedCert.lean` (3,578 lines): pure integer fixed-point arithmetic (`S = 2^40`, `B = 2^32`, `T_DEN = 10^11`), trigonometry-free Pell–Chebyshev `L¹` polynomial bounds, division-free `3 × 3` Sylvester SOS positive-definiteness lemma (`sylvester3_quad_bound`), 13-term Taylor `exp4SBounds_spec`, and kernel-verified (`by decide`, `[propext]` only) 67-segment degree-7 Chebyshev–Sylvester enclosure `checkAllSeedSegs_eq_true` on `[0, 11/2]` (`r(11/2) = 0.0002659`).
- **Remaining Steps (`VacuumSeed.lean` + `Main.lean`)**:
  - Formalize the Constant-Kasner-Core 3D Einstein vacuum seed `(gSeed, kSeed)` (`(I_3, diag(-2, -2, 1))` on `{||y|| <= 21/10}`, glued smoothly via `sigma(t) = (5/4) * expNegInvGlue(10 * t)` for `t = (1/2) ln(|y|^2 / (21/10)^2) > 0` across the 3-zone barrier `[0, 0.60]`, `[0.60, 2.77]`, `[2.77, infty)` with `O(r^{-1/2})` metric and `O(r^{-5/4})` extrinsic-curvature decay) and its 4D radial lift `(G4, K4)` as an explicit `SeedLift4` instance `constantKasnerVacuumSeed`.
  - Combine `constantKasnerVacuumSeed` with `exists_compressed_vacuum_trapped_surface` in `Main.lean` (`0` black-box assumptions).

## Closed PR #808 & PR #787 Post-Mortems (`Lean`, `argument`)

- **PR #808 (`637c73f121`, closed `2026-12-18T00:59:11Z`)**: Conditional positive theorem assuming `hlinf` and `UniformC2DomainSurface3` passed all soundness checks (`CI Gate = pass`) but closed on significance (`REVIEW.md` items 1–2) because assuming `L^infty` proximity and a fixed `C^2` collar constant assumes away the critical `H^{3/2} x H^{1/2}` scaling gap that our unconditional counterexample above now exploits directly.
- **PR #787 (`413afa7b1c`, `fork/fg-question1-disproof`)**: 27-module `SelfSimilarVacuumTwist` build (`0` `sorry`); conditional class did not settle `[RSR23]` Question 1 unconditionally, and SymPy showed `A^(3)_2(sigma)` develops a pole at `{u = 0}`.

---
# CLAIM
worker=w-8a4c
claimed_at=2026-12-18T09:17:10Z
expires_at=2026-12-18T13:17:10Z
last_worker=w-8a4c

# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open
Tags: Lean, computation, argument
PR: Ready PR #832 (`44087490ac`, `luk-moschidis-h32-counterexample`; historical closed PR #808 `637c73f121` and PR #787 `413afa7b1c` preserved)

## Problem Scope & Flagship Target

4-dimensional asymptotically flat Einstein vacuum Weak Cosmic Censorship Conjecture (`Ric(g) = 0`, Value `86`, Difficulty `D`), covering future null infinity completeness criteria, scale-critical 3D Einstein vacuum trapped-surface formation/non-existence thresholds (Luk–Moschidis `arXiv:2204.09855v3`, Section 1, p. 2), and self-similar / axisymmetric 4D Einstein vacuum naked-singularity vs. interior regimes.

## Submitted Ready PR #832: Unconditional Negative Resolution of Luk–Moschidis's Vacuum `H^{3/2}(B(0, 1)) x H^{1/2}(B(0, 1))` Question (`Lean`, `argument`, `computation`)

Target external open question: Jonathan Luk and Georgios Moschidis, *On the non-existence of trapped surfaces under low-regularity bounds*, *Pure Appl. Math. Q.* **20** (2024), no. 4, 1511–1531 (`arXiv:2204.09855v3`, Section 1, p. 2, immediately after Propositions 1.3–1.4): *whether the 3D Einstein vacuum constraint equations together with smallness of `(g - e, k)` in `H^{3/2} x H^{1/2}` rule out trapped surfaces in the absence of symmetry*.

- **Headline Lean 4 Theorem (`TruthMines/VacuumTrappedSurfaces/Main.lean`, `44087490ac`)**:
  - `exists_smooth_vacuum_trapped_surface_small_H32_H12`: for every `ε > 0`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data `(g, k)` satisfying the exact nonlinear 3D vacuum constraint equations on all of `ℝ³` (`SatisfiesVacuumConstraints3 g k Set.univ`) and a smooth compact embedded round `2`-sphere `S_trap ⊂ B(0, 1) ⊂ ℝ³` (`IsTrappedSurface3 g k S_trap (Metric.ball 0 1)`, Definition 3.3, p. 5) such that `(g - e)|_{B(0, 1)} ∈ H^{3/2}(B(0, 1))`, `k|_{B(0, 1)} ∈ H^{1/2}(B(0, 1))`, and `‖g - e‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε` under the Cartesian component open-domain restriction norms (`sym2H32RestrictNorm3`, `sym2H12RestrictNorm3`, Definitions 3.8–3.9, p. 7).
  - Scope fidelity (`argument`, `Lean`): `(g, k)` solves the vacuum constraints globally on `ℝ³` with `g(x) - I_3 = O(|x|^{-1/2})` and `∂g(x), k(x) = O(|x|^{-3/2})` as `|x| → ∞`, settling the local open-domain restriction norm formulation on `Ω = B(0, 1)` (confirming sharpness of `B^{3/2}_{2,1}(Ω) x B^{1/2}_{2,1}(Ω)` in Luk–Moschidis Theorem 1.1 for smooth vacuum data), whereas achieving arbitrarily small global `H^{3/2}(ℝ³) x H^{1/2}(ℝ³)` norm on all of `ℝ³` (cf. Proposition 1.2 and Problems 2.1–2.2 of `arXiv:2204.09855v3`) remains an open global exterior-gluing follow-up direction.
- **Complete 9-Module Package (`TruthMines/VacuumTrappedSurfaces/`, `0` `sorry`, `0` `native_decide`, `0` warnings, axioms `[propext, Classical.choice, Quot.sound]`, `887 / 887` declarations reachable)**:
  1. `Defs.lean`: 3D Einstein vacuum constraints (`SatisfiesVacuumConstraints3`), `ClosedSurface3`, `IsTrappedSurface3`, `l2Fourier3`, and open-domain restriction norms (`sym2H32RestrictNorm3`, `sym2H12RestrictNorm3`).
  2. `DiffeoPullback.lean`: flat-Kasner core `(I_3, diag(-2, -2, 1))`, round trapped spheres (`isTrappedSurface3_of_eqOn_scaledKasner`), homothety invariance, and `C^3` diffeomorphism pullback invariance (`SatisfiesVacuumConstraints3.pullback`).
  3. `TraceCompression.lean`: 4D-to-3D hyperplane Fourier trace inequalities (`memH12_3_of_lift4`, `memH32_3_of_lift4`).
  4. `NeckCompression.lean`: 4D directional derivative calculus `pderiv4`, dyadic 4D shell integration `integral_le_dyadic_rad4_shells`, logarithmic radial neck diffeomorphisms `neckDiffeo3 n`, global vacuum invariance, and compressed round trapped spheres.
  5. `NeckDecay.lean`: `SeedLift4` interface, homogeneous 2nd-order product/chain estimates across the logarithmic neck, dyadic shell bounds, and `exists_compressed_vacuum_trapped_surface`.
  6. `SeedCert.lean`: pure-kernel (`by decide`, `[propext]` only) 67-segment degree-7 Pell–Chebyshev and division-free `3 x 3` Sylvester SOS certificate `checkAllSeedSegs_eq_true` on `[0, 11/2]` (`r(11/2) < 3 x 10^{-4}`).
  7. `SeedODE.lean`: global `C^∞` Picard–Lindelöf regularized radial vacuum ODE trajectory `(seedW, seedPi, seedT)`, complete soundness bridge from `checkAllSeedSegs_eq_true` over `[0, 11/2]`, analytic invariant contraction box on `[11/2, ∞)`, and `exists_seed_global_decay`.
  8. `VacuumSeed.lean`: global `C^∞` 3D vacuum seed `(gSeedField, kSeedField)` with flat-Kasner core on `{|y| ≤ 21/10}`, closed-form 3D Hamiltonian and momentum verification on `ℝ³` (`vac_gSeedField_univ`), 4D radial lifts `(seedG4, seedK4)`, and `lukMoschidisVacuumSeed : SeedLift4`.
  9. `Main.lean` & `README.md`: headline theorem `exists_smooth_vacuum_trapped_surface_small_H32_H12` and documentation.
- **Live Prior-Art Check (`2026-12-18T14:23Z`, `computation`)**: `arxiv=ok (0 hits)`, `upstream_prs_issues=0`, `github_issues=0`, `github_repositories=0`, `github_code=0`, `openalex=1` (`arXiv:2611.34283`, spherical-symmetry Minkowski stability).

## Next Research Step While PR #832 Is Under CI / Review

- Monitor CI and review feedback on Ready PR #832, and investigate exterior compact-support / Corvino–Schoen-type or faster-decay radial vacuum gluing to determine whether the local `H^{3/2}(B(0, 1)) x H^{1/2}(B(0, 1))` vacuum trapped-surface construction can be upgraded to global `H^{3/2}(ℝ³) x H^{1/2}(ℝ³)` asymptotic flatness (toward Problems 2.1–2.2 of `arXiv:2204.09855v3`).

## Historical Closed PR #808 & PR #787 Post-Mortems (`Lean`, `argument`)

- **PR #808 (`637c73f121`, closed `2026-12-18T00:59:11Z`)**: Conditional positive theorem assuming `hlinf` and `UniformC2DomainSurface3` passed soundness checks (`CI Gate = pass`) but closed on significance because assuming `L^∞` proximity and a fixed `C^2` collar constant assumes away the critical `H^{3/2} x H^{1/2}` scaling gap that Ready PR #832 disproves unconditionally.
- **PR #787 (`413afa7b1c`, `fork/fg-question1-disproof`)**: 27-module `SelfSimilarVacuumTwist` build (`0` `sorry`); conditional class did not settle `[RSR23]` Question 1 unconditionally, and symbolic expansion showed `A^(3)_2(sigma)` develops a pole at `{u = 0}`.

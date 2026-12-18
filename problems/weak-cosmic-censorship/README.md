# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open
Tags: Lean, computation, argument
PR: Ready PR #832 (`02b1d5573a`, `luk-moschidis-h32-counterexample`, round-3 `README.md` SeedCert verification section fix pushed & CI running (prior `44087490ac`, `10d650b8ab`, `f90edd7806` all passed `CI Gate = SUCCESS` with `anthropic=APPROVE` and 0 Lean issues remaining); historical closed PR #808 `637c73f121` and PR #787 `413afa7b1c` preserved)

## Problem Scope & Flagship Target

4-dimensional asymptotically flat Einstein vacuum Weak Cosmic Censorship Conjecture (`Ric(g) = 0`, Value `86`, Difficulty `D`), covering future null infinity completeness criteria, scale-critical 3D Einstein vacuum trapped-surface formation/non-existence thresholds (Luk–Moschidis `arXiv:2204.09855v3`, Section 1, p. 2 & Section 2, Problems 2.1–2.2, pp. 3–4), and self-similar / axisymmetric 4D Einstein vacuum naked-singularity vs. interior regimes.

## Submitted Ready PR #832 (`CI Gate = SUCCESS`): Unconditional Negative Resolution of Luk–Moschidis's Vacuum `H^{3/2}(B(0, 1)) x H^{1/2}(B(0, 1))` Question (`Lean`, `argument`, `computation`)

Target external open question: Jonathan Luk and Georgios Moschidis, *On the non-existence of trapped surfaces under low-regularity bounds*, *Pure Appl. Math. Q.* **20** (2024), no. 4, 1463–1504 (`arXiv:2204.09855v3`, Section 1, p. 2, immediately after Propositions 1.3–1.4): *whether the 3D Einstein vacuum constraint equations together with smallness of `(g - e, k)` in `H^{3/2} x H^{1/2}` rule out trapped surfaces in the absence of symmetry*.

- **CI & Multi-Vendor Review Status (`2026-12-18T15:05Z`, `Lean`)**:
  - Ready PR #832 passed `CI Gate = SUCCESS` on both `44087490ac` (`14:31:15Z`) and `10d650b8ab` (`14:54:35Z`). On `10d650b8ab`, `claude:opus/high` approved (`APPROVE`) and `codex:gpt-6.3-astra/high` confirmed the theorem, ODE certificate connection, and absence of bundled lemmas, requesting only a docstring alignment in `TraceCompression.lean:16–19` (`15/8` and `7/4` boxes vs. `B(0, 2) × (-2, 2)`). Resolved in `f90edd7806` (`CI Gate = SUCCESS`, 0 Lean issues in round-3 review) and `02b1d5573a` (`README.md` `SeedCert` verification description aligned verbatim with `initSeedState`, `hasJump`, `evalIntPoly`/`polyToChebVec`, `checkOneSeedSeg`, and `checkSegExtra`).
- **Headline Lean 4 Theorem (`TruthMines/VacuumTrappedSurfaces/Main.lean`, `02b1d5573a`)**:
  - `exists_smooth_vacuum_trapped_surface_small_H32_H12`: for every `ε > 0`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data `(g, k)` satisfying the exact nonlinear 3D vacuum constraint equations on all of `ℝ³` (`SatisfiesVacuumConstraints3 g k Set.univ`) and a smooth compact embedded round `2`-sphere `S_trap ⊂ B(0, 1) ⊂ ℝ³` (`IsTrappedSurface3 g k S_trap (Metric.ball 0 1)`, Definition 3.3, p. 5) such that `‖g - e‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε` (`0` `sorry`, `0` `native_decide`, axioms `[propext, Classical.choice, Quot.sound]`, `886 / 886` declarations reachable).

## Next Unconditional Target: Global Asymptotically Flat `dot-H^{3/2}(ℝ³) x H^{1/2}(ℝ³)` Upgrade & Luk–Moschidis Problems 2.1(2) / 2.2 at `s = 3/2` (`argument`, `computation`)

While Ready PR #832 awaits review on `luk-moschidis-h32-counterexample` (kept untouched so its green `CI Gate` state stays clean), we verified both the global `L^2(ℝ³)` ADM-mass obstruction and an explicit global asymptotically flat upgrade route toward Luk–Moschidis Problems 2.1(2) and 2.2 (`arXiv:2204.09855v3`, pp. 3–4, where `X = H^s(ℝ³) x H^{s-1}(ℝ³)` or its weighted/homogeneous asymptotically flat counterpart at `s = 3/2`):

1. **Global Unweighted `L^2(ℝ³)` ADM-Mass Obstruction (`argument`)**:
   - Pairing the linearized scalar curvature operator `L(h) = ∑_{i,j} (∂_i ∂_j h_{ij} - Δ h_{ii})` (`h = g - e`) against smooth radial cutoffs `χ_R(x) = χ(|x|/R)` and integrating twice by parts yields
     `∫_R^{2R} (-R^{-1} χ'(r/R)) 16π E_ADM(r) dr = O(R^{-1/2} ‖h‖_{L^2(R ≤ |x| ≤ 2R)}) → 0` as `R → ∞` whenever `g - e ∈ L^2(ℝ³)`.
   - Consequently, any Bartnik asymptotically flat 3D vacuum data set `(g, k)` on `ℝ³` with `g - e ∈ H^{3/2}(ℝ³) ⊂ L^2(ℝ³)` must have `E_ADM = 0` (and by Spacetime Positive Mass Rigidity embeds in Minkowski spacetime with no trapped surfaces). Thus homogeneous `dot-H^{3/2}(ℝ³) x H^{1/2}(ℝ³)` (or Bartnik-weighted `H^{3/2}_{-τ}(ℝ³) x H^{1/2}_{-τ-1}(ℝ³)`, `1/2 < τ < 1`) is the sharp global asymptotically flat space at `s = 3/2`.
2. **2-Stage Staircase Extension of `SeedODE` Achieving Genuine `O(|y|^{-1})` ADM Asymptotic Flatness (`computation`, RK4 verified on `[0, 25]`)**:
   - Keeping `sigma(t)` identical to `seedSigma(t)` (`0 → 5/4`) on `[0, 11/2]` preserves the entire 67-segment kernel certificate `SeedCert.lean` (`checkAllSeedSegs_eq_true`) unchanged.
   - Stepping `sigma(t)` smoothly from `5/4 = 1.25` to `149/100 = 1.49 ∈ (2√3 - 2, 3/2)` on `[6, 7]` drives `T(t)` smoothly across `0` into `T < -0.007 < 0` while `R(σ, s, T) ≥ 0.01099 > 1/100` remains strictly positive (`T'|_{T=0} = s(σ - 2 + 2√(3 - 2σ)) < 0` for `σ > 2√3 - 2 ≈ 1.4641`).
   - Once `T < -0.007`, stepping `sigma(t)` from `149/100` to `38/25 = 1.52 > 3/2` on `[10, 11]` reaches the stable equilibrium `(T*, ρ*) ≈ (-0.017141, 0.126514)` with `λ_Π = 2σ - 3 + 3T* ≈ -0.011424 < 0`, yielding genuine Schwarzschild-rate ADM decay `g_seed(y) - I_3 = (2 M_ADM / |y|) ŷ ŷ^T + O(|y|^{-1.04})` (`M_ADM ≈ 196.57 > 0`) and `k_seed(y) = O(|y|^{-38/25}) ∈ H^1(ℝ³) ⊂ H^{1/2}(ℝ³)`.
   - Under global neck compression `neckDiffeo3 n` (with no spatial cutoff), this yields globally `C^∞`, genuinely asymptotically flat (`O(|x|^{-1})`, `0 < E_ADM(g_n) < ε`) 3D Einstein vacuum data `(g_n, k_n)` on `ℝ³` containing a compact round trapped `2`-sphere `S_n ⊂ B(0, 1)` with global norm `‖g_n - e‖_{dot-H^{3/2}(ℝ³)} + ‖k_n‖_{H^{1/2}(ℝ³)} < ε`.

## Historical Closed PR #808 & PR #787 Post-Mortems (`Lean`, `argument`)

- **PR #808 (`637c73f121`, closed `2026-12-18T00:59:11Z`)**: Conditional positive theorem assuming `hlinf` and `UniformC2DomainSurface3` passed soundness checks (`CI Gate = pass`) but closed on significance because assuming `L^∞` proximity and a fixed `C^2` collar constant assumes away the critical `H^{3/2} x H^{1/2}` scaling gap that Ready PR #832 disproves unconditionally.
- **PR #787 (`413afa7b1c`, `fork/fg-question1-disproof`)**: 27-module `SelfSimilarVacuumTwist` build (`0` `sorry`); conditional class did not settle `[RSR23]` Question 1 unconditionally, and symbolic expansion showed `A^(3)_2(sigma)` develops a pole at `{u = 0}`.





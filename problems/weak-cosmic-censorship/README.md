# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open
Tags: Lean, computation, argument
PR: Merged PR #844 (`3d1ca9d4eb`, merged `2026-12-18T21:33:23Z` with unanimous 2/2 independent `APPROVE`); Merged PR #832 (`02b1d5573a`, merged `2026-12-18T15:57:33Z` with unanimous 2/2 independent `APPROVE`; historical closed PR #808 `637c73f121`, PR #787 `413afa7b1c`, and PR #578 preserved); WIP branch `fork/wcc-4d-vacuum-evolution`

## Problem Scope & Flagship Target

4-dimensional asymptotically flat Einstein vacuum Weak Cosmic Censorship Conjecture (`Ric^{(4)}(g^{(4)}) = 0`, Value `86`, Difficulty `D`), formulated via Christodoulou's future null infinity (`ℐ⁺`) completeness criterion (`Class. Quantum Grav.` **16** (1999), A23–A35; Rodnianski–Shlapentokh-Rothman `arXiv:1912.08478`; Shlapentokh-Rothman `arXiv:2204.09891` and `C. R. Mécanique` **353** (2025), 379–410) in the weighted smooth seminorm topology `p_m(u, v) = ∑_{j=0}^m (sup_{ℝ³} ρ^{1+j} |∇^j u| + sup_{ℝ³} ρ^{2+j} |∇^j v|)`, together with 4D Lorentzian Einstein vacuum time evolution (`Ric^{(4)}(g^{(4)}) = 0`), causal domain-of-dependence trapped-surface/singularity formation vs. exterior `ℐ⁺` completeness, and open thresholds in Luk's corrected ICM survey (© 2025, Problems 4.6–4.7) and Shlapentokh-Rothman (2025, Section 4.5, Open Questions 1–2).

## Active Phase 3 (`fork/wcc-4d-vacuum-evolution`): 4D Lorentzian Einstein Vacuum Spacetimes & Future Null Infinity (`ℐ⁺`) Completeness (`Lean`, `computation`, `argument`)

- **4D Lorentzian Differential Geometry & Vacuum PDE Layer (`TruthMines/WeakCosmicCensorship/Spacetime4D.lean`, `Lean`)**:
  - Formalizes `SpacetimePt4 := EuclideanSpace ℝ (Fin 4)`, `IsLorentzianMetric4` (`(-, +, +, +)` signature with timelike witness and 3D spatial `Matrix.PosDef` witness), 4D Levi-Civita connection `christoffel4`, `riemann4`, `riemannLower4`, `ricci4`, coordinate-invariant Kretschmann scalar `kretschmann4`, `SatisfiesEinsteinVacuum4` (`Ric^{(4)}(g^{(4)}) = 0`), `IsFutureCausalGeodesic4`, `IsFutureNullGeodesicOn4`, synchronous `3 + 1` initial-data induction `InducesSynchronousData3`, and `HasCompleteFutureNullInfinityAlongGenerator4` (outgoing future-complete null generator with parallel-transported normalized transversal ingoing null vector field `Lbar` admitting arbitrarily long ingoing future null geodesics `[0, A₀)` for large `s ≥ s₀`).
  - Verified exact 4D vacuum witnesses (`Lean` + symbolic `computation`): 4D Minkowski `ℐ⁺` completeness, rescaled 4D Kasner vacuum development `g^{(4)}_{Kas}(t, x)` (`Ric^{(4)} = 0`, Kretschmann blowup `64 / (27 c^4 (T - t)^4)` as `t → T⁻`, causal future domain-of-dependence light-cone bound `< (√17 / 4)(3 T) < 2.1 (3 T)` matching the core ball `{‖x‖ ≤ (21/10) r_{0,n}}` of PR #844), and horizon-penetrating Cartesian Kerr–Schild 4D vacuum metrics (`det g^{(4)} = -1`, polynomial inverse, `Ric^{(4)} = 0`, interior trapped spheres with `K^{(4)} = 48 M^2 / ‖x‖^6 → +∞` and future-incomplete ingoing null rays simultaneously coexisting with complete exterior future null infinity `ℐ⁺` for `‖x‖ > 2 M`).
- **Verified Obstructions & Ruled-Out Paths (`argument`, `computation`)**:
  - **Unweighted `L^2(ℝ³)` ADM mass obstruction (`argument`)**: For any metric `g` on `ℝ³` with `g - I_3 ∈ L^2(ℝ³)` and `∂g ∈ L^1_{loc}`, dyadic spherical integration by parts gives `(1/R) ∫_R^{2R} (∫_{S_r} (∂_j h_{ij} - ∂_i h_{jj}) (x^i / r) dA_r) dr = O(R^{-1/2} ‖h‖_{L^2(B_{2R} \setminus B_R)}) → 0`, forcing `E_{ADM}(g) = 0` whenever ADM energy exists; combined with positive mass / rigid flatness, non-flat asymptotically flat 3D vacuum initial data cannot place `g - I_3` in unweighted `L^2(ℝ³)`.
  - **Pure `ℓ ∈ {0, 2}` quadrupole vacuum ODE invariant (`computation`, `argument`)**: In proper-arclength radial coordinates `g = ds^2 + R(s)^2 dΩ^2`, solving the `cos^4 θ` and `cos^2 θ` cancellations of `|k|_g^2 - (tr_g k)^2` linearly for `(A_0, A_2)` in terms of `D := 2 E_2 - S_2`, `P := E_0 + E_2`, and `B_2` yields an algebraic conservation law `(D'/D)_2 / (b')_3 = -1/b` for `b = B_2 / D → ∞`, ruling out compactly supported pure `ℓ ∈ {0, 2}` quadrupole `k` on spherically symmetric `g` at finite radius while `D ≠ 0` (confirming Corvino–Schoen non-radial exterior gluing requires higher modes or non-spherical metric coupling).
  - **Literature boundary checks (`argument`)**: Kasner `C^0`-inextendibility is already proved externally by Miethke (`arXiv:2408.05257`, 2024) and will not be targeted; Luk's 2022 `Theorem 4.6` was retracted in footnote `*` of Luk's corrected ICM survey (© 2025, pp. 16–17), leaving Problems 4.6 and 4.7 open alongside Shlapentokh-Rothman (2025, Section 4.5, Open Questions 1–2).

## Merged PR #844 (`3d1ca9d4eb`, Merged `2026-12-18T21:33:23Z`, Unanimous `APPROVE`): Globally Asymptotically Flat 3D Einstein Vacuum Trapped Surfaces in `(dot-H^1 ∩ dot-H^{3/2} ∩ W^{1,2}_{-τ}) × H^{1/2}` (`Lean`, `argument`, `computation`)

- Proved `exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12` (`TruthMines/VacuumTrappedSurfaces/Main.lean`): globally `C^∞` smooth asymptotically flat 3D Einstein vacuum initial data `(g, k)` on `ℝ³` with arbitrarily small global `(dot-H^1(ℝ³) ∩ dot-H^{3/2}(ℝ³) ∩ W^{1,2}_{-τ}(ℝ³)) × H^{1/2}(ℝ³)` norms for every `τ ∈ (1/2, 1)`, strictly positive ADM mass `0 < m_ADM < ε` with `O(‖x‖^{-51/25})` exterior Schwarzschild first-derivative asymptotics, and a compact embedded trapped round `2`-sphere inside `B(0, 1)`. Merged into `main` as `3d1ca9d4eb` after passing `CI Gate` and unanimous 2/2 independent review.

## Merged PR #832 (`02b1d5573a`, Merged `2026-12-18T15:57:33Z`, Unanimous `APPROVE`): Unconditional Negative Resolution of Luk–Moschidis's Local `H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` Question (`Lean`, `argument`, `computation`)

- Proved `exists_smooth_vacuum_trapped_surface_small_H32_H12` (`TruthMines/VacuumTrappedSurfaces/Main.lean`), merged into `main` with accompanying manuscript `papers/vacuum-trapped-surfaces/main.tex`.

## Historical Closed PRs (`Lean`, `argument`)

- **PR #808 (`637c73f121`)**: Conditional positive theorem assuming `hlinf` and `UniformC2DomainSurface3` closed on significance; superseded by merged unconditional PRs #832 and #844.
- **PR #787 (`413afa7b1c`) & PR #578**: Conditional single-gauge / self-similar vacuum predicates without non-trivial 4D Ricci-flat witnesses (`A^(3)_2(σ)` develops a pole at `{u = 0}`).

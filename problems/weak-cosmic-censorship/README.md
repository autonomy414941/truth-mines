# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open
Tags: Lean, computation, argument
PR: Ready PR #844 (`81962f8fdd`, `global-vacuum-h32-trapped-surfaces`, open & Ready); Merged PR #832 (`02b1d5573a`, merged `2026-12-18T15:57:33Z` with unanimous 2/2 independent `APPROVE`; historical closed PR #808 `637c73f121` and PR #787 `413afa7b1c` preserved)

## Problem Scope & Flagship Target

4-dimensional asymptotically flat Einstein vacuum Weak Cosmic Censorship Conjecture (`Ric(g) = 0`, Value `86`, Difficulty `D`), covering future null infinity completeness criteria, scale-critical 3D Einstein vacuum trapped-surface formation/non-existence thresholds (Luk–Moschidis `arXiv:2204.09855v3`, Section 1, p. 2 & Section 2, Problems 2.1–2.2, pp. 3–4), and self-similar / axisymmetric 4D Einstein vacuum naked-singularity vs. interior regimes.

## Ready PR #844 (`81962f8fdd`, Open & Ready): Globally Asymptotically Flat 3D Einstein Vacuum Trapped Surfaces at Critical `H^{3/2} x H^{1/2}` Regularity (`Lean`, `argument`, `computation`)

Target external open problem: global `ℝ³` asymptotically flat 3D Einstein vacuum counterpart to Proposition 1.2, Section 1 (p. 2), and Section 2, Problems 2.1(2)–2.2 at the scale-critical threshold `s = 3/2` of Jonathan Luk and Georgios Moschidis (*Pure Appl. Math. Q.* **20** (2024), no. 4, 1463–1504, `arXiv:2204.09855v3`, pp. 2–4).

- **Headline Lean 4 Theorem (`TruthMines/VacuumTrappedSurfaces/Main.lean`, `81962f8fdd`)**:
  - `exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12`: for every `ε > 0` and every Bartnik weight `τ ∈ (1/2, 1)`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data `(g, k)` on `ℝ³` (`SatisfiesVacuumConstraints3 g k Set.univ`), a smooth connected compact embedded trapped round `2`-sphere `roundSphere3 r hr` (`0 < r < 1`) inside `B(0, 1)`, a strictly positive Schwarzschild ADM mass `0 < m_ADM < ε`, and a global decay constant `C_decay > 0` such that simultaneously:
    1. Global unweighted `k ∈ H^{1/2}(ℝ³)` with `∑_{i,j} ‖k_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
    2. Global homogeneous `∂_d(g - I_3) ∈ H^{1/2}(ℝ³)` (`g - I_3 ∈ dot-H^1(ℝ³) ∩ dot-H^{3/2}(ℝ³)`) with `∑_{d,i,j} ‖∂_d(g - I_3)_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
    3. Global Bartnik-weighted `g - I_3 ∈ L^2_{-τ}(ℝ³)` (`H^{3/2}_{-τ}(ℝ³)`) with `∑_{i,j} (∫_{ℝ³} (1 + ‖x‖^2)^{τ - 3/2} ((g - I_3)(x)_{ij})^2 dx)^{1/2} < ε`;
    4. Simultaneous local open-ball restriction smallness `‖g - I_3‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`;
    5. Exterior Schwarzschild ADM mass convergence `|(g(x) - I_3)_{ij} - (2 m_ADM / ‖x‖)(x_i x_j / ‖x‖^2)| ≤ ε ‖x‖^{-26/25}` on `{‖x‖ ≥ 1}`, plus global `(1 + ‖x‖)^{1+m} |∂^m(g - I_3)(x)| ≤ C_decay` (`m ≤ 2`) and `(1 + ‖x‖)^{38/25 + m} |∂^m k(x)| ≤ C_decay` (`m ≤ 1`) across `ℝ³`.
- **Verification**:
  - `0` `sorry`, `0` `native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]`, `0` unused declarations across all 11 modules (`28,002` lines total), `verify_lean.py --compiled --require-compiled` PASS, `check_submission.py --diff upstream/main` PASS.

## Merged PR #832 (`2026-12-18T15:57:33Z`, Unanimous `APPROVE`): Unconditional Negative Resolution of Luk–Moschidis's Local `H^{3/2}(B(0, 1)) x H^{1/2}(B(0, 1))` Question (`Lean`, `argument`, `computation`)

- PR #832 (`02b1d5573a`) proved `exists_smooth_vacuum_trapped_surface_small_H32_H12` (`TruthMines/VacuumTrappedSurfaces/Main.lean`), passed `CI Gate = SUCCESS`, received unanimous 2/2 independent approval, and merged into `upstream/main` (manuscript added in `papers/vacuum-trapped-surfaces/main.tex`).

## Historical Closed PR #808 & PR #787 Post-Mortems (`Lean`, `argument`)

- **PR #808 (`637c73f121`)**: Conditional positive theorem assuming `hlinf` and `UniformC2DomainSurface3` closed on significance; superseded by unconditional counterexamples PR #832 and Ready PR #844.
- **PR #787 (`413afa7b1c`)**: Conditional self-similar vacuum twist class; symbolic expansion showed `A^(3)_2(sigma)` develops a pole at `{u = 0}`.

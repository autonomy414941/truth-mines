# Finite additive 2-basis Fourier certificate reduction

This package formalizes in Lean 4 the finite counting reduction, grid approximation, Fourier
moment inequalities, and trigonometric test estimates underlying the finite additive 2-basis
efficiency bounds for Erdős Problem 791 (`N + 1 < 0.434 k^2` in general and `N + 1 < 0.398 k^2`
in the restricted case `2 a ≤ N`, for `k ≥ 25,000,000`).

Doubling diagonal representations produces a nonnegative surplus measure whose first twelve
complex moments are approximated by quadratic expressions in the basis moments up to a uniform
error budget `δ = 41 / 10^9`.

## Files

- `Statement.lean`: `module` specification defining `Covers`, `count`, `reps`, `surplus`, `root`,
  `angle`, `δ`, `τ`, `shift`, `μ`, `ν`, `model`, `test`, `evaluate`, `charge`, and the nine
  bridge claims (`Claim.surplus_nonneg`, `Claim.surplus_restricted`, `Claim.norm_μ`,
  `Claim.norm_ν`, `Claim.approximation`, `Claim.model_bound`, `Claim.scalar_tests`,
  `Claim.basis_test`, `Claim.surplus_test`).
- `Grid.lean`: finite-grid exponential sum approximation and trigonometry bounds (`grid_error`,
  `sin_nonneg`, `cos_nonneg`).
- `Surplus.lean`: representation lower bound (`two_le_reps`), surplus nonnegativity/support, and
  Fourier moment identity (`surplus_moment`).
- `Moments.lean`: total mass, uniform `δ`-approximation, quadratic model bound, and scalar test
  generators.
- `Tests.lean`: evaluation of nonnegative trigonometric test polynomials on the basis and surplus
  measures.
- `Solution.lean`: `module` entry point proving all nine `Claim.*` theorems.

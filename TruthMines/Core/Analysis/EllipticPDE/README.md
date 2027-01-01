# Classical Maximum Principles for Second-Order Linear Elliptic PDEs

This package formalizes the classical Chapter 3 maximum-principle theory for second-order linear
elliptic partial differential operators in non-divergence form on a finite-dimensional real inner
product space `E`, following:

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Grundlehren der mathematischen Wissenschaften 224, Springer, 1983 (reprinted 2001),
  Chapter 3, Sections 3.1–3.2 (Theorems 3.1, 3.3, 3.5, 3.7; Corollary 3.2; Lemma 3.4).

## Mathematical Scope and Delta vs. Mathlib

Mathlib (`Mathlib.Analysis.InnerProductSpace.Laplacian` and
`Mathlib.Analysis.InnerProductSpace.Harmonic.{Basic, HarmonicContOnCl}`) defines the coordinate-free
Laplacian `Δ` via `InnerProductSpace.canonicalCovariantTensor` together with the predicates
`InnerProductSpace.HarmonicAt`, `InnerProductSpace.HarmonicOnNhd`, and
`InnerProductSpace.HarmonicContOnCl`, but does not contain second-order linear elliptic operators,
the interior second-derivative maximum test, weak or strong maximum principles, comparison/uniqueness
for the Dirichlet problem, global `C⁰` a priori estimates, or the Hopf boundary-point lemma.

This package builds directly on Mathlib's coordinate-free inner-product-space framework with zero
duplication:

* Operators `L u(x) = tr(A(x) D²u(x)) + D u(x)(b(x)) + c(x) u(x)` use Mathlib's positive-Laplacian
  sign convention (`tensorIteratedFDerivTwo` applied to `canonicalCovariantTensor E`), and
  `SecondOrderLinearOperator.laplacianOperator_apply` proves exact pointwise agreement
  `(laplacianOperator E).apply u x = Δ u x`.
* No smoothness is assumed on the coefficients `A, b, c`: the weak maximum principle requires only
  strict lower ellipticity (`0 < lam`), bounded drift `‖b‖ ≤ B`, and `c = 0` or `c ≤ 0` (with no
  lower bound on `c` and no upper bound on `A`). The Hopf lemma and strong maximum principle assume
  two-sided uniform ellipticity (`lam`, `Lam`) with bounded `‖b‖` and bounded `c ≤ 0` (locally on
  closed balls in `Ω` for the strong maximum principle).
* Every headline theorem is specialized directly to Mathlib's `InnerProductSpace.HarmonicOnNhd`
  and `InnerProductSpace.HarmonicContOnCl`.

## Module Overview and Theorem Table

| Module | Lean Declaration | Gilbarg–Trudinger Reference | Description |
| :--- | :--- | :--- | :--- |
| [`Operator.lean`](Operator.lean) | `SecondOrderLinearOperator`, `apply` | Ch. 3, §3.1, eq. (3.1) | Coordinate-free second-order linear operator `tr(A D²u) + D u(b) + c u` |
| [`Operator.lean`](Operator.lean) | `laplacianOperator_apply` | Ch. 3, §3.1 | Exact equality `(laplacianOperator E).apply u x = Δ u x` |
| [`Operator.lean`](Operator.lean) | `IsEllipticAt`, `IsUniformlyEllipticOn`, `IsUpperBoundedPrincipalOn` | Ch. 3, §3.1, eqs. (3.2)–(3.4) | Pointwise, strict lower, and two-sided uniform ellipticity predicates |
| [`Operator.lean`](Operator.lean) | `apply_le_zeroOrder_of_isLocalMax` | Ch. 3, §3.1 | Interior local-maximum inequality `L u(x) ≤ c(x) u(x)` via spectral diagonalization |
| [`Operator.lean`](Operator.lean) | `apply_exp_inner`, `apply_exp_neg_norm_sq` | Ch. 3, §§3.1–3.2, eq. (3.8) | Exact evaluations of `L` on linear-exponential and radial Hopf barriers |
| [`WeakMaximumPrinciple.lean`](WeakMaximumPrinciple.lean) | `weak_maximum_principle_zero`, `weak_maximum_principle_zero_exists_frontier`, `weak_maximum_principle_zero_sSup`, `weak_minimum_principle_zero` | Ch. 3, Theorem 3.1 (`c = 0`) | Weak maximum/minimum principles on bounded open sets (`c = 0`) |
| [`WeakMaximumPrinciple.lean`](WeakMaximumPrinciple.lean) | `weak_maximum_principle_nonpos`, `weak_maximum_principle_nonpos_sSup`, `weak_minimum_principle_nonpos` | Ch. 3, Theorem 3.1 / Corollary 3.2 (`c ≤ 0`) | Weak maximum/minimum principles with `c ≤ 0` (no lower bound on `c`) |
| [`WeakMaximumPrinciple.lean`](WeakMaximumPrinciple.lean) | `comparison_principle`, `dirichlet_uniqueness` | Ch. 3, Corollary 3.2 & Theorem 3.3 | Comparison principle and uniqueness for classical Dirichlet solutions |
| [`WeakMaximumPrinciple.lean`](WeakMaximumPrinciple.lean) | `global_c0_estimate`, `laplacian_global_c0_estimate` | Ch. 3, Theorem 3.7, eq. (3.15) | Explicit `C⁰` a priori bound `|u| ≤ M + ((exp((B/λ+1) diam Ω) - 1)/λ) F` |
| [`WeakMaximumPrinciple.lean`](WeakMaximumPrinciple.lean) | `harmonicOnNhd_weak_maximum_principle`, `harmonicContOnCl_weak_maximum_principle`, `harmonicOnNhd_dirichlet_uniqueness`, `harmonicContOnCl_dirichlet_uniqueness` | Ch. 3, §3.1 (harmonic specialization) | Direct weak maximum principle and Dirichlet uniqueness for Mathlib's `HarmonicOnNhd` / `HarmonicContOnCl` |
| [`HopfAndStrongMaximum.lean`](HopfAndStrongMaximum.lean) | `HasInteriorBallCondition` | Ch. 3, §3.2 | Interior ball condition `Metric.ball y R ⊆ Ω`, `x₀ ∈ Metric.sphere y R` |
| [`HopfAndStrongMaximum.lean`](HopfAndStrongMaximum.lean) | `hopf_lemma`, `hopf_lemma_fderiv`, `hopf_lemma_of_interiorBallCondition` | Ch. 3, Lemma 3.4 | Hopf boundary-point lemma (outward difference quotient and directional derivative) |
| [`HopfAndStrongMaximum.lean`](HopfAndStrongMaximum.lean) | `strong_maximum_principle_local`, `strong_maximum_principle`, `strong_minimum_principle` | Ch. 3, Theorem 3.5 | Strong maximum/minimum principles on connected open sets (unbounded allowed) |
| [`HopfAndStrongMaximum.lean`](HopfAndStrongMaximum.lean) | `harmonicOnNhd_hopf_lemma`, `harmonicOnNhd_hopf_lemma_fderiv`, `harmonicOnNhd_strong_maximum_principle`, `harmonicOnNhd_strong_minimum_principle` | Ch. 3, §3.2 (harmonic specialization) | Direct Hopf lemma and strong maximum/minimum principles for Mathlib's `HarmonicOnNhd` |

## License

Released under the MIT License (`SPDX-License-Identifier: MIT`).

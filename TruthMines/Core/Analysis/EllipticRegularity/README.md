# Elliptic $L^2$ Energy Estimates, Caccioppoli Inequality, Nirenberg Difference Quotients, and Interior $H^2$ Regularity

This package formalizes the weak $L^2$/Hilbert-space regularity theory for second-order uniformly
elliptic divergence-form partial differential equations on arbitrary open sets
`U ⊆ EuclideanSpace ℝ (Fin n)`, following:

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, Chapter 5 (§§5.2, 5.8.2 Theorem 3) and Chapter 6
  (§§6.1–6.2 Theorems 6.2.1–6.2.3; §6.3.1 Theorem 1).
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Grundlehren der mathematischen Wissenschaften 224, Springer, 2001, Chapter 7 (§7.11, Lemmas
  7.23–7.24) and Chapter 8 (§§8.1–8.3, Theorems 8.3 and 8.8).
* M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Scuola Normale Superiore, 2012, Chapter 4
  (Caccioppoli energy inequality).

## Mathematical Scope and Delta vs. Mathlib and `TruthMines.Core`

* **Mathlib**: Mathlib provides the abstract Lax–Milgram theorem
  (`Mathlib.Analysis.InnerProductSpace.LaxMilgram`, `IsCoercive.continuousLinearEquivOfBilin`),
  Hilbert spaces `MeasureTheory.Lp ℝ 2`, smooth compactly supported bump functions (`ContDiffBump`),
  smooth cutoffs (`exists_open_between_and_isCompact_closure`, `exists_contDiff_support_eq_eq_one_iff`,
  `IsCompact.exists_cthickening_subset_open`), convolution differentiation
  (`HasCompactSupport.hasFDerivAt_convolution_left`), the fundamental lemma of the calculus of
  variations (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), distributional derivatives
  (`Mathlib.Analysis.Distribution.Distribution`: `lineDerivCLM`, `ofFun`), global Schwartz/Sobolev
  predicates (`Mathlib.Analysis.Distribution.Sobolev`: `MemSobolev`), and weak-* compactness
  (`WeakDual.isCompact_closedBall`), but does not contain the `L²`-based domain Sobolev Hilbert
  spaces `H¹(U)` and `H¹₀(U)` on arbitrary open sets `U`, divergence-form elliptic operators,
  Gårding/Poincaré energy estimates, Caccioppoli inequalities, Nirenberg difference quotients, or
  interior `H²` elliptic regularity.
* **`TruthMines/Core/Analysis/`**: `EllipticPDE/` formalizes classical Chapter 3 maximum principles
  and the Hopf lemma for non-divergence-form operators, and `HyperbolicPDE/`
  (`CauchyEuclidean.lean`, `EuclideanSobolevGraph.lean`) provides global Euclidean Sobolev graphs
  and `energyDomain` for hyperbolic evolution; neither provides domain `H¹(U)`/`H¹₀(U)` spaces on
  arbitrary open `U` or overlaps with this package's weak divergence-form $L^2$ energy and interior
  $H^2$ elliptic regularity theory.
* **Mathlib reuse**: Unique weak solvability in `H¹₀(U)` applies Mathlib's
  `IsCoercive.continuousLinearEquivOfBilin` directly; weak-derivative uniqueness applies
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`; smooth cutoffs and intermediate open sets
  use `exists_open_between_and_isCompact_closure`, `exists_contDiff_support_eq_eq_one_iff`, and
  `IsCompact.exists_cthickening_subset_open`; mollifier differentiation uses
  `HasCompactSupport.hasFDerivAt_convolution_left`; and weak compactness in `L²(V)` applies
  `WeakDual.isCompact_closedBall` and `InnerProductSpace.toDual` directly.
* **Full generality**: The Sobolev spaces, divergence-form operators, Caccioppoli inequalities,
  difference-quotient bounds, shifted Lax–Milgram existence, and interior `H²` regularity theorems
  work for arbitrary dimension `n : ℕ` and arbitrary open sets `U ⊆ EuclideanSpace ℝ (Fin n)`
  (unbounded, non-convex, disconnected, or empty); bounded-domain Poincaré/Dirichlet theorems
  require `[NeZero n]` and bounded `U`, and the Liouville consequences specialize to `U = Set.univ`.

## Module Overview and Theorem Table

| Module | Lean Declaration | Literature Reference | Description |
| :--- | :--- | :--- | :--- |
| [`Sobolev.lean`](Sobolev.lean) | `IsSmoothTestOn`, `ballCutoff`, `exists_smoothCutoff_of_isCompact_subset_isOpen` | Evans §5.2, §C.5 | Smooth compactly supported test functions, explicit radial cutoffs with `‖∇η‖ ≤ C / (R - r)`, and smooth cutoffs for `K ⊂ U` |
| [`Sobolev.lean`](Sobolev.lean) | `HasWeakPartialDerivOn`, `HasWeakPartialDerivOn.ae_eq` | Evans §5.2.1 | Weak partial derivatives on open `U`, calculus rules, mollifier commutation `mollify_partialDeriv_eq`, and a.e. uniqueness |
| [`Sobolev.lean`](Sobolev.lean) | `HasH1GradOn`, `H1Space`, `H1ZeroSpace`, `HasH2DerivsOn`, `MemH2LocOn` | Evans §§5.2.1–5.2.2 | Hilbert spaces `H¹(U)` and `H¹₀(U)` (as closed subspaces of `L²(U) × L²(U)^n`) and local Sobolev membership `H²_loc(U)` |
| [`DivergenceOperator.lean`](DivergenceOperator.lean) | `DivergenceEllipticOp`, `IsUniformlyEllipticOn`, `IsBoundedCoeffsOn`, `bilinearFormOn`, `IsWeakSolutionWithGradOn` | Evans §6.1.1; GT §8.1 | General divergence-form operator `-div(a ∇u) + b · ∇u + c u` and its weak bilinear form |
| [`DivergenceOperator.lean`](DivergenceOperator.lean) | `DivergenceEllipticOp.garding_inequality` | Evans §6.2.2, Theorem 2 | Boundedness and Gårding energy estimate `β ‖u‖²_{H¹} ≤ B[u, u] + γ ‖u‖²_{L²}` |
| [`DivergenceOperator.lean`](DivergenceOperator.lean) | `poincare_inequality_of_subset_closedBall` | Evans §5.6 / §6.2; GT §7.8 | Poincaré inequality on any bounded domain `U ⊆ closedBall 0 R` (`n ≥ 1`) for `u ∈ H¹₀(U)` |
| [`DivergenceOperator.lean`](DivergenceOperator.lean) | `DivergenceEllipticOp.existsUnique_weakSolution_shifted`, `existsUnique_weakSolution_dirichlet_of_bounded` | Evans §6.2.2, Theorem 3; special case of GT Theorem 8.3 | Unique weak solvability in `H¹₀(U)` directly via Mathlib's `IsCoercive.continuousLinearEquivOfBilin` (Lax–Milgram; bounded-domain Dirichlet requires `[NeZero n]` and bounded `U`) |
| [`Caccioppoli.lean`](Caccioppoli.lean) | `DivergenceEllipticOp.caccioppoli_principal`, `caccioppoli_homogeneous`, `caccioppoli_general`, `caccioppoli_general_compact` | Giaquinta–Martinazzi Ch. 4; Evans §6.3.1 | Smooth-cutoff and compact-subdomain Caccioppoli energy inequalities |
| [`Caccioppoli.lean`](Caccioppoli.lean) | `DivergenceEllipticOp.caccioppoli_concentric_balls`, `caccioppoli_concentric_balls_L2` | Giaquinta–Martinazzi Ch. 4 | Concentric-ball Caccioppoli bounds for principal-part operators (`b = 0, c = 0`): `‖∇u‖_{L²(B_r)} ≤ C ((R - r)⁻¹ ‖u‖_{L²(B_R)} + (R - r) ‖f‖_{L²(B_R)})` |
| [`Caccioppoli.lean`](Caccioppoli.lean) | `DivergenceEllipticOp.caccioppoli_liouville_grad_zero`, `caccioppoli_liouville_L2` | Giaquinta–Martinazzi Ch. 4 | Liouville-type consequence: global `H¹(ℝ^n)` homogeneous weak solutions (`b = 0, c = 0, f = 0`) on `ℝ^n` have `∇u = 0` a.e. |
| [`DifferenceQuotients.lean`](DifferenceQuotients.lean) | `diffQuot`, `diffQuot_mul`, `integral_mul_diffQuot_neg`, `setIntegral_mul_diffQuot_neg_on` | Evans §5.8.2; GT §7.11 | Nirenberg difference quotients, discrete product rule, discrete integration by parts, and weak-derivative commutation |
| [`DifferenceQuotients.lean`](DifferenceQuotients.lean) | `diffQuot_L2_le_weakDeriv`, `diffQuot_L2_le_weakDeriv_of_compact_support` | Evans §5.8.2, Theorem 3(i); GT Lemma 7.23 | Uniform `L²` difference-quotient bound `∫_V (D_k^h u)² ≤ ∫_U (∂_k u)²` |
| [`DifferenceQuotients.lean`](DifferenceQuotients.lean) | `exists_weakPartialDerivOn_of_diffQuot_bound` | Evans §5.8.2, Theorem 3(ii); GT Lemma 7.24 | Converse existence and `L²` norm bound of weak derivatives from uniform `L²` difference-quotient bounds via Banach–Alaoglu (`WeakDual.isCompact_closedBall`) |
| [`InteriorH2Regularity.lean`](InteriorH2Regularity.lean) | `DivergenceEllipticOp.diffQuot_grad_L2_bound_principal` | Evans §6.3.1, Step 2; GT Theorem 8.8 | Uniform `L²` bound on `η |D_k^h (∇u)|` via Nirenberg's test function `-D_k^{-h}(η² D_k^h u)` |
| [`InteriorH2Regularity.lean`](InteriorH2Regularity.lean) | `DivergenceEllipticOp.interior_H2_regularity_of_lipschitz` | special case of Gilbarg–Trudinger §8.3, Theorem 8.8 | Interior `H²` regularity and quantitative `L²`-based `H²` estimate for uniformly Lipschitz principal coefficients |
| [`InteriorH2Regularity.lean`](InteriorH2Regularity.lean) | `DivergenceEllipticOp.interior_H2_regularity_evans`, `memH2LocOn_of_weakSolution` | Evans §6.3.1, Theorem 1 | Interior `H²` regularity (`u ∈ H²_loc(U)`) and `‖u‖²_{H²(V)} ≤ C (‖f‖²_{L²(U)} + ‖u‖²_{L²(U)})` for `C¹(U)` principal coefficients |

## Classical Hölder regularity

The independent [Schauder chapter](Schauder/README.md) proves the whole-space shifted
Euclidean Laplacian isomorphism on bounded Hölder Banach spaces, including the actual
heat-resolvent inverse and full two-derivative norm bound at every finite order.
It also proves the global scalar Schauder a priori inequality on actual round
sphere products of arbitrary positive factor dimensions, for arbitrary functions
and real constant shifts. The complete Hölder spaces agree with genuine
stereographic-atlas regularity, and the tangent-trace formula identifies the
actual round-product Laplacian. Positive shifts give isomorphisms, every real
shift has Fredholm index zero, and at zero the kernel is constant and the
range is the true surface-mean-zero space. The genuine zonal subspace is
isomorphic to the even-periodic angular Hölder space. The operator conjugacy
gives the weighted angular estimate; its positive/zero-shift solvability
is also proved by direct weighted polynomial approximation, and the actual
surface and angular means agree.

## Strong unique continuation

The [frequency chapter](Frequency/README.md) establishes the Garofalo--Lin
scalar conductivity frequency method and strong unique continuation for smooth
positive conductivity on open preconnected Euclidean domains.

## Finite-order harmonic nodal models

The [nodal chapter](Nodal/README.md) proves the nonzero homogeneous harmonic
leading Taylor polynomial of a smooth scalar conductivity critical germ and
its uniform spherical remainder, the planar and axially invariant angular
models, and actual cyclic alternating signed rays.

## Interior analytic regularity

The [analyticity chapter](Analyticity/README.md) proves classical interior
analytic regularity for smooth semilinear Euclidean Laplace systems
with analytic first-order nonlinearities, including explicit base-point dependence by a cutoff-weighted Schauder
recursion and a convergent Taylor majorant.

## License

Released under the MIT License (`SPDX-License-Identifier: MIT`).

# ToeplitzSpectralValueJumps

Lean 4 formalization of the disproof of Böttcher–Grudsky Conjecture 2.3, the sharp Laurent band
span threshold `p + q = 3`, and the exact hole-selection criterion for analytic polynomial
half-line Toeplitz operators from `experiments/toeplitz-spectral-value-jumps/README.md`.

## Statements

For bounded operators `A, B, C` on a complex Hilbert space, let `U_<(ε)` and `U_≤(ε)` denote the
unions of `σ(A + B Δ C)` over `‖Δ‖ < ε` and `‖Δ‖ ≤ ε`, respectively. Böttcher and Grudsky's
Conjecture 2.3 (2002) predicts that for a scalar half-line banded Toeplitz operator `A` and
channels `(B, C)` with at least one compact member, `λ ↦ ‖C (A - λI)⁻¹ B‖` cannot be locally
constant and nonzero on any connected component of the resolvent set `(σ(A))ᶜ`.

The flagship results in `Main.lean` prove:

1. **Cubic counterexample and exact spectral value jump** (`cubic_bgConjecture23_counterexample`,
   `cubic_orthogonalProjection_counterexample`): for
   `a(z) = (z + 11/10)^3 + (z + 11/10)/16` (Laurent band span `3`) on `ℓ²(ℕ)`, rank-one compact
   channels `cubicB = P_{e₀}` and `cubicC f = L(f) e₀` satisfy
   `C (a(S) - λI)⁻¹ B = 1_{D_J}(λ) • P_{e₀}` on `(σ(a(S)))ᶜ`, violating Conjecture 2.3. Both
   `U_<(ε)` and `U_≤(ε)` jump from `K = σ(a(S))` to `K ∪ D_J` at `ε = 1` with Hausdorff distance
   at least `1 / 1000`. Replacing `cubicC` by the orthogonal projection `P_v` onto the Riesz
   vector `v ⊥ e₀` realizes the same jump at feedback radius `‖v‖`.
2. **Sharpness of Laurent band span 3** (`sharp_bandSpan_3_threshold`): every half-line
   Toeplitz operator `T(a)` whose Laurent symbol is supported in `[-p, q]` with `p + q ≤ 2` has
   connected resolvent set and satisfies Conjecture 2.3 for all compact-channel pairs `(B, C)`,
   while band span `3` admits a rank-one compact counterexample.
3. **Single-hole selection and exact analytic polynomial criterion**
   (`analytic_toeplitz_hole_selection_criterion`): for every `a : Polynomial ℂ` and every bounded
   connected component `G` of `(σ(a(S)))ᶜ`, there exist rank-one compact channels with
   `C (a(S) - λI)⁻¹ B = 1_G(λ) • P_{e₀}` on `(σ(a(S)))ᶜ`. Consequently, compact channels
   violating Conjecture 2.3 exist for `a(S)` if and only if `(σ(a(S)))ᶜ` is disconnected.

`Statement/Defs.lean` and `Statement.lean` specify these three public claims as `Claim.bgConjecture23CubicCounterexample`, `Claim.toeplitzBandSpan3Threshold`, and `Claim.analyticToeplitzHoleSelectionCriterion`, proved in `Solution.lean`.

## Definitions

All objects use faithful Mathlib definitions with no toy proxies:
- `Ell2Nat` is `lp (fun _ : ℕ => ℂ) 2`, with unilateral shift `shiftOp`, adjoint `backShiftOp`,
  banded half-line Toeplitz operator `toeplitzOp a` for `a : ℤ →₀ ℂ`, and analytic Toeplitz
  operator `toeplitzPolyOp p = Polynomial.aeval shiftOp p` for `p : Polynomial ℂ`;
- `spectrum ℂ`, `resolvent`, `IsCompactOperator`, `Submodule.starProjection`,
  `connectedComponentIn`, and `Metric.hausdorffDist` are Mathlib's standard definitions;
- resolvent algebra and eigenvector spectrum lemmas are reused from `TruthMines/Core/OperatorTheory/Resolvent.lean`.

## Proof structure

1. `Statement/Defs.lean`, `Statement.lean`: `Ell2Nat`, unilateral/backward shifts (`shiftOp`,
   `backShiftOp`), banded and polynomial Toeplitz operators (`toeplitzOp`, `toeplitzPolyOp`),
   Hardy evaluation `evalH2`, `transferOp`, spectral value sets `U_<(ε)` / `U_≤(ε)`,
   `SatisfiesBGConjecture23`, rank-one projections (`projOnVec`, `projE0`), the cubic witness
   objects (`cubicPoly`, `cubicSpec`, `loopInterior`, `cubicFunctional`, `cubicB`, `cubicC`,
   `cubicRieszVec`, `cubicCProj`), and the three public `Claim.*` specifications.
2. `Defs.lean`: shift/Toeplitz operator helper lemmas, Szegő kernel reproducing identity for
   `evalH2`, spectral mapping `σ(a(S)) = a(closedBall 0 1)`, and rank-one projection properties.
3. `CubicLoop.lean`: algebraic Jordan-loop analysis of `g(t) = a(-17/20 + i t)` on `[-1/2, 1/2]`,
   path-connectedness of `loopInterior` (`D_J`) and `loopExterior`, and exact winding integral
   `windingInt = 1_{D_J}` off the loop.
4. `CubicCounterexample.lean`: evaluation identities for `cubicFunctional`, rank-one feedback
   determinant identity `mem_spectrum_add_rankOne_iff`, exact `U_<(ε)` / `U_≤(ε)` table,
   Hausdorff jump lower bound `≥ 1 / 1000`, and orthogonal-projection realization `B = P_{e₀}`,
   `C = P_v`.
5. `ConnectedResolvent.lean`: Böttcher–Grudsky Theorem 2.1 (connected resolvent + compact channel
   implies `SatisfiesBGConjecture23`, using weak compactness of the closed unit ball in a Hilbert
   space and the maximum modulus principle), plus connectivity of `(σ(T(a)))ᶜ` for all Laurent
   symbols of band span `p + q ≤ 2` (analytic/coanalytic degree `≤ 2` and tridiagonal `p = q = 1`).
6. `HoleSelection.lean`: boundary inclusion `∂G ⊆ a(S¹)` via the open mapping theorem,
   rectangular-grid Cauchy boundary integral estimate (bypassing a general planar graph
   decomposition), `ℓ¹` resolvent regularity and Parseval identity on the circle, bounded linear
   extension onto the closed span of resolvent columns via orthogonal projection, and the exact
   criterion `exists_compact_counterexample_iff_not_isConnected_resolventSet`.
7. `Main.lean`, `Solution.lean`: bundled flagship theorems and kernel-checked proofs of all three
   public `Claim.*` theorems.

## Verification

```bash
lake build TruthMines.Results.ToeplitzSpectralValueJumps.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/ToeplitzSpectralValueJumps/*.lean TruthMines/Results/ToeplitzSpectralValueJumps/Statement/*.lean
```

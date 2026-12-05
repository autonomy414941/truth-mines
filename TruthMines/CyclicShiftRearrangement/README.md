# Weighted Cyclic Shift Least Numerical Range Rearrangements

This directory contains a complete, zero-`sorry`, zero-`native_decide` Lean 4 formalization of the complete dimensional classification of least numerical range rearrangements for weighted cyclic shifts from `experiments/cyclic-shift-rearrangement/README.md` (posed by Chien, Kirkland, Li, and Nakazato, LAA 2023, §7), directly over Mathlib's `EuclideanSpace ℂ (Fin n)` and `Matrix.IsHermitian` spectrum:

1. **Core definitions** (`Defs.lean`): defines the weighted cyclic shift `weightedCyclicShift w`, its linear action `matApply` and Rayleigh value `rayleigh` on `EuclideanSpace ℂ (Fin n)`, the true numerical range `numericalRange A = {⟪x, A x⟫_ℂ | ‖x‖ = 1}` (with no proxy), `HasLeastRearrangement w`, the doubled Hermitian part `hermitianPart θ A = e^{iθ} A + e^{-iθ} Aᴴ`, the directional support maximum `supportMax θ A`, and dihedral permutations `IsDihedralPerm`.
2. **Numerical range geometry, support equivalence, `D_n` invariance, and Lipschitz stability** (`NumericalRange.lean`): proves the Toeplitz–Hausdorff convexity theorem (`convex_numericalRange`), compactness (`isCompact_numericalRange`), Hahn–Banach directional support equivalence `W(A) ⊆ W(B) ↔ ∀ θ, λ_θ(A) ≤ λ_θ(B)` (`numericalRange_subset_iff_supportMax_le`), dihedral invariance (`numericalRange_dihedral`, `shiftSupport_dihedral`), and the uniform Lipschitz bound `|λ_θ(w) - λ_θ(v)| ≤ 2 ‖w - v‖_∞` (`abs_shiftSupport_sub_le`).
3. **Low-dimensional existence for `n ≤ 5`** (`LowDimensions.lean`): proves `HasLeastRearrangement w` for every real (in particular, nonnegative) weight vector `w : Fin n → ℝ` when `n ≤ 5` (`n = 0` vacuous, `n = 1, 2, 3` via dihedral surjectivity, and `n = 4, 5` via the exact characteristic polynomial `det(x I - H_θ(w)) = x^n - x^{n-2} ∑ w_j^2 + x^{n-4} M_2(w) - 2 (∏ w_j) cos(n θ)` and maximizing the degree-2 cyclic matching polynomial `M_2(w ∘ σ)`).
4. **Fourier perturbation expansions** (`FourierPerturbation.lean`): develops the orthonormal discrete Fourier basis `{f_m}` and proves the exact first-order lower bound and `O(ε²)` upper bound at `θ = π/n` (`shiftSupport_pi_div_n_ge`, `shiftSupport_pi_div_n_le`) together with the `O(ε³)` second-order lower and upper bounds at `θ = 0` (`shiftSupport_zero_ge`, `shiftSupport_zero_le`) featuring `Q(c) = (1/n²) ∑_{m=1}^{n-1} cot²(π m/n) |ĉ_m|²`.
5. **Exact dihedral stabilizer** (`DihedralStabilizer.lean`): proves that for every `n ≥ 3`, a permutation `P : Equiv.Perm (Fin n)` preserves the codimension-2 first-harmonic kernel `L = {c ∈ ℝ^n : ĉ_1 = 0}` if and only if `P` is dihedral (`preserves_fourierKernel_iff_isDihedral`).
6. **Uniform counterexamples for all `n ≥ 6`** (`Counterexample.lean`): separates modes `m = 2, 3` inside `L` via `cot²(2π/n) > cot²(3π/n)` under the adjacent transposition `T = (0, 1)`, avoids all non-dihedral subspaces by finite list induction, and combines Equations (1)–(2) with Lipschitz stability to produce nonempty open sets of positive counterexamples (`exists_open_counterexample_set`) and pairwise distinct positive rational counterexamples (`exists_distinct_positive_rational_counterexample`) in every `ℓ∞`-neighborhood of the constant vector `1`.
7. **Frontier registration** (`Questions.lean`): proves the universal iff classification `forall_nonneg_hasLeastRearrangement_iff`, bundles it with the open-set and pairwise distinct positive rational counterexample theorems into `cyclic_shift_least_numerical_range_rearrangement`, and registers the settled `@[open_question]` declaration `CyclicShiftLeastNumericalRangeRearrangement` for `#frontier`.

Scope note (matching `experiments/cyclic-shift-rearrangement/sources.md`): existence in orders `n = 4, 5` is attributed to Chien, Kirkland, Li, and Nakazato (LAA 2023, Theorems 4.4 and 5.3), and the numerical `n = 6` failure observation is attributed to Marionnet (LAA 737, 2026, Remark 4.1). The contribution formalized here is the uniform all-order proof for every `n ≥ 6` (with open sets containing pairwise distinct positive rational counterexamples arbitrarily close to equal weights) together with the unified dimensional classification. Gau's greatest numerical range theorem (Theorem 2.1, doi:10.1016/j.laa.2023.11.017), higher-order numerical-radius minimizer classifications, and the explicit integer-multiset controls in `experiments/cyclic-shift-rearrangement/` are separate and not formalized here.

All proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `native_decide`, and no broad `import Mathlib`.

## Verification

Build and audit all seven modules from the repository root:

```bash
lake build TruthMines.CyclicShiftRearrangement.Questions
python3 tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/CyclicShiftRearrangement/*.lean
python3 -E -B -O experiments/cyclic-shift-rearrangement/verify.py
python3 -E -B -O experiments/cyclic-shift-rearrangement/independent.py
```

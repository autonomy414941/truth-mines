# 12-Point Rank-3 Oriented Matroid with a Disconnected Realization Space

This directory contains a complete, zero-`sorry`, zero-`native_decide` Lean 4 formalization of the 12-point disconnected realization space theorem from `experiments/smallest-disconnected-realization-space/README.md`, directly over Mathlib's `Matrix.det` and quotient topology:

1. **Rank-3 chirotopes and quotient realization spaces** (`Defs.lean`): defines `bracket X i j k = (X.submatrix id ![i, j, k]).det`, `matrixChirotope`, unquotiented sets `RealizationSet χ` and `PosRealizationSet χ`, Tsukamoto's quotient realization space `RealizationSpace χ = {X ∈ ℝ^{3×n} : χ_X = ±χ} / GL(3, ℝ)`, the positive quotient `PosRealizationSpace χ = {X : χ_X = χ} / GL⁺(3, ℝ)`, signed automorphisms `IsSignedAutomorphism`, and the relabeling quotient `RelabelingQuotient χ`.
2. **Explicit 12-point realizations and kernel verification** (`ChirotopeData.lean`): defines the explicit integer `3 × 12` matrices `matX1`, `matX2` and chirotope `chi12`, proves in the Lean kernel via `decide` (no `native_decide`) that `matX1` and `matX2` have identical signs on all `12^3` ordered triples (`220` unordered 3-subsets) and that the vanishing brackets on distinct triples are precisely the `16` triples of the `13` lines, and proves the integer-coefficient polynomial cross-product identities and factorization `det3 (P_2, P_11, P_12) = (s - 1)^2 (s^2 - t + 1) (s t - s + 1)`.
3. **Projective frame normalization and cross-product induction** (`Normalization.lean`): constructs the explicit `GL(3, ℝ)`-equivariant continuous matrix `normMatrix X` (`N_X`), extracts the continuous `GL(3, ℝ)`-invariant parameter map `paramMap : RealizationSpace chi12 → ℝ × ℝ`, proves every column of `N_X * X` is a nonzero scalar multiple of `paramVec k s t`, and deduces that `sepPoly (s, t) = s t - s + 1` never vanishes on `RealizationSet chi12` or `RealizationSpace chi12`.
4. **Disconnectedness, distinct connected components, and non-existence of paths** (`Disconnected.lean`): proves `sepOnSpace classX1 = 1/2` and `sepOnSpace classX2 = -1/2`, constructs the homeomorphism `RealizationSpace chi12 ≃ₜ PosRealizationSpace chi12`, and establishes `¬ IsPreconnected`, `¬ IsConnected`, `¬ ConnectedSpace`, `connectedComponent ... ≠ connectedComponent ...`, `¬ Joined`, and `IsEmpty (Path ...)` for `RealizationSpace chi12`, `PosRealizationSpace chi12`, `RealizationSet chi12`, and `PosRealizationSet chi12`.
5. **Trivial signed automorphisms and relabeling quotient** (`Automorphisms.lean`): proves via the collinearity-degree invariant and unique-collinear propagation (zero backtracking, pure kernel `decide`) that even the unoriented matroid of `chi12` has trivial automorphism group (`π = 1`), hence `IsSignedAutomorphism chi12 π ε → π = 1 ∧ ε = 1`, yielding `RelabelingQuotient chi12 ≃ₜ RealizationSpace chi12` and disconnectedness, distinct connected components, and path-separation of the relabeling quotient.
6. **Frontier registration** (`Questions.lean`): bundles all results into `twelve_point_disconnected_realization_space`, provides the existential headline theorem `exists_twelve_point_disconnected_realization_space`, and registers the settled `@[open_question]` declaration `TwelvePointDisconnectedRealizationSpace` for `#frontier`.

Scope note (matching `experiments/smallest-disconnected-realization-space/README.md` and `prior-work.md`): this formalizes the explicit 12-element construction improving Tsukamoto's (2013) 13-element upper bound on the minimum number of elements of a rank-3 oriented matroid with a disconnected realization space. The cited literature lower bound (contractibility for fewer than 9 elements, Tsukamoto 2013), connectedness on 9–11 elements, acyclic reorientations / affine point configurations, and the 940-class computational search in `experiments/` are not formalized here.

All proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `native_decide`, and no broad `import Mathlib`.

## Verification

Build and audit all six modules from the repository root:

```bash
lake build TruthMines.DisconnectedRealizationSpace.Questions
python3 tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/DisconnectedRealizationSpace/*.lean
python3 -E -B -O experiments/smallest-disconnected-realization-space/verify.py
```

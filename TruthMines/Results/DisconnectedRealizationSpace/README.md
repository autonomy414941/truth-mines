# 12-Point Rank-3 Oriented Matroid with a Disconnected Realization Space

This directory contains a complete, zero-`sorry`, zero-`native_decide` Lean 4 formalization of the
12-point disconnected realization space theorem directly over Mathlib's `Matrix.det` and quotient
topology:

1. **Core statement definitions** (`Statement/Defs.lean`, `Statement.lean`): defines rank-3
   chirotopes, `bracket X i j k = (X.submatrix id ![i, j, k]).det`, `matrixChirotope`, unquotiented
   sets `RealizationSet χ` and `PosRealizationSet χ`, Tsukamoto's quotient realization space
   `RealizationSpace χ = {X ∈ ℝ^{3×n} : χ_X = ±χ} / GL(3, ℝ)`, the positive quotient
   `PosRealizationSpace χ = {X : χ_X = χ} / GL⁺(3, ℝ)`, signed automorphisms
   `IsSignedAutomorphism`, the relabeling quotient `RelabelingQuotient χ`, the explicit integer
   realizations `matX1`, `matX2`, chirotope `chi12`, the 13 lines / 16 zero brackets, the
   parameterized vectors `paramVec`, `paramMap`, `sepOnSpace`, and the two headline claims
   `Claim.disconnectedRealizationSpace12_proved` and
   `Claim.exists_disconnected_realization_space_12_points`.
2. **Determinant, sign, and cross-product identities** (`Defs.lean`): elementary `det3`, `dot3`,
   `cross3`, sign, and continuity lemmas.
3. **Explicit 12-point realizations and kernel verification** (`ChirotopeData.lean`): proves in the
   Lean kernel via `decide` (no `native_decide`) that `matX1` and `matX2` have identical signs on
   all `12^3` ordered triples (`220` unordered 3-subsets) and that the vanishing brackets on
   distinct triples are precisely the `16` triples of the `13` lines, and proves the polynomial
   cross-product identities and factorization
   `det3 (P_2, P_11, P_12) = (s - 1)^2 (s^2 - t + 1) (s t - s + 1)`.
4. **Projective frame normalization and cross-product induction** (`Normalization.lean`): proves
   `GL(3, ℝ)`-equivariance and continuity of `normMatrix X` (`N_X`), continuity of `paramMap`,
   column alignment with `paramVec k s t`, and non-vanishing of `sepPoly (s, t) = s t - s + 1` on
   `RealizationSet chi12` and `RealizationSpace chi12`.
5. **Disconnectedness, distinct connected components, and non-existence of paths** (`Disconnected.lean`):
   proves `sepOnSpace classX1 = 1/2` and `sepOnSpace classX2 = -1/2`, constructs the homeomorphism
   `RealizationSpace chi12 ≃ₜ PosRealizationSpace chi12`, and establishes `¬ IsPreconnected`,
   `¬ IsConnected`, `¬ ConnectedSpace`, `connectedComponent ... ≠ connectedComponent ...`,
   `¬ Joined`, and `IsEmpty (Path ...)` for `RealizationSpace chi12`, `PosRealizationSpace chi12`,
   `RealizationSet chi12`, and `PosRealizationSet chi12`.
6. **Trivial signed automorphisms and relabeling quotient** (`Automorphisms.lean`): proves via the
   collinearity-degree invariant and unique-collinear propagation (zero backtracking, pure kernel
   `decide`) that even the unoriented matroid of `chi12` has trivial automorphism group (`π = 1`),
   hence `IsSignedAutomorphism chi12 π ε → π = 1 ∧ ε = 1`, yielding
   `RelabelingQuotient chi12 ≃ₜ RealizationSpace chi12` and disconnectedness of the relabeling
   quotient.
7. **Exported proofs** (`Solution.lean`): proves `disconnectedRealizationSpace12_proved` and
   `exists_disconnected_realization_space_12_points`.

Scope note: this formalizes the explicit 12-element construction improving Tsukamoto's (2013)
13-element upper bound on the minimum number of elements of a rank-3 oriented matroid with a
disconnected realization space. The cited literature lower bound (contractibility for fewer than 9
elements, Tsukamoto 2013), connectedness on 9–11 elements, and acyclic reorientations / affine
point configurations are not formalized here.

All proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry`, no `native_decide`, and no broad `import Mathlib`.

## Verification

Build and audit all modules from the repository root:

```bash
lake build TruthMines.Results.DisconnectedRealizationSpace.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/DisconnectedRealizationSpace/*.lean TruthMines/Results/DisconnectedRealizationSpace/Statement/*.lean
```

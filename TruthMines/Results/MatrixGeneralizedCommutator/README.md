# Generalized Commutators on Matrix Algebras `M_n(F)`

This directory formalizes the complete affirmative resolution and exact subspace classification of Question 7.2 (`q:CSA subspace`) of Thiago Castilho de Mello and Prachi Saini, *Generalized commutator on octonion algebra* (`arXiv:2610.04466`), for the full matrix algebra `R = M_n(F)` over every field `F` (arbitrary characteristic, including `𝔽_2`) and every `n : ℕ`. Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Source problem

Question 7.2 (`q:CSA subspace`) of `arXiv:2610.04466` (where Section 2 imposes the standing assumption `char F ≠ 2`) asks, for a central simple algebra `R` over a field `F` of degree `n ≥ 3`, for which `A, B ∈ R` the image of the generalized commutator
```text
g_{A, B}(X, Y) = A * X * Y - B * Y * X
```
is an `F`-vector subspace of `R`, and in particular whether it is always an `F`-vector subspace when `R = M_n(F)`.

We settle the split central simple algebra case `R = M_n(F)` completely over every field `F` — including characteristic `2` (universe-polymorphic `F : Type*` in `Main.lean`; instantiated at `F : Type` in `Statement.lean` / `Solution.lean`) — and every `n : ℕ` (covering all degrees `n ≥ 3` asked in Question 7.2, reproving `n = 2`, covering `n = 1`, and including the degenerate zero-ring boundary `n = 0` where the image is `{0}`), with an exact three-way classification:

1. **`A = B` and `IsUnit A`**: `Im(g_{A, A}) = { Z | (A⁻¹ * Z).trace = 0 } = A * sl_n(F)`.
2. **`A = B` and `¬ IsUnit A`**: `Im(g_{A, A}) = { Z | ∃ M, Z = A * M } = A * M_n(F)`.
3. **`A ≠ B`**: `Im(g_{A, B}) = { Z | ∃ X Y, Z = A * X + B * Y } = A * M_n(F) + B * M_n(F)`. Moreover, there exists a **single invertible matrix** `X ∈ GL_n(F)` such that the linear map `Y ↦ A * X * Y - B * Y * X` maps onto the entire subspace `A * M_n(F) + B * M_n(F)`.

## Proof architecture

1. **Self-contained Albert–Muckenhoupt–Shoda theorem (`AlbertMuckenhouptShoda.lean`)**:
   - Proves `exists_commutator_of_trace_eq_zero` over every field `F` and every `n : ℕ` without rational canonical form or PID structure theory.
   - Builds a Krylov chain basis and reorders it into non-last chain vectors (`m`) followed by last chain vectors (`r`), conjugating any trace-zero matrix into a `2 × 2` block matrix with strictly lower triangular top-left block and trace-zero upper triangular bottom-right block.
   - Solves the diagonal blocks via explicit telescoping formulas for `L * B - B * L` and `U * B - B * U`, and solves the off-diagonal blocks via finite nilpotent Sylvester series for `L * Y - Y * (1 + U)` and `(1 + U) * Y - Y * L`.
   - Proves `exists_leftMul_commutator_of_not_isUnit` by shifting any matrix `M` by `M.trace • N` for a rank-one trace-one matrix `N` satisfying `A * N = 0`.
2. **Pencil equivalence, trace duality, and row completion (`PencilReduction.lean`)**:
   - Characterizes `rightIdealSum A B = A * M_n(F) + B * M_n(F)` via column membership in `colSpace A ⊔ colSpace B`.
   - Proves trace duality (`surjective_genCommLinearMap_of_adjoint_injective`): `Y ↦ A * X * Y - B * Y * X` is surjective on `M_n(F)` whenever `V * A * X = X * V * B → V = 0`.
   - Proves the row-completion reduction (`exists_row_completed_pencil_of_ne`): left-multiplying by an invertible matrix `P` to clear bottom zero rows and extending the top rows of `P * A` by linearly independent rows reduces any `A ≠ B` to a full-span pair `colSpace Ã ⊔ colSpace B̃ = ⊤` with the exact same witness `X`.
3. **Single invertible surjectivity witness (`SurjectivityWitness.lean`)**:
   - **Subcase A (`IsUnit A`)**: reduces to `A = 1`, `B = 1 + M` (`M ≠ 0`). Takes `X = 1` when `IsUnit M`; otherwise conjugates so column `0` of `M` is `e_{n-1}`, peels off a strictly upper triangular `N` leaving superdiagonal `1`, sets `X = 1 + N`, proves `IsUnit (M - N)` directly by triangular back-substitution (no determinant needed), and iterates `V = (X⁻¹ - 1) * V * (X * (M - N)⁻¹)` `n` times.
   - **Subcase B (`IsUnit B`)**: 5-line dual of Subcase A via `X ↦ X⁻¹` and swapping `(A, B)`.
   - **Subcase C (`¬ IsUnit A ∧ ¬ IsUnit B`)**: decomposes `F^n = C_left ⊕ C_mid ⊕ C_right`, reduces by strict pencil equivalence to `B = diag(0, I_b)` and `A = [U; 0]` with `U` full row rank `a`, extends `U` to an invertible matrix `Ũ`, sets `X = Ũ⁻¹ * diag(S_a, I)` for the cyclic shift `S_a`, and runs a unified column chase proving `V = 0`.
4. **Main theorems and frontier registration (`Main.lean`, `Statement.lean` / `Solution.lean`)**:
   - Exports the complete subspace theorem, the exact three-way classification, and the single invertible witness theorem, and registers the two settled questions in `TruthMines.Frontier`.

## File inventory

- `AlbertMuckenhouptShoda.lean`: lower/upper shift commutators, nilpotent Sylvester series, Krylov-permutation block basis, `exists_commutator_of_trace_eq_zero`, and `exists_leftMul_commutator_of_not_isUnit`.
- `PencilReduction.lean`: `generalizedCommutator`, `generalizedCommutatorImage`, `colSpace`, `rightIdealSum`, strict pencil equivalence, trace duality, and `exists_row_completed_pencil_of_ne`.
- `SurjectivityWitness.lean`: non-scalar independent pair lemma, nilpotent iteration, Subcases A, B, and C, and `exists_unit_adjoint_injective_of_ne_of_colSpace_sup_eq_top`.
- `Main.lean`: `generalizedCommutatorImage_eq_of_eq_isUnit`, `generalizedCommutatorImage_eq_of_eq_not_isUnit`, `exists_unit_surjective_generalizedCommutator_of_ne`, `generalizedCommutatorImage_eq_of_ne`, and `exists_submodule_generalizedCommutatorImage`.
- `Statement.lean` / `Solution.lean`: registers `MatrixGeneralizedCommutatorIsSubspace` (proved) and `MatrixGeneralizedCommutatorExactClassification` (proved) for `#frontier` and `#frontier_json`.

## Scope notes on non-split central simple algebras

- For distinct coefficients `A ≠ B` in any finite-dimensional central simple algebra `R` over `F`, the same subspace conclusion `Im(g_{A, B}) = A * R + B * R` follows mathematically from the split `M_n(F)` theorem (over finite `F` via Wedderburn's little theorem `R ≅ M_n(F)`, and over infinite `F` via a splitting field and Zariski density of the nonvanishing maximal minor of `Y ↦ A * X * Y - B * Y * X`), though only the split `M_n(F)` theorem is formalized in Lean here.
- For equal coefficients `A = B ≠ 0` on a central division algebra `D`, de Mello and Saini note directly before Question 7.2 that the universal subspace statement already fails in degree `4` by Jang (`arXiv:2607.20315v2`), who exhibited a degree-`4` division algebra with a reduced-trace-zero non-commutator; characterizing the exact `(R, A, B)` locus for non-split central simple algebras remains open in general.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines
python3 -B tools/verify_lean.py --json TruthMines/Results/MatrixGeneralizedCommutator/*.lean
python3 -B -m mining
```

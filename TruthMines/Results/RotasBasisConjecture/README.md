# Rota's Basis Conjecture (`TruthMines.Results.RotasBasisConjecture`)

Pure-kernel Lean 4 formalization of all-length circulant rectangular Rota decompositions and
offline common-flag Rota basis theorems for arbitrary abstract matroids and paving matroid families
(`Matroid α`, without field-representability or ground-set finiteness assumptions). All proofs are
kernel-verified on the three standard axioms `[propext, Classical.choice, Quot.sound]` (`0 sorry`,
`0 native_decide`).

## Main Machine-Checked Results

1. **All-Length Circulant Rank-3 Rectangular Rota Decomposition via Local `2 × 2` Splice**
   (`Defs.lean`, `Rank3Splice.lean`):
   - `rank3_2x2_splice`, `circulant_rank3_rectangular_rota`: proves `HasCirculantBandDecomposition M 3 n`
     for every abstract matroid `M : Matroid α` and every `n : ℕ` (`m = n + 1` rows of rank-`3`
     bases). Here `m = 1` (`n = 0`) and `m = 2` (`n = 1`, via `2 × 3` symmetric basis exchange) are
     degenerate cyclic wrap-around base cases where a `3`-element window revisits a row, `m = 3`
     (`n = 2`) is a pure-kernel Lean 4 re-proof of Wendy Chan's `3 × 3` rank-`3` matroid theorem
     (`chan_rank3_rotas_basis`, *Discrete Math.* 146 (1995), 299–302), and for every `m = n + 1 ≥ 4`
     the local `2 × 2` inductive splice `rank3_2x2_splice` produces `m` distinct-row circulant
     `3`-band bases `s ↦ A ((j - s) mod m) (π ((j - s) mod m) s)`.
   - **Comparison with partial-transversal Rota theorems**:
     Dani Kotlar and Ran Ziv (*J. Graph Theory* 73 (2013), 296–304; *SIAM J. Discrete Math.* 27
     (2013), 1274–1286) proved partial transversal and partition results for general rank `r` that
     do not yield `m` circulant `3`-band bases across arbitrary `m ≥ 4`.
     `circulant_rank3_rectangular_rota` supplies the exact circulant `3`-band structure across all
     `m ≥ 3` needed for multi-step common-flag gluing.
   - **Non-disjoint rows**: `MatroidRotasBasisProp` and `HasCirculantBandDecomposition` take
     injective row enumerations `B i : Fin r → α` without requiring `Set.range (B i)` to be pairwise
     disjoint across distinct rows `i ≠ i'`, recovering Rosa Huang and Gian-Carlo Rota's classical
     disjoint-bases formulation (*Discrete Math.* 128 (1994), 225–236) when the rows are disjoint.
2. **Offline All-Bases-Adapted Common-Flag Rota Theorem for Quotient Rank Increments `≤ 3`**
   (`CommonFlagCirculantBands.lean`):
   - `minor_quotient_isBase_iff`, `restrict_minor_splitting`, `isBase_iUnion_of_quotient_bases`,
     `common_flag_rotas_basis_of_step_circulant_bands`: minor-quotient basis splitting and
     multi-step offset-shifted circulant band gluing for arbitrary `Matroid α`.
   - `common_flag_rank_increment_le3_rotas_basis`: Eren Ercan (*"Rota's basis conjecture in
     dimension and characteristic p"*, `arXiv:2612.11136`, December 2026, §5.2, Theorem 28) proved
     an **online, irrevocable, unrestricted-last-basis** common-flag theorem for matroids when all
     quotient rank increments satisfy `r_s ∈ {1, 2}`, and showed that increment `3` fails in that
     online unrestricted-last-basis setting even over `ℂ`. In contrast, when **all** `n + 1` bases
     of an arbitrary abstract matroid `M : Matroid α` are adapted offline to a common flag
     `∅ = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_k` whose minor quotients `(M ↾ F_{s+1}) ／ F_s` have rank increments
     `r_s ∈ {1, 2, 3}`, offset-shifted circulant band gluing yields a full `(n + 1) × (n + 1)` Rota
     transversal basis decomposition, with explicit odd-rank specializations
     `rank5_flag_3_2_rotas_basis` (`5 = 3 + 2`), `rank7_flag_3_2_2_rotas_basis` (`7 = 3 + 2 + 2`),
     `rank7_flag_3_3_1_rotas_basis` (`7 = 3 + 3 + 1`), and `rank9_flag_3_3_3_rotas_basis`
     (`9 = 3 + 3 + 3`).
3. **All-Length Circulant Rectangular Rota Decompositions for Paving Matroid Families**
   (`PavingCirculantBands.lean`):
   - `IsPaving`, `isPaving_iff_indep_of_isBase`, `IsPaving.contract_singleton_restrict`,
     `paving_cyclic_daisy_chain`, `universal_one_row_twist`, `multi_paving_rank3_circulant`.
   - `multi_paving_circulant_band_rota`: for every rank `r ≥ 3`, every cyclic length `m = n + 1 ≥ 1`,
     every `n + 1` pairwise disjoint `r`-element rows `A`, and every `(n + 1)`-tuple of rank-`r`
     paving matroids `M : Fin (n + 1) → Matroid α` containing all rows in their ground sets with
     `(M i).IsBase (Set.range (A i))`, there exist row permutations `π` making every circulant
     `r`-window `s ↦ A (cycSub j s.1) (π (cycSub j s.1) s)` an injective base of `M j`.
   - **Comparison with Geelen–Humphries (2006)**:
     Jim Geelen and Peter J. Humphries (*SIAM J. Discrete Math.* 20 (2006), 1042–1045, Theorem 1.1)
     proved the square (`m = r`) theorem for `r` pairwise disjoint bases of `r` (not necessarily
     identical) rank-`r` paving matroids; in that square case, circulant window indexing follows by
     re-indexing each row's permutation and infinite ground sets reduce to the finite union of the
     input bases. The new advance of `multi_paving_circulant_band_rota` (and its single-matroid
     all-rank specialization `paving_disjoint_circulant_band_rota`, `r ≥ 1`, used by
     `CommonFlagPavingGluing.lean`) is realizing **prescribed length-`r` circulant window supports
     `{j, j - 1, …, j - (r - 1)} mod m` across arbitrary non-square cyclic lengths `m = n + 1`**
     for pairwise disjoint rows — yielding `m` distinct-row `r`-element transversals when `m > r`
     (and injective `r`-element bases wrapping around repeated rows modulo `m` when `1 ≤ m < r`),
     and supplying the exact `r_s × (n + 1)` circulant band decompositions needed for common-flag
     gluing when `r_s < n + 1`.
4. **Unbounded-Increment Offline Common-Flag Gluing and Hypothesis-Satisfiability Witnesses**
   (`CommonFlagPavingGluing.lean`):
   - `common_flag_paving_or_le3_rotas_basis`, `common_flag_paving_or_le3_disjoint_rotas_basis`:
     lifts `common_flag_rank_increment_le3_rotas_basis` to arbitrary unbounded positive increments
     `r_s ≥ 1` whenever every step `s` with `r_s ≥ 4` has a paving minor quotient
     `IsPaving ((M ↾ F_{s+1}) ／ F_s)` and pairwise disjoint step-`s` row slices.
   - `sparsePavingOnUniv`, `vamosMatroid`, `vamosMatroid_isPaving_and_nonUniform`,
     `extendedVamosFanoSumMatroid`, `vamosFano_nonPaving_commonFlag_witness`: machine-checks
     `IsPaving vamosMatroid` together with an explicit `4`-element base `{0, 2, 4, 6}` and
     `4`-element circuit `{0, 1, 2, 3}` on the classical rank-`4` Vámos sparse paving matroid `V_8`
     (known in the literature to be non-representable over every field while being strongly
     base-orderable as a sparse paving matroid; J. E. Bonin and T. J. Savitsky, *Linear Algebra
     Appl.* 488 (2016), 396–429, p. 398), and uses a concrete rank-`7` direct sum
     `extendedVamosFanoSumMatroid` satisfying `¬IsPaving extendedVamosFanoSumMatroid` as a joint
     hypothesis-satisfiability witness for `common_flag_paving_or_le3_disjoint_rotas_basis` at step
     increments `(4, 3)`.
5. **Public Statement and Solution** (`Statement.lean`, `Solution.lean`): defines and proves the four public claims `Claim.allLengthCirculantRank3RotaDecomposition`, `Claim.offlineCommonFlagRankIncrementLe3Rota`, `Claim.allLengthMultiPavingCirculantBandRota`, and `Claim.offlineCommonFlagPavingOrLe3Rota`.

## Verification

```bash
lake build TruthMines.Results.RotasBasisConjecture.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/RotasBasisConjecture/*.lean
```

# Number-Field Erdős–Szemerédi Sum-Product Bounds and Effective Zilber–Pink Reductions

Pure-kernel Lean 4 formalization, exact non-weakening reductions, unconditional base slices,
exponential threshold lower bounds, and structural Lie-lattice / Habegger–Pila theorems for three
statements from Levent Alpöge's 2026 41-statement release (`ErdosSzemeredi.lean`,
`ZilberPinkConjecture.lean`, and `ZilberPinkHeights.lean`).

## Modules and Main Results

### 1. `ErdosSzemerediSumProductAndThresholds.lean` (`ErdosSzemeredi.lean`)
- **Verbatim Primary Definitions & Primitive Recursiveness**:
  - Formalizes `sums`, `prods`, `tower`, `SumProductWith`, `ManyFoldWith`, `ThreeSets`,
    `ManyTerms`, and `ErdosSzemerediStatement` verbatim, together with `primrec₂_tower`,
    `computable₂_tower`, `sums_two_eq_add`, `prods_two_eq_mul`, and `sums_succ_eq_add`.
- **Torsion-Free Sumset Lower Bound & Unconditional `n = 0` Slices**:
  - `card_add_sub_one_le_card_add` and `mul_card_sub_one_add_one_le_card_sums`: prove
    `#A + #B - 1 ≤ #(A + B)` and `h * (#A - 1) + 1 ≤ #(sums h A)` over **every** number field `F`
    via the `ℚ`-basis isomorphism `F ≃ₗ[ℚ] (Fin [F:ℚ] → ℚ)` and translation-invariant
    lexicographic order `Lex (Fin [F:ℚ] → ℚ)`.
  - `sumProduct_at_n_zero`, `threeSets_holds_at_n_zero`, and `manyFold_at_h_two_n_zero`:
    settle unconditionally the `n = 0` slice of `SumProductWith` (for `N ≥ 2`), the `n = 0` slice
    of `ThreeSets`, and the `(h = 2, n = 0)` slice of `ManyFoldWith`.
- **Unconditional Reduction from `SumProductWith` to 2-Fold `ManyFoldWith`**:
  - `sumProductWith_implies_twoFold_manyFold`: proves unconditionally that `SumProductWith N₀`
    implies `(#A)^(2 - 1 / (n + 1)) ≤ max 4 (N₀ d n ^ 2) * max (#(sums 2 A)) (#(prods 2 A))` across
    all number fields `F` (`[F : ℚ] ≤ d`) and all nonempty `A : Finset F` (even when `0 ∈ A`).
- **Exponential Threshold Lower Bound & Hypothesis Sharpness**:
  - `dyadicGeomFinset_card_mul`, `dyadicGeomFinset_card_add`, and
    `exponential_lower_bound_on_sumProduct_threshold`: evaluate `#(A_M * A_M) = 2M - 1` and
    `#(A_M + A_M) = M(M + 1) / 2` on `A_M = {1, 2, ..., 2^{M-1}} ⊂ ℚ`, proving that every valid
    threshold `N₀` satisfying `SumProductWith N₀` obeys `(8 / 5 : ℝ)^(n + 1) - 1 < N₀ d n` for all
    `d ≥ 1` and `n ≥ 3`.
  - `not_sumProduct_without_zero_notMem_C` and `not_manyFold_over_zmod`: prove necessity of
    `(0 : F) ∉ C` and failure over prime finite fields `ZMod p`.

### 2. `ZilberPinkOptimalAtypicalAndCartan.lean` (`ZilberPinkConjecture.lean` & `ZilberPinkHeights.lean`)
- **Verbatim Primary Definitions**:
  - Formalizes all structures and propositions of `PureShimura`, `OptimalSubvarieties`,
    `MixedShimura`, `PureShimuraBounds`, `MixedShimuraBounds`, and `MixedShimuraBounds.Models`
    verbatim from `ZilberPinkConjecture.lean` and `ZilberPinkHeights.lean`, defining
    `ZilberPinkConjectureStatement` and `ZilberPinkHeightsStatement`.
- **Abstract Habegger–Pila Optimal-to-Atypical Reduction (`optFinite_implies_atypFinite`)**:
  - Proves `subvariety_ssubset_krullDimension_lt`, `defect_eq_of_isLeast_special`,
    `exists_optimal_superset_le_defect`, `optFinite_implies_atypFinite`, and
    `zilberPinkHolds_iff_without_atypFinite` in full generality over `OptimalSubvarieties`.
- **Quantitative Exhaustion & Exact Non-Weakening Collapse of `ZilberPinkConjectureStatement`**:
  - Proves `pureShimura_closed_eq_optimal_closed`, `exists_small_and_index_of_pure_arithmetic`,
    `exists_small_and_index_of_mixed_arithmetic` (via Noetherian finite generation of
    `D.u ≤ (Fin n → ℚ)`), and `zilberPinkConjectureStatement_iff_wellDefined_and_effectiveBounds`,
    collapsing all four qualitative pure and mixed `OptFinite` and `AtypFinite` conjuncts onto
    structural `WellDefined`ness plus `PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound`.
- **Cartan Involution, Killing Semisimplicity, Abelian Obstruction, & Seed-Model Reduction**:
  - Proves `adjoint_sq_involution_of_periodPoint` (`(1 + 2 (ad J)²)² = 1`),
    `killingMatrix_det_ne_zero_of_periodPoint`, `killingMatrix_rat_det_ne_zero_of_periodPoint`,
    `periodPoints_empty_of_abelian_lieLattice` (`1 ≤ n`, `L.c = 0`), and
    `anyModelBounds_and_seed_imply_modelHeights`.

### 3. `Questions.lean`
- Registers the six settled reductions, threshold lower bounds, and obstructions alongside the
  three open frontier conjectures (`AlpogeErdosSzemerediConjecture`, `AlpogeZilberPinkConjecture`,
  `AlpogeZilberPinkHeightsConjecture`) under `@[open_question, search_keys ...]`.

## Primary Sources
- Levent Alpöge, 41 Lean statement files (`ErdosSzemeredi.lean`, `ZilberPinkConjecture.lean`,
  `ZilberPinkHeights.lean`, 2026-12-07):
  `https://huggingface.co/datasets/nielsr/alpoge-lean-statements`
- Compiled statements PDF:
  `https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf`
- Structural analysis note (§11):
  `https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf`

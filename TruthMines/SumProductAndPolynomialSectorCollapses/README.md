# All-`h ≥ 2` Number-Field Sum-Product Collapse (`ThreeSets → ManyTerms`) and Binary Polynomial Sector & Composition Bounds

## Problem Statement and Relationship to Prior Work

In Levent Alpöge's December 7, 2026 release of 41 Lean 4 statement files
([`nielsr/alpoge-lean-statements`](https://huggingface.co/datasets/nielsr/alpoge-lean-statements);
compiled statements [`alpoge-statements.pdf`](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf);
companion analysis [`forty-one-statements-detective.pdf`](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf)):

- **`ErdosSzemeredi.lean` (`ErdosSzemeredi.Statement`)** conjoins the 3-set number-field sum-product inequality `ThreeSets` (`SumProductWith` at height-9 tower `tower 9 (10^9 (n + 1)^2 + d)`) and the `h`-fold sum-product inequality `ManyTerms` (`ManyFoldWith` across all `2 ≤ h` at `tower 9 (10^9 h^4 (n + 1)^2 + d + 1)`). Earlier work in `TruthMines.ErdosSzemerediAndZilberPink` proved only the `h = 2` special case from `SumProductWith`, leaving all `h ≥ 3` and the 2-to-1 collapse of `ErdosSzemeredi.Statement` open.
- **`PolynomialValues.lean` (`PolynomialValues.Statement`)** conjoins `FewIfBelow` (`LandauFew` value-count bound `#T ≤ C N / √(log N)` for bounded-below integer evaluations) with `DegreeTwo` and `SectorPacking` (quadraticity and slope rationality of polynomials bijecting `{z : ℕ × ℕ | z.2 ≤ α z.1}` onto `ℕ`). Earlier work in `TruthMines.RothThueAndSkolemPositivity` handled only `totalDegree ≤ 1` for `FewIfBelow` and only integer/reciprocal-integer slopes `α ∈ ℕ ∪ {1 / m}` for `SectorPacking`.

This package settles the all-`h ≥ 2` `ThreeSets → ManyTerms` collapse and four unconditional quadratic sector / univariate-composition theorems for `PolynomialValues.lean` in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Verified Main Results

### 1. All-`h ≥ 2` Grid-Walk Deduction `ThreeSets → ManyTerms` & Exact 2-to-1 Collapse (`ErdosSzemerediManyFoldCollapse.lean`)

- **Two-Dimensional `(k, l)` Grid-Walk Theorem (`sumProductWith_grid_walk`)**:
  Under `SumProductWith N₀`, starting at `(k, l) = (1, 1)` on a zero-free nonempty set `A'` (`finrank ℚ F ≤ d`) and applying `SumProductWith N₀` to `(A', sums k A', prods l A', N)` whenever `k < h ∧ l < h` increments either `k` or `l` at every step until `k = h` or `l = h`, yielding `(#A')^h * N^{-(h - 1)/(m + 1)} ≤ max (#(sums h A')) (#(prods h A'))`.
- **Arbitrary-Schedule Deduction & Height-9 Tower Dominance (`sumProductWith_implies_manyFoldWith`, `two_pow_mul_tower_nine_pow_le_succ`, `threeSets_implies_manyTerms`, `erdosSzemerediStatement_iff_threeSets`)**:
  Choosing `m = h^2 (n + 1) - 1` (`m + 1 = h^2 (n + 1)`) and exploiting `max (#(sums h A')) (#(prods h A')) ≤ (#A')^h` proves `SumProductWith N₀ → ManyFoldWith (manyFoldFromSumProduct N₀)` for every schedule `N₀`, proves `2^h * (max 2 (tower 9 X))^h ≤ tower 9 (X + 1)` for `2 ≤ h ≤ X`, deduces `ThreeSets → ManyTerms` across all `h ≥ 2`, and collapses `ErdosSzemerediStatement ↔ ThreeSets` without weakening.
- **Exponential-in-`h` Constant Lower Bound (`manyFoldWith_const_lower_bound`)**:
  Evaluating `A = {0, 1} ⊂ ℚ` (`#(sums h A) ≤ h + 1`, `#(prods h A) ≤ 2`) proves `2^{h - 1/(n + 1)} ≤ c(h, d, n) * (h + 1)` for every valid `ManyFoldWith c` schedule (`2 ≤ h`, `1 ≤ d`).

### 2. Quadratic Sector Half-Integrality, Lew–Rosenberg Slopes `u^2 / (u + 1)`, Split-Hyperbolic Barriers & Composition `LandauFew` (`PolynomialValuesQuadraticAndCompositionBounds.lean`)

- **Half-Integrality & Rationality of Degree-`≤ 2` Sector Polynomials (`sector_quadratic_two_mul_coeffs_int`, `sector_quadratic_coeffs_rat`)**:
  For every `0 < α` and `f : MvPolynomial (Fin 2) ℝ` with `f.totalDegree ≤ 2` taking integer values on `{z : ℕ × ℕ | z.2 ≤ α z.1}`, finite differences at `(0,0), (1,0), (2,0)` and `(x₀, 0), (x₀, 1), (x₀, 2), (x₀ + 1, 0), (x₀ + 1, 1)` (`x₀ = ⌈2 / α⌉ + 1`) prove `2 * f.coeff m ∈ ℤ` (with `f.coeff 0, f.coeff (e₀ + e₁) ∈ ℤ`), hence `f.coeff m ∈ ℚ` for all `m`.
- **Lew–Rosenberg Non-Integer Non-Reciprocal Rational Family (`sectorPacking_lewRosenberg_family`, `not_int_and_not_inv_nat_of_two_le`)**:
  For every `u ≥ 1`, `lewRosenbergPoly u = (1/2)(u X₀ - X₁)(u X₀ - X₁ - 1) + X₀` has total degree `2` and bijects `{z : ℕ × ℕ | z.2 ≤ (u^2 / (u + 1)) z.1}` onto `ℕ`; for every `u ≥ 2`, `u^2 / (u + 1)` (`4/3, 9/4, 16/5, ...`) is neither an integer nor `1 / m` (`m ∈ ℕ`).
- **Split-Hyperbolic Sector Non-Injectivity Barrier (`not_injOn_sector_of_split_hyperbolic`)**:
  For every `0 < α`, `1 ≤ u`, `a ≠ 0`, and `c : ℝ`, `a X₀ (u X₀ + X₁) + c` admits arbitrarily large distinct collisions `(k(uk + 1), 2(uk + 1)) ≠ (k(uk + 2), 1)` inside `{z : ℕ × ℕ | z.2 ≤ α z.1}` and never satisfies `Set.InjOn`.
- **Unconditional `LandauFew` for Degree-`≥ 2` Univariate Compositions (`landauFew_of_aeval_degree_ge_two`, `fewIfBelow_of_aeval_degree_ge_two`)**:
  For every `h : MvPolynomial (Fin 2) ℤ` and `P : Polynomial ℚ` with `2 ≤ P.natDegree`, `Polynomial.aeval (MvPolynomial.map (Int.castRingHom ℚ) h) P` unconditionally satisfies `LandauFew` (`#T ≤ (2 K + 1) √N ≤ (2 K + 1) N / √(log N)` for all `N ≥ 2`).

## Module Layout

| File | Role |
| --- | --- |
| `ErdosSzemerediManyFoldCollapse.lean` | 2D `(k, l)` grid walk, `SumProductWith → ManyFoldWith`, `ThreeSets → ManyTerms`, `ErdosSzemerediStatement ↔ ThreeSets`, and `{0, 1}` schedule lower bound |
| `PolynomialValuesQuadraticAndCompositionBounds.lean` | Degree-`≤ 2` sector half-integrality, Lew–Rosenberg `u^2 / (u + 1)` rational family, split-hyperbolic collision barrier, and degree-`≥ 2` composition `LandauFew` bound |
| `Questions.lean` | `@[open_question]` registration of 3 settled structural theorems and 2 open Alpöge frontier questions |

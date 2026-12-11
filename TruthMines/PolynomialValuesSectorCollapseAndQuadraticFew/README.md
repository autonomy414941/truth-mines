# `PolynomialValues` Two-Clause Collapse (`AnySector.DegreeTwo → SectorPacking`), Exact Parabolic Sector Slopes, Higher-Degree Cone Barriers, and Quadratic `FewIfBelow` Norm-Form Reduction

## Problem Statement and Prior Art

In Levent Alpöge's December 7, 2026 release of 41 Lean 4 problem statements
([`nielsr/alpoge-lean-statements`](https://huggingface.co/datasets/nielsr/alpoge-lean-statements);
Waterloo commentary [`alpoge_41_statements/#st-PolynomialValues`](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-PolynomialValues)
and [`#sec-XI`](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#sec-XI)),
`PolynomialValues.lean` (`PolynomialValues.Statement`) conjoins three clauses on bivariate
polynomial values at lattice points:

1. **`FewIfBelow`** (`Arithmetic.Deduction.BinaryValues.FewIfBelow`): Every bivariate rational
   polynomial `f : MvPolynomial (Fin 2) ℚ` whose values on `ℤ × ℤ` are bounded below satisfies
   Landau's `O(N / √(log N))` value-density bound (`LandauFew f`).
2. **`AnySector.DegreeTwo`** (`Arithmetic.Deduction.AnySector.DegreeTwo`): Every polynomial
   `f : MvPolynomial (Fin 2) ℝ` bijecting `(ℤ × ℤ) ∩ sector s t` (`s < t`) onto `ℕ` has
   `f.totalDegree = 2`.
3. **`SectorPacking`** (`Arithmetic.Deduction.SectorPacking.SectorPacking`): Every polynomial
   `f : MvPolynomial (Fin 2) ℝ` bijecting `{z : ℕ × ℕ | z.2 ≤ α z.1}` (`0 < α`) onto `ℕ` satisfies
   `f.totalDegree = 2 ∧ ¬ Irrational α`.

### Classical Literature and Relationship to Earlier `TruthMines` Work

- **Classical background**:
  - E. Landau, *Über die Einteilung der positiven ganzen Zahlen in vier Klassen nach der Mindestzahl der zu ihrer additiven Zusammensetzung erforderlichen Quadrate*, *Arch. Math. Phys.* (3) 13 (1908), 305–312, and P. Bernays, *Über die Darstellung von positiven, ganzen Zahlen durch die primitiven, binären quadratischen Formen einer nicht-quadratischen Diskriminante* (Göttingen, 1912), established the asymptotic `c N / √(log N)` count of integers `≤ N` represented by positive-definite binary quadratic forms.
  - R. Fueter and G. Pólya, *Rationale Abzählung der Gitterpunkte*, *Vierteljahrsschr. Naturforsch. Ges. Zürich* 68 (1923), 380–386 ([PDF](https://ngzh.ch/wp-content/uploads/2024/07/68_14.pdf)), classified quadratic lattice bijections `ℕ × ℕ → ℕ`.
  - J. S. Lew and A. L. Rosenberg, *Polynomial indexing of integer lattice-points. I. General concepts and quadratic polynomials*, *J. Number Theory* 10 (1978), 192–214 ([doi:10.1016/0022-314X(78)90035-5](https://doi.org/10.1016/0022-314X(78)90035-5)), and *II. Nonexistence results for higher-degree polynomials*, *J. Number Theory* 10 (1978), 215–243 ([doi:10.1016/0022-314X(78)90036-7](https://doi.org/10.1016/0022-314X(78)90036-7)), classified quadratic sector bijections `{0 ≤ y ≤ α x} → ℕ` (establishing vanishing quadratic discriminant and rational sector slopes) and ruled out degree-`3` and degree-`4` sector bijections.
  - M. B. Nathanson, *Cantor polynomials for semigroup sectors*, *J. Algebra Appl.* 13 (2014), 1350165 ([doi:10.1142/S021949881350165X](https://doi.org/10.1142/S021949881350165X)), constructed explicit quadratic Cantor-type polynomials across rational sectors.
- **Relationship to earlier `TruthMines` packages and the Waterloo audit**:
  - Earlier `TruthMines` packages (`TruthMines.RothThueAndSkolemPositivity`, `TruthMines.SumProductAndPolynomialSectorCollapses`) proved `FewIfBelow` only for `f.totalDegree ≤ 1` and univariate polynomial compositions `P(h(x, y))` (`deg P ≥ 2`), realized specific rational slopes (`α ∈ ℕ ∪ {1/m}` and `α = u² / (u + 1)`), excluded the single split-hyperbolic family `a X₀ (u X₀ + X₁) + c`, and left `+ ¬ Irrational α` unresolved inside `SectorPacking` even for `f.totalDegree ≤ 2`.
  - Section XI of the Waterloo 41-statement commentary audits cross-clause redundancies across Alpöge's 41 files (noting implications in `AbcConjecture`, `SerreUniformityQuestion`, and `ErdosSzemeredi`) without noting that inside `PolynomialValues.lean` itself, Clause (b) (`AnySector.DegreeTwo`) unconditionally implies Clause (c) (`SectorPacking`), collapsing `PolynomialValues.Statement` from three clauses to `FewIfBelow ∧ AnySector.DegreeTwo`.

## Summary of Pure-Kernel Results

1. **General Non-Parabolic Discriminant Exclusion on `sectorSet α` via Jacobi Reciprocity and `PrimesInAP`** (`QuadraticReciprocityAndDiscriminantObstructions.lean`):
   - `exists_odd_prime_gt_jacobiSym_neg_one` & `not_nat_subset_quadIntEval_of_not_isSquare_discr`: For every integer `Δ` with `¬ IsSquare Δ` and every `M : ℕ`, Chinese remainder congruence mod `8 * m₀` combined with quadratic reciprocity (`jacobiSym.quadratic_reciprocity_one_mod_four'`) and Dirichlet's theorem (`Nat.forall_exists_prime_gt_and_modEq`) produces an odd prime `p > M` with `(Δ / p) = -1`; solving `8 a Δ n ≡ C₀ - p (mod p²)` constructs an explicit `n ∈ ℕ` omitted by `quadIntEval a b c d e f₀` across all of `ℤ × ℤ`.
   - `not_bijOn_sector_of_pos_square_discr` & `sector_quad_discr_eq_zero`: For every positive square discriminant `b² - 4 a c = s²` (`1 ≤ s`), affine factorization `(A₁₁ x + A₁₂ y + u₁)(A₂₁ x + A₂₂ y + u₂) = M₁ · (2 f(x, y)) + M₀` (`1 ≤ M₁`, `det A ≠ 0`) either creates a lattice collision inside `sectorSet α` (if a factor has a cone kernel ray) or violates a `PrimesInAP` prime-product bound `g · p ≤ Coeff_cap · Coeff_cap₂` (`Nat.forall_exists_prime_gt_and_zmodEq`), forcing `b² - 4 a c = 0`.
2. **Exact Parabolic Diophantine Slope Formula, Unconditional Degree-`≤ 2` `SectorPacking`, and Two-Clause Collapse of `PolynomialValues.Statement`** (`ParabolicSectorDensityAndAnySectorCollapse.lean`):
   - `parabolic_sector_exact_slope` & `sectorPacking_of_totalDegree_le_two`: Formalizes the quadratic sector-slope theorem of Lew–Rosenberg (1978, Part I) from scratch in pure kernel: primitive factorization `2 f(x, y) = r₀ (p x + q y)² + d x + e y + f₀` (`1 ≤ r₀`, `1 ≤ p`, `p.Coprime q.natAbs`), multi-line collision exclusion of `a ≤ 0` and `p + q α ≤ 0`, and asymptotic comparison of the lattice-triangle count `#parabolicSliceFinset α p q K = (α / (2 p (p + q α))) K² + O(K)` against `(r₀ / 2) K² + O(K)` force `q = -m ≤ 0` and `α = (r₀ p²) / (1 + r₀ p m) ∈ ℚ` (`¬ Irrational α`).
   - `int_mem_sector_zero_arctan_iff`, `anySector_degreeTwo_implies_sectorPacking`, `polynomialValues_sectors_iff_anySector_degreeTwo`, & `polynomialValuesStatement_iff_fewIfBelow_and_degreeTwo`: Identifies `(ℤ × ℤ) ∩ sector 0 (Real.arctan α)` (`0 < α`) with `{z : ℕ × ℕ | z.2 ≤ α z.1}`, proving unconditionally that `AnySector.DegreeTwo → SectorPacking`, `Sectors ↔ AnySector.DegreeTwo`, and `PolynomialValuesStatement ↔ FewIfBelow ∧ AnySector.DegreeTwo`.
   - `higher_degree_topRayPoly_nonneg`, `higher_degree_pos_top_part_not_surjOn_sector`, & `higher_degree_sectorPacking_forces_cone_zero`: For any `f` of total degree `d ≥ 3` bijecting `sectorSet α` (`0 < α`) onto `ℕ`, its top homogeneous ray polynomial `topRayPoly f d` is everywhere non-negative on `[0, α]` and must vanish at some ray `θ₀ ∈ [0, α]`.
3. **Quadratic `FewIfBelow`: Hyperbolic Unboundedness, Parabolic `O(√N)` Resolution, and Exact Equivalence with Elliptic Norm Forms** (`QuadraticFewIfBelowEllipticReduction.lean`):
   - `not_bddBelow_integerEvaluation_of_pos_discriminant`: Every `f : BinaryPolynomial` of total degree `≤ 2` with `B² - 4 A C > 0` fails `BddBelow` on `ℤ × ℤ` along an explicit rational-axis lattice ray `(X₀ k, Y₀ k)` satisfying `(2 A) X₀ + B Y₀ = 0`.
   - `fewIfBelow_of_parabolic_quadratic`: Every bounded-below `f : BinaryPolynomial` of total degree `≤ 2` with `B² - 4 A C = 0` satisfies `2 A E = B D`, reducing `integerEvaluation f` to an affine rational square of a single integer linear form (`#T = O(√N) ≤ C N / √(log N)`), hence satisfies `LandauFew f` unconditionally.
   - `fewIfBelow_totalDegree_le_two_iff_normFormLandauFew`: `FewIfBelow` restricted to `f.totalDegree ≤ 2` is unconditionally equivalent (`↔`, without weakening) to `NormFormLandauFew` (`LandauFew (X₀² + D X₁²)` for all `1 ≤ D`).

## Module Layout

| File | Lines | Role |
| --- | --- | --- |
| `QuadraticReciprocityAndDiscriminantObstructions.lean` | 1,370 | Verbatim `PolynomialValues.lean` surface, `2 ≤ f.totalDegree`, half-integrality, Jacobi-reciprocity + `PrimesInAP` exclusion of `¬ IsSquare Δ` and `Δ = s² > 0`, and `b² - 4 a c = 0` forcing |
| `ParabolicSectorDensityAndAnySectorCollapse.lean` | 1,481 | Exact parabolic slope `α = (r₀ p²) / (1 + r₀ p m)`, degree-`≤ 2` `SectorPacking`, `AnySector.DegreeTwo → SectorPacking` collapse, and all-degree `d ≥ 3` cone-vanishing barrier |
| `QuadraticFewIfBelowEllipticReduction.lean` | 856 | Degree-`≤ 1` `FewIfBelow`, hyperbolic unboundedness (`Δ > 0`), parabolic `O(√N)` `LandauFew` (`Δ = 0`), and `fewIfBelow_totalDegree_le_two_iff_normFormLandauFew` |
| `Questions.lean` | 119 | `@[open_question]` registration of three proved structural/reduction theorems and the shrunk two-clause open frontier `FewIfBelow ∧ AnySector.DegreeTwo` |

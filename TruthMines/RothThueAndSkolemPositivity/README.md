# Effective Roth–Thue Bounds, Skolem Positivity Reductions, and Polynomial Sector Packings

Pure-kernel Lean 4 formalization, exact non-weakening reductions, sharpness boundaries, and
constructive sector bijections for three Diophantine approximation, linear-recurrence positivity,
and binary polynomial value statements from Levent Alpöge's 2026 41-statement release
(`EffectiveRoth.lean`, `SkolemPositivity.lean`, and `PolynomialValues.lean`).

## Modules and Main Results

### 1. `EffectiveRothThueAndBoundaries.lean` (`EffectiveRoth.lean`)
- **Verbatim Primary Statement & Primitive Recursiveness**:
  - Formalizes `rothExplicitThreshold (e n : ℕ) := 2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)`
    and `rpow_lt_abs_sub_of_rothExplicitThreshold` (`EffectiveRothStatement`) verbatim, and proves
    `primrec₂_rothExplicitThreshold : Primrec₂ rothExplicitThreshold` and
    `computable₂_rothExplicitThreshold : Computable₂ rothExplicitThreshold`.
- **Unconditional Single-Exponential Effective Thue Height Bound**:
  - `effectiveRoth_implies_effective_thue_bound`: proves unconditionally that `EffectiveRothStatement`
    at `n = 1` (exponent `-5/2`, strictly above `-d ≤ -3`) yields an explicit single-exponential
    upper bound on `y > 0` for every integer solution `(x, y)` to every irreducible Thue inequality
    `|F_f(x, y)| ≤ m` of degree `d = f.natDegree ≥ 3`, accompanied by the unconditional structural
    helpers `real_roots_injective_of_irreducible_int` (separability of real roots over `ℚ`-irreducible
    integer polynomials) and `quadratic_nonreal_factor_lower_bound` (explicit quadratic coercivity on
    `ℝ` for nonreal conjugate factor pairs).
- **Hypothesis Sharpness & Dirichlet Pigeonhole Boundary at Exponent `-2`**:
  - `not_effectiveRoth_at_degree_one` and `not_effectiveRoth_without_irreducible`: refute
    `EffectiveRoth` if `2 ≤ f.natDegree` is relaxed to `f.natDegree = 1` or if `ℚ`-irreducibility
    is omitted in any degree `d ≥ 2`.
  - `dirichlet_pigeonhole_step`, `dirichlet_approximation_unbounded_den`, and
    `not_effectiveRoth_at_exponent_two_sqrt_two`: prove Dirichlet's pigeonhole rational
    approximation theorem with arbitrarily large denominators for every irrational `α ∈ ℝ`, and
    instantiate `f = X² - 2`, `α = √2` to show that the exponent `-2 - 1 / (n + 1)` in
    `EffectiveRothStatement` cannot be tightened to `-2` at any threshold scale.

### 2. `SkolemPositivityReductionsAndCriticalSix.lean` (`SkolemPositivity.lean`)
- **Verbatim Primary Definitions**:
  - Formalizes all 33 definitions of `SkolemPositivity.lean` verbatim (`torsionBound`,
    `skolemPeriod`, `listRecurrence`, `IsSimpleList`, `IsRecurrence`, `IsClassForm`, `IsRecList`,
    `dominantModulus`, `IsDominantIndex`, `dominantCount`, `dominantPart`, `IsStableClass`,
    `IsOscillatingClass`, `IsCriticalClass`, `IsTameClass`, `ClassFormExists`, `ClassFormCount`,
    `SignThresholdEffective`, `ClassDichotomyEffective`, `PositivityDecisionOn`,
    `UltimatePositivityDecisionOn`, `PositivityTame`, `PositivityOrderFive`,
    `simpleListDominant`, `positivitySimple`, `ultimatePositivitySimple`, and the 10-conjunct
    `SkolemPositivityStatement`).
- **Primitive-Recursive Window Elimination & Exact 10-to-5 Equivalence**:
  - Establishes `Primrec` for `skolemPeriod`, `listPairHeight`, and `listRecurrence` together with
    the exact state-vector shift bridge `isRecurrence_of_isRecList` (`IsRecList a init →
    IsRecurrence a.length (listPairHeight (a, init)) (fun i => a.get i) (listRecurrence a init)`).
  - `classDichotomyEffective_implies_decisions`: proves unconditionally that `ClassFormExists` and
    `ClassDichotomyEffective P` imply `PositivityDecisionOn P ∧ UltimatePositivityDecisionOn P` via
    primitive-recursive bounded prefix and residue-class window checkers (`checkPosWindow`,
    `checkUltPosWindow`).
  - `positivityTame_implies_positivityOrderFive` and
    `simpleListDominant_and_simpleDominant_imply_simple_decisions`: eliminate `PositivityOrderFive`,
    `positivitySimple`, and `ultimatePositivitySimple`.
  - `skolemPositivityStatement_iff_five_core_clauses`: exact non-weakening equivalence (`↔`)
    collapsing the 10-conjunct `SkolemPositivityStatement` to its 5 non-computability clauses.
- **Unit-Circle Chord Characterization of the Order-6 Critical Obstruction**:
  - `criticalClass_negative_iff_unitCircle_chord` and
    `criticalClass_negative_forces_inverse_linear_circle_approx`: prove the exact unit-circle chord
    condition `B Im(l^m / z) < 0 ∧ ‖l^m - z‖² < 4 B² / ((A x + C)² + B²)` (forcing
    `‖l^m - z‖ < 2 |B| / (A m + C) = O(1 / m)`) governing negative excursions of the order-6
    critical dominant class `IsCriticalClass` excluded from `IsTameClass`.

### 3. `PolynomialValuesSectorsAndLandau.lean` (`PolynomialValues.lean`)
- **Verbatim Primary Definitions**:
  - Formalizes `BinaryPolynomial`, `evaluation`, `integerEvaluation`, `LandauFew`, `FewIfBelow`,
    `SectorPacking`, `sector`, `DegreeTwo`, `FewValues`, `Sectors`, and `PolynomialValuesStatement`
    verbatim from `PolynomialValues.lean`.
- **Complete Degree-`≤ 1` Settlement of `FewIfBelow` and Degree-1 / Degree-2 Necessity of `BddBelow`**:
  - `bddBelow_integerEvaluation_iff_eq_C_of_totalDegree_le_one` and
    `fewIfBelow_of_totalDegree_le_one`: prove unconditionally that every affine-linear binary
    polynomial over `ℚ` bounded below on `ℤ × ℤ` is constant and satisfies `LandauFew`.
  - `not_landauFew_X_zero` and `not_landauFew_diff_squares`: prove that dropping `BddBelow`
    falsifies `LandauFew` both in degree `1` (`X₀`) and in degree `2` (`X₀² - X₁²`, an indefinite
    quadratic form representing every odd integer).
- **Unconditional Lower-Degree Half (`2 ≤ f.totalDegree`) of `SectorPacking` and `DegreeTwo`**:
  - `no_affine_injOn_of_contains_boxes` and `sector_contains_linf_boxes`: prove via integrality of
    first differences, orthogonal lattice shifts `(-q, p)`, and a polar-cone Intermediate Value
    Theorem argument that no polynomial of total degree `≤ 1` can map integer lattice points in
    either `{z : ℕ × ℕ | z.2 ≤ α * z.1}` (`α > 0`) or `sector s t` (`s < t`) bijectively onto
    `ℕ ⊆ ℝ`, establishing `sectorPacking_totalDegree_ge_two` and `degreeTwo_totalDegree_ge_two`.
  - `polynomialValuesStatement_iff_reduced_core`: exact non-weakening equivalence (`↔`) reducing
    `PolynomialValuesStatement` to degree-`≥ 2` `FewIfBelow` and the upper degree bounds
    `f.totalDegree ≤ 2` (plus rationality of `α`).
- **Constructive Degree-2 Sector Bijections (`α = p` and `α = 1 / m`)**:
  - `sectorPacking_realized_at_nat_slope` and `sectorPacking_realized_at_inv_nat_slope`: construct
    explicit degree-2 polynomials `sectorPolyNat p` and `sectorPolyInvNat m` realizing
    `SectorPacking` on `{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` for every positive integer slope
    `α = p` (`p ≥ 1`) and every reciprocal integer slope `α = 1 / m` (`m ≥ 1`).

### 4. `Questions.lean`
- Registers the six settled reduction, boundary, and realization theorems alongside the three open
  frontier statements (`AlpogeEffectiveRothConjecture`, `AlpogeSkolemPositivityConjecture`,
  `AlpogePolynomialValuesConjecture`) under `@[open_question, search_keys ...]`.

## Primary Sources
- Levent Alpöge, 41 Lean statement files (`EffectiveRoth.lean`, `SkolemPositivity.lean`,
  `PolynomialValues.lean`, 2026-12-07):
  `https://huggingface.co/datasets/nielsr/alpoge-lean-statements`
- Compiled statements PDF:
  `https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf`
- Structural analysis note:
  `https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf`

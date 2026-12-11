# Magic Squares of Squares: Euler Magic Matrices, Prime-Divisor Barriers, and Biquadratic Realizations

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard Lean axioms
`[propext, Classical.choice, Quot.sound]` only) of structural equivalences, method-impossibility
barriers, prime-divisor and congruence obstructions, order-`4` and order-`5` proper Euler magic
matrices, and biquadratic number-ring solutions for the classical **`3 × 3` Magic Square of Squares
Problem** (Lucas 1876/1891; LaBar 1984; Gardner 1996; Guy Problem D15; Bremner 1999; Boyer 2005;
Rabern 2007; Weisenberg 2023; Rome and Yamagishi 2025; Müller 2026; Kominers, `arXiv:2607.19416`,
July 2026; Auel and Singer, `arXiv:2609.09351`, September 2026).

Because `2 × 2` magic squares with distinct entries do not exist (`no_two_by_two_magic_square`) and
Rome and Yamagishi (*Research in Number Theory* 11 (2025), Art. 91) proved that `n × n` magic
squares of distinct integer squares exist for all `n ≥ 4`, order `n = 3` is the **unique open order**.

## Module Architecture & Main Compiled Results

### 1. `LucasParametrizationAndBimagicBarrier.lean`
* **Universal `2 × 2` Impossibility** (`no_two_by_two_magic_square`,
  `no_two_by_two_magic_square_of_squares`): Over every cancellative commutative additive monoid,
  equal row-zero and column-zero sums force `M 0 1 = M 1 0`, refuting pairwise distinctness.
* **Characteristic-Free Center Rigidity & Division-Free Lucas Isomorphism**
  (`three_by_three_magic_sum_eq_three_mul_center`, `four_central_arithmetic_progressions`,
  `isSemiMagicWithDiagonals_iff_eq_lucasMatrix`, `hasPairwiseDistinctEntries_lucasMatrix_iff`):
  Over *every* commutative ring `R` (with no assumptions on `2` or `3`), any `3 × 3`
  semi-magic-with-diagonals matrix `S` with magic sum `s` satisfies `s = 3 * S 1 1`, all four
  central opposite pairs sum to `2 * S 1 1`, and `S` is uniquely represented without division as
  `lucasMatrix (S 1 1) (S 2 0 - S 1 1) (S 2 2 - S 1 1)`. Over `2`-torsion-free rings, pairwise
  distinctness is equivalent to `(x, y)` avoiding the eight linear hyperplanes
  `x = 0`, `y = 0`, `x = ±y`, `x = ±2y`, `y = ±2x`.
* **Auel–Singer Gröbner Quadrics** (`auel_singer_grobner_quadrics_iff`): Over any `3`-regular
  commutative ring, `IsSemiMagicWithDiagonals (hadamardSquare X) s` is equivalent to
  `s = 3 * (X 1 1) ^ 2` together with the six diagonal Gröbner quadrics cutting out the general-type
  complete-intersection surface `V ⊂ ℙ⁸` studied by Auel and Singer (`arXiv:2609.09351`, §1.1).
* **Universal Odd Distinct-Entry Count Law** (`odd_card_distinct_entries_three_by_three`,
  `card_distinct_entries_mem_odd_set`, `isSemiMagicWithDiagonals_cyclicThreeEntry`): Over every
  `2`-torsion-free commutative ring, central reflection `v ↦ 2 * S 1 1 - v` restricts to an
  involution on `distinctEntryValues S` with unique fixed point `S 1 1`, forcing
  `(distinctEntryValues S).card ∈ {1, 3, 5, 7, 9}` (never `2, 4, 6, 8`) and explaining why the
  nondistinct locus `Z ⊂ V` decomposes into `Z_3 ∪ Z_5 ∪ Z_7` (`arXiv:2609.09351`, Prop. 3.1).
  Includes certification of the `3`-value `(13², 7², 17²)` cyclic magic square of squares on `Z_3`.
* **Zero-Entry Exclusion & `ℚ ↔ ℤ_{>0}` Equivalence**
  (`no_zero_entry_three_by_three_magic_square_of_squares_int`,
  `exists_rat_magic_square_of_squares_iff_exists_pos_int`): Formalizes Lemma 1.2 of Auel and Singer
  (`arXiv:2609.09351`): every `3 × 3` magic square of nine distinct integer squares has all nine
  roots nonzero and all nine squares strictly positive, establishing equivalence between rational,
  integer, and positive-integer solutions.
* **Lucas's Complete `3 × 3` Bimagic Square Impossibility Barrier**
  (`constant_of_three_by_three_bimagic_sums`, `no_three_by_three_bimagic_square`): Over every
  `2`-torsion-free integral domain, any `3 × 3` matrix `X` such that both `X` and
  `hadamardSquare X` are semi-magic with diagonals is constant (`∀ i j, X i j = X 1 1`).

### 2. `EulerMagicMatricesAndOrderThreeBarrier.lean`
* **All-Order Adjugate Symmetry & Orthogonal-to-Magic Transfer**
  (`det_sq_eq_scale_pow_of_mul_transpose`, `transpose_mul_eq_of_mul_transpose`,
  `isSemiMagicWithDiagonals_hadamardSquare_of_isEulerMagicMatrix`,
  `isMagicSquareOfSquares_of_isProperEulerMagicMatrix`, `isEulerMagicMatrix_blockEulerKronecker`):
  Over every integral domain `R`, `M * Mᵀ = γ • I_n` (`γ ≠ 0`) forces `Mᵀ * M = γ • I_n`, so every
  proper Euler magic matrix produces an `n × n` magic square of `n²` pairwise distinct squares, and
  Euler magic matrices are closed under `blockEulerKronecker`.
* **Müller's Complete Order-Three Euler Magic Matrix Impossibility Theorem**
  (`order_three_euler_magic_det_identity`, `isSquare_three_of_euler_magic_matrix_order_three`,
  `no_euler_magic_matrix_order_three_rat`, `no_euler_magic_matrix_order_three_int`):
  Over every integral domain `R`, any order-`3` Euler magic matrix (proper or improper) satisfies
  `γ = 3 * (M 1 1)²` and `(M.det)² = 3 * (3 * (M 1 1)³)²` with `M 1 1 ≠ 0`. Hence over any field
  `K`, existence of an order-`3` Euler magic matrix forces `IsSquare (3 : K)`. In particular, **no
  order-`3` Euler magic matrix exists over `ℚ` or `ℤ`** (Müller, *Acta Arithmetica* 222 (2026),
  Theorem 1.2), completely blocking Euler's orthogonal-matrix method at `n = 3`.
* **Kominers's Division-Free Mirror-Pair Givens Rotation Invariance & Order-Four / Order-Five
  Proper Matrices** (`leftScaledMirrorGivens_mul_transpose`,
  `leftScaledMirrorGivens_diag_add_antiDiag`, `twoSidedScaledMirrorGivens_isEulerMagicMatrix_iff`,
  `isProperEulerMagicMatrix_eulerOrderFour`, `isEulerMagicMatrix_mullerOrderFiveSeed`,
  `kominersOrderFiveProperMatrix_eq_mirrorGivens`, `isProperEulerMagicMatrix_kominersOrderFive`,
  `exists_four_by_four_magic_square_of_squares`, `exists_five_by_five_magic_square_of_squares`):
  Formalizes Theorem 3.1, Corollary 3.2, and Theorem 4.1 of Kominers (`arXiv:2607.19416`, July 2026),
  proving mirror-pair Givens invariance of `D + A` for arbitrary order `n` and certifying both
  Euler's 1770 order-`4` proper matrix (`γ = 8515`) and Kominers's July 2026 order-`5` proper Euler
  magic matrix (`γ = 26364190140431² = 695070521760799151500865761`, entrywise coprime, producing
  `25` pairwise distinct positive integer squares).

### 3. `PrimeDivisorBarriersAndBiquadraticSolutions.lean`
* **Universal Prime-Divisor, Hit-Count, and Lucas-Step Modulus Barriers on Primitive `3 × 3`
  Solutions over `ℤ`**:
  - `exists_primitive_iff_exists_three_by_three_magic_square_of_squares`: reduction to primitive
    strictly positive integer root matrices (`IsPrimitiveRootMatrix`).
  - `all_roots_odd_of_primitive`, `all_squares_mod_twentyFour_eq_one`,
    `twentyFour_dvd_lucas_steps`: all nine roots are odd and coprime to `3`, every squared entry is
    `≡ 1 (mod 24)`, and `24` divides both Lucas displacements `x` and `y`.
  - `center_prime_mod_four_eq_one`: every prime `p ∣ X 1 1` satisfies `p % 4 = 1`.
  - `no_entry_divisible_by_prime_mod_eight_eq_three`: neither `2` nor **any prime `p ≡ 3 (mod 8)`**
    (`3, 11, 19, 43, 59, 67, …`) divides any of the nine entries.
  - `center_dvd_of_entry_dvd_prime_mod_eight_eq_five`: any prime `p ≡ 5 (mod 8)` dividing any entry
    must divide the center root `X 1 1` and the opposite entry.
  - `card_primeHitCells_le_three`: every prime divides at most `3` of the nine entries.
  - `prime_dividing_exactly_two_entries_mod_twentyFour_eq_one`: any prime dividing *exactly two*
    entries satisfies `p % 24 = 1` and `73 ≤ p` (Weisenberg 2023, Theorem 2.7).
  - `isolated_center_prime_ge_twentyNine`: any prime dividing `X 1 1` alone satisfies `p % 4 = 1`,
    admits three consecutive nonzero squares in `ZMod p`, and satisfies `29 ≤ p`.
  - `lucas_step_product_divisible_by_giant_modulus`: the Lucas displacement product `x * y` is
    unconditionally divisible by `24² · 5 · 7 · 11 · 13 · 19 · 31 = 1,698,016,320`.
  - `boyerParkerSevenSquare_isMagic_with_seven_squares`: certifies the Boyer–Parker `3 × 3` magic
    square (`s = 541,875`) containing `7` distinct positive integer squares.
* **Biquadratic Number-Ring Solutions & Nullstellensatz / Positivstellensatz Barriers**
  (`BiquadInt`, `isMagicSquareOfSquares_auelSingerBiquadraticFamily`,
  `isMagicSquareOfSquares_auelSingerMinimalDiscriminant`,
  `isMagicSquareOfSquares_bremnerTotallyRealBiquadratic`,
  `exists_real_positive_three_by_three_magic_square_of_squares`):
  Proves that Auel and Singer's two-parameter family over `BiquadInt (-1) (m⁴ + 4 n⁴)` yields nine
  pairwise distinct squares for all `m ≠ 0`, `n ≠ 0` (including minimal-discriminant `ℤ[i, √5]`,
  `arXiv:2609.09351`, §3.2), and certifies Bremner's totally real solution over `ℤ[√3, √133]` and
  `ℝ` (`9` pairwise distinct strictly positive real squares summing to `1596`), ruling out purely
  ring-theoretic (`CommRing`) or real semialgebraic (`ℝ`) refutations.

### 4. `Questions.lean`
Registers `ThreeByThreeMagicSquareOfSquaresConjecture`,
`ThreeByThreeEightSquareMagicSquareQuestion`, and `ProperEulerMagicMatrixOrderSevenQuestion` as open
frontier questions alongside the five settled advance and barrier theorems for `#frontier`.

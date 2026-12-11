import TruthMines.Frontier
import TruthMines.MagicSquareOfSquares.LucasParametrizationAndBimagicBarrier
import TruthMines.MagicSquareOfSquares.EulerMagicMatricesAndOrderThreeBarrier
import TruthMines.MagicSquareOfSquares.PrimeDivisorBarriersAndBiquadraticSolutions

/-!
# Named Questions and Frontier for the Magic Square of Squares Problem

This module registers the open frontier questions and formally settled advances and impossibility
barriers for the `3 × 3` magic square of squares problem (Lucas 1876/1891; LaBar 1984;
Gardner 1996; Guy Problem D15; Bremner 1999/2001; Boyer 2005; Rabern 2007; Weisenberg 2023;
Rome and Yamagishi 2025; Müller 2026; Kominers, `arXiv:2607.19416`, July 2026; Auel and Singer,
`arXiv:2609.09351`, September 2026):

## Open frontier questions
* `ThreeByThreeMagicSquareOfSquaresConjecture`: Does there exist a `3 × 3` magic square of nine
  pairwise distinct integer squares? (Proved equivalent to rational and strictly positive primitive
  integer formulations by `exists_rat_magic_square_of_squares_iff_exists_pos_int` and
  `exists_primitive_iff_exists_three_by_three_magic_square_of_squares`; since `2 × 2` is impossible
  by `no_two_by_two_magic_square` and Rome–Yamagishi 2025 proved existence for all `n ≥ 4`, order
  `3` is the unique open order.)
* `ThreeByThreeEightSquareMagicSquareQuestion`: Does there exist a `3 × 3` magic square of nine
  pairwise distinct positive integers containing at least `8` perfect squares? (At least `7` is
  settled affirmatively by `boyerParkerSevenSquare_isMagic_with_seven_squares`.)
* `ProperEulerMagicMatrixOrderSevenQuestion`: Does there exist a proper Euler magic matrix of
  order `7` over `ℤ`? (Smallest open odd order following Müller's order-`3` impossibility proof and
  Kominers's July 2026 order-`5` construction, `arXiv:2607.19416`, Section 5.)

## Settled questions (advances, constructive resolutions, and method barriers)
* `LucasParametrizationOddDistinctnessAndBimagicBarrierTheorem`: Division-free Lucas structure
  equivalence over every commutative ring, Auel–Singer six-quadric Gröbner equivalence, universal
  odd distinct-entry count (`∈ {1, 3, 5, 7, 9}`, explaining `Z = Z_3 ∪ Z_5 ∪ Z_7`), zero-entry
  exclusion and `ℚ ↔ ℤ_{>0}` equivalence, `2 × 2` impossibility, and Lucas's complete `3 × 3`
  bimagic square impossibility barrier.
* `OrderThreeEulerMagicMatrixImpossibilityTheorem`: Complete refutation of order-`3` Euler magic
  matrices (proper or improper) over `ℚ` and `ℤ` via the determinant-center identity
  `(M.det)² = 3 · (3 · M_{1,1}³)²`, closing Euler's orthogonal-matrix approach at order `3`.
* `OrderFourAndFiveProperEulerMagicMatrixTheorem`: All-order adjugate transfer, Kominers's
  mirror-pair Givens rotation invariance (`arXiv:2607.19416`, Theorem 3.1 & Corollary 3.2),
  Kronecker product closure, and machine-checked pure-kernel certifications of Euler's `1770`
  order-`4` proper matrix (`γ = 8515`) and Kominers's July 2026 order-`5` proper Euler magic
  matrix (`γ = 26364190140431² = 695070521760799151500865761`, entrywise coprime).
* `PrimitiveMagicSquareOfSquaresPrimeAndLucasBarriersTheorem`: Universal prime-divisor and
  congruence barriers on every primitive `3 × 3` magic-sum square of squares over `ℤ`: all roots
  odd, `(X i j)² % 24 = 1`, `p ∣ X 1 1 → p % 4 = 1`, infinite exclusion of all primes
  `p ≡ 3 (mod 8)` from all nine entries, center-trapping of all primes `p ≡ 5 (mod 8)`, maximum
  hit-count `≤ 3`, Weisenberg's two-entry prime law (`p % 24 = 1`, `73 ≤ p`), isolated-center
  threshold (`29 ≤ p`), giant Lucas-step product modulus `1,698,016,320 ∣ x * y`, and the
  `7`-square Boyer–Parker realization (`s = 541,875`).
* `ThreeByThreeBiquadraticAndRealPositivityBarrierTheorem`: Constructive `3 × 3` magic squares of
  nine pairwise distinct squares for Auel and Singer's infinite two-parameter family over
  `ℤ[i, √(m⁴ + 4 n⁴)]` (including `ℤ[i, √5]`, `arXiv:2609.09351`, §3.2) and for Bremner's totally
  real solution over `ℤ[√3, √133]` and `ℝ` (`9` strictly positive real squares with integer magic
  sum `1596`), establishing both Nullstellensatz (`CommRing`) and Positivstellensatz (`ℝ`) barriers.
-/

set_option autoImplicit false

namespace TruthMines.MagicSquareOfSquares

/-! ## Open frontier questions -/

/-- **The `3 × 3` Magic Square of Squares Problem (Lucas `1876`, LaBar `1984`, Gardner `1996`,
Guy Problem D15, Auel–Singer `arXiv:2609.09351`)**:
Does there exist a `3 × 3` magic square whose nine entries are pairwise distinct squares of
integers? -/
@[open_question, search_keys "magic square of squares" "3x3 magic square of squares" "Lucas magic square of squares" "Martin Gardner prize magic square" "2609.09351"]
def ThreeByThreeMagicSquareOfSquaresConjecture : Prop :=
  ∃ (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ), IsMagicSquareOfSquares X s

/-- **Eight-Square `3 × 3` Magic Square Question (Boyer `2005`, Guy Problem D15)**:
Does there exist a `3 × 3` magic square of nine pairwise distinct positive integers containing at
least `8` integer squares? -/
@[open_question, search_keys "magic square of seven squares" "magic square with eight squares" "Christian Boyer multimagie" "541875" "2609.09351"]
def ThreeByThreeEightSquareMagicSquareQuestion : Prop :=
  ∃ (M : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ),
    IsMagicSquare M s ∧
      (∀ i j : Fin 3, 0 < M i j) ∧
      8 ≤ (Finset.univ.filter (fun c : Fin 3 × Fin 3 => IsSquare (M c.1 c.2))).card

/-- **Order-Seven Proper Euler Magic Matrix Question (Kominers `arXiv:2607.19416`, §5, July 2026)**:
Does there exist a proper Euler magic matrix of order `7` over `ℤ` (the smallest unresolved odd
order after Müller's order-`3` refutation and Kominers's order-`5` construction)? -/
@[open_question, search_keys "Euler magic matrix" "proper Euler magic matrix" "order 7 Euler magic matrix" "Scott Kominers" "2607.19416"]
def ProperEulerMagicMatrixOrderSevenQuestion : Prop :=
  ∃ (M : Matrix (Fin 7) (Fin 7) ℤ) (γ : ℤ), IsProperEulerMagicMatrix M γ

/-! ## Settled questions -/

/-- **Lucas Division-Free Structure, Odd Distinct-Entry Law, Zero Exclusion, and `3 × 3` Bimagic
Impossibility Theorem**:
1. Over `ℤ`, no `2 × 2` magic square exists (`no_two_by_two_magic_square`).
2. Every `3 × 3` semi-magic-with-diagonals integer matrix `S` with magic sum `s` satisfies
   `s = 3 * S 1 1`, `S = lucasMatrix (S 1 1) (S 2 0 - S 1 1) (S 2 2 - S 1 1)`, and has odd
   distinct-entry count `(distinctEntryValues S).card ∈ {1, 3, 5, 7, 9}`.
3. Rational, integer, and positive-root `3 × 3` magic squares of squares are equivalent, and every
   entry is strictly positive (`exists_rat_magic_square_of_squares_iff_exists_pos_int`).
4. No `3 × 3` bimagic square exists over `ℤ` (`no_three_by_three_bimagic_square`). -/
@[open_question, search_keys "Lucas parametrization magic square" "3x3 bimagic square impossible" "Auel Singer 2609.09351" "nondistinct locus magic square"]
def LucasParametrizationOddDistinctnessAndBimagicBarrierTheorem : Prop :=
  (∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (s : ℤ), ¬ IsMagicSquare M s) ∧
  (∀ (S : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ),
    IsSemiMagicWithDiagonals S s →
      s = 3 * S 1 1 ∧
      S = lucasMatrix (S 1 1) (S 2 0 - S 1 1) (S 2 2 - S 1 1) ∧
      (distinctEntryValues S).card ∈ ({1, 3, 5, 7, 9} : Finset ℕ)) ∧
  ((∃ (Q : Matrix (Fin 3) (Fin 3) ℚ) (s : ℚ), IsMagicSquareOfSquares Q s) ↔
    (∃ (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ),
      IsMagicSquareOfSquares X s ∧ ∀ i j : Fin 3, 0 < X i j)) ∧
  (∀ (X : Matrix (Fin 3) (Fin 3) ℤ) (firstSum secondSum : ℤ),
    ¬ IsBimagicSquare X firstSum secondSum)

theorem lucasParametrizationOddDistinctnessAndBimagicBarrierTheorem_proved :
    LucasParametrizationOddDistinctnessAndBimagicBarrierTheorem := by
  refine ⟨fun M s => no_two_by_two_magic_square M s, ?_,
    exists_rat_magic_square_of_squares_iff_exists_pos_int,
    fun X firstSum secondSum => no_three_by_three_bimagic_square (by decide) X firstSum secondSum⟩
  intro S s hS
  exact ⟨three_by_three_magic_sum_eq_three_mul_center S s hS,
    eq_lucasMatrix_of_isSemiMagicWithDiagonals S s hS,
    card_distinct_entries_mem_odd_set (fun a ha => by omega) S s hS⟩

/-- **Müller's Complete Order-Three Euler Magic Matrix Impossibility Theorem (`Acta Arithmetica`
222 (2026), Theorem 1.2)**:
Over every field `K : Type`, existence of an order-`3` Euler magic matrix (even improper) forces
`IsSquare (3 : K)`; consequently, no `3 × 3` Euler magic matrix exists over `ℚ` or over `ℤ`. -/
@[open_question, search_keys "Euler magic matrix of order 3" "Peter Muller Euler magic matrices" "orthogonal magic square of squares" "2607.19416"]
def OrderThreeEulerMagicMatrixImpossibilityTheorem : Prop :=
  (∀ (K : Type) [Field K] (M : Matrix (Fin 3) (Fin 3) K) (γ : K),
    IsEulerMagicMatrix M γ → IsSquare (3 : K)) ∧
  (∀ (M : Matrix (Fin 3) (Fin 3) ℚ) (γ : ℚ), ¬ IsEulerMagicMatrix M γ) ∧
  (∀ (M : Matrix (Fin 3) (Fin 3) ℤ) (γ : ℤ), ¬ IsEulerMagicMatrix M γ)

theorem orderThreeEulerMagicMatrixImpossibilityTheorem_proved :
    OrderThreeEulerMagicMatrixImpossibilityTheorem :=
  ⟨fun _ _ M γ hM => isSquare_three_of_euler_magic_matrix_order_three M γ hM,
   no_euler_magic_matrix_order_three_rat,
   no_euler_magic_matrix_order_three_int⟩

/-- **Proper Euler Magic Matrices of Orders Four and Five and Mirror-Givens / Kronecker Theory
(Euler `1770`; Kominers `arXiv:2607.19416`, July 2026)**:
1. Every proper Euler magic matrix over `ℤ` yields a magic square of distinct squares, and Euler
   magic matrices are closed under `blockEulerKronecker`.
2. Scaled mirror-pair Givens rotations preserve row orthogonality and homogeneously scale `D + A`.
3. Proper Euler magic matrices with strictly positive squared entries exist at order `4`
   (`γ = 8515`, Euler `1770`) and order `5` (`γ = 26364190140431² = 695070521760799151500865761`,
   entrywise coprime, Kominers July 2026). -/
@[open_question, search_keys "A proper Euler magic matrix of order 5" "Scott Kominers" "2607.19416" "695070521760799151500865761" "mirror Givens rotation"]
def OrderFourAndFiveProperEulerMagicMatrixTheorem : Prop :=
  (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ),
    IsProperEulerMagicMatrix M γ → IsMagicSquareOfSquares M γ) ∧
  (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (γA : ℤ)
      (B : Matrix (Fin n) (Fin n) ℤ) (γB : ℤ),
    IsEulerMagicMatrix A γA → IsEulerMagicMatrix B γB →
      IsEulerMagicMatrix (blockEulerKronecker A B) (γA * γB)) ∧
  IsProperEulerMagicMatrix eulerOrderFourProperMatrix 8515 ∧
  (IsProperEulerMagicMatrix kominersOrderFiveProperMatrix kominersOrderFiveScale ∧
    ∀ d : ℤ, (∀ i j : Fin 5, d ∣ kominersOrderFiveProperMatrix i j) → IsUnit d)

theorem orderFourAndFiveProperEulerMagicMatrixTheorem_proved :
    OrderFourAndFiveProperEulerMagicMatrixTheorem :=
  ⟨fun _ M γ hM => isMagicSquareOfSquares_of_isProperEulerMagicMatrix M γ hM,
   fun _ _ A γA B γB hA hB => isEulerMagicMatrix_blockEulerKronecker A γA hA B γB hB,
   isProperEulerMagicMatrix_eulerOrderFour,
   isProperEulerMagicMatrix_kominersOrderFive⟩

/-- **Universal Prime-Divisor, Hit-Count, and Giant Lucas-Step Modulus Barriers on Primitive
`3 × 3` Magic Squares of Squares, with Seven-Square Realization**:
For every primitive `3 × 3` magic-sum square of squares `X` over `ℤ`:
1. Every root `X i j` is odd, coprime to `3`, and satisfies `(X i j)² % 24 = 1`.
2. Every prime `p ∣ X 1 1` satisfies `p % 4 = 1`; no prime `p ≡ 3 (mod 8)` divides any entry;
   every prime `p ≡ 5 (mod 8)` dividing any entry must divide `X 1 1`; every prime `p` divides at
   most `3` entries; any prime dividing exactly `2` entries satisfies `p % 24 = 1` and `73 ≤ p`;
   and any prime dividing `X 1 1` alone satisfies `29 ≤ p`.
3. The Lucas step product `((X 2 0)² - (X 1 1)²) * ((X 2 2)² - (X 1 1)²)` is divisible by
   `1,698,016,320 = 24² · 5 · 7 · 11 · 13 · 19 · 31`.
4. Over `ℤ`, the Boyer–Parker matrix realizes a `3 × 3` magic square of distinct positive integers
   with magic sum `541,875` containing `7` squares. -/
@[open_question, search_keys "3x3 magic square of squares prime factors" "Desmond Weisenberg magic square of squares" "Lucas parameters magic square" "p equiv 1 mod 24 magic square" "541875"]
def PrimitiveMagicSquareOfSquaresPrimeAndLucasBarriersTheorem : Prop :=
  (∀ (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ),
    IsSemiMagicWithDiagonals (hadamardSquare X) s → IsPrimitiveRootMatrix X →
      (∀ i j : Fin 3, Odd (X i j) ∧ (X i j) ^ 2 % 24 = 1) ∧
      (∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ X 1 1 → p % 4 = 1) ∧
      (∀ p : ℕ, Nat.Prime p → p % 8 = 3 → ∀ i j : Fin 3, ¬ ((p : ℤ) ∣ X i j)) ∧
      (∀ p : ℕ, Nat.Prime p → p % 8 = 5 → ∀ i j : Fin 3,
        (p : ℤ) ∣ X i j → (p : ℤ) ∣ X 1 1) ∧
      (∀ p : ℕ, Nat.Prime p → (primeHitCells p X).card ≤ 3) ∧
      (∀ p : ℕ, Nat.Prime p → (primeHitCells p X).card = 2 → p % 24 = 1 ∧ 73 ≤ p) ∧
      (∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ X 1 1 →
        (∀ i j : Fin 3, (i, j) ≠ (1, 1) → ¬ ((p : ℤ) ∣ X i j)) → 29 ≤ p) ∧
      (1698016320 : ℤ) ∣ (((X 2 0) ^ 2 - (X 1 1) ^ 2) * ((X 2 2) ^ 2 - (X 1 1) ^ 2))) ∧
  (IsMagicSquare boyerParkerSevenSquareMatrix 541875 ∧
    (∀ i j : Fin 3, 0 < boyerParkerSevenSquareMatrix i j) ∧
    (Finset.univ.filter
      (fun c : Fin 3 × Fin 3 => IsSquare (boyerParkerSevenSquareMatrix c.1 c.2))).card = 7)

theorem primitiveMagicSquareOfSquaresPrimeAndLucasBarriersTheorem_proved :
    PrimitiveMagicSquareOfSquaresPrimeAndLucasBarriersTheorem := by
  refine ⟨?_, boyerParkerSevenSquare_isMagic_with_seven_squares⟩
  intro X s hsemi hprim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    lucas_step_product_divisible_by_giant_modulus X s hsemi hprim⟩
  · intro i j
    exact ⟨(all_roots_odd_of_primitive X s hsemi hprim i j).2.1,
      (all_squares_mod_twentyFour_eq_one X s hsemi hprim i j).2⟩
  · intro p hp hd
    exact center_prime_mod_four_eq_one X s hsemi hprim p hp hd
  · intro p hp hp8 i j
    exact no_entry_divisible_by_prime_mod_eight_eq_three X s hsemi hprim p hp hp8 i j
  · intro p hp hp8 i j hd
    exact (center_dvd_of_entry_dvd_prime_mod_eight_eq_five X s hsemi hprim p hp hp8 i j hd).1
  · intro p hp
    exact card_primeHitCells_le_three X s hsemi hprim p hp
  · intro p hp hcard
    exact prime_dividing_exactly_two_entries_mod_twentyFour_eq_one X s hsemi hprim p hp hcard
  · intro p hp hc hiso
    exact (isolated_center_prime_ge_twentyNine X s hsemi hprim p hp hc hiso).2.2

/-- **Biquadratic Number-Ring Solutions and Real-Positivity (Nullstellensatz / Positivstellensatz)
Barrier Theorem (Bremner `1999`; Auel–Singer `arXiv:2609.09351`, September 2026)**:
1. For all nonzero integers `m ≠ 0` and `n ≠ 0`, Auel and Singer's matrix over
   `BiquadInt (-1) (m⁴ + 4 n⁴)` is a `3 × 3` magic square of `9` pairwise distinct squares
   (including `BiquadInt (-1) 5 = ℤ[i, √5]`).
2. Bremner's matrix over `BiquadInt 3 133 = ℤ[√3, √133]` is a `3 × 3` magic square of `9` pairwise
   distinct squares with magic sum `1596`, and embeds into `ℝ` as `9` pairwise distinct **strictly
   positive** real squares summing to `1596`. -/
@[open_question, search_keys "Auel Singer magic squares of squares" "2609.09351" "Bremner On squares of squares" "biquadratic magic square of squares" "Q(i, sqrt(5))"]
def ThreeByThreeBiquadraticAndRealPositivityBarrierTheorem : Prop :=
  (∀ m n : ℤ, m ≠ 0 → n ≠ 0 →
    IsMagicSquareOfSquares (auelSingerBiquadraticRootMatrix m n) 0) ∧
  (∃ X : Matrix (Fin 3) (Fin 3) (BiquadInt (-1) 5), IsMagicSquareOfSquares X 0) ∧
  IsMagicSquareOfSquares bremnerTotallyRealBiquadraticRootMatrix ⟨1596, 0, 0, 0⟩ ∧
  (∃ X : Matrix (Fin 3) (Fin 3) ℝ,
    IsMagicSquareOfSquares X (1596 : ℝ) ∧ ∀ i j : Fin 3, 0 < (X i j) ^ 2)

theorem threeByThreeBiquadraticAndRealPositivityBarrierTheorem_proved :
    ThreeByThreeBiquadraticAndRealPositivityBarrierTheorem :=
  ⟨isMagicSquareOfSquares_auelSingerBiquadraticFamily,
   isMagicSquareOfSquares_auelSingerMinimalDiscriminant,
   isMagicSquareOfSquares_bremnerTotallyRealBiquadratic,
   exists_real_positive_three_by_three_magic_square_of_squares⟩

end TruthMines.MagicSquareOfSquares

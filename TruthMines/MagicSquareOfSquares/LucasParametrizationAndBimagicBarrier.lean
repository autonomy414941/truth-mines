import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lucas Parametrization, Odd Distinctness Law, Zero-Entry Exclusion, and Bimagic Barrier

This module establishes the foundational algebraic structure and first wave of impossibility
barriers for `n × n` and `3 × 3` magic squares of squares (Lucas 1876/1891; LaBar 1984;
Gardner 1996; Guy Problem D15; Auel and Singer, `arXiv:2609.09351`, September 2026):

1. **Universal `2 × 2` Magic Square Impossibility (`no_two_by_two_magic_square`)**: Over every
   cancellative commutative additive monoid `R`, no `2 × 2` magic square with pairwise distinct
   entries exists.
2. **Characteristic-Free Center Rigidity and Exact Integral Lucas Isomorphism
   (`three_by_three_magic_sum_eq_three_mul_center`, `four_central_arithmetic_progressions`,
   `isSemiMagicWithDiagonals_iff_eq_lucasMatrix`)**: Over *every* commutative ring `R` (with zero
   characteristic or divisibility hypotheses), every `3 × 3` semi-magic-with-diagonals matrix `S`
   with magic sum `s` satisfies `s = 3 * S 1 1`, all four opposite pairs through `(1, 1)` satisfy
   `S i j + S (Fin.rev i) (Fin.rev j) = 2 * S 1 1`, and `S` is uniquely represented without
   division as `lucasMatrix (S 1 1) (S 2 0 - S 1 1) (S 2 2 - S 1 1)`.
3. **Auel–Singer Gröbner Quadric System (`auel_singer_grobner_quadrics_iff`)**: Over any `3`-regular
   commutative ring `R`, a `3 × 3` matrix of squares `hadamardSquare X` is semi-magic with
   diagonals if and only if `X` satisfies the six diagonal Gröbner quadrics of Auel and Singer
   (`arXiv:2609.09351`, §1.1) expressing the upper six squares linearly in the bottom row.
4. **Universal Odd Distinct-Entry Count Theorem (`odd_card_distinct_entries_three_by_three`)**:
   Over every `2`-torsion-free commutative ring `R`, the number of distinct entry values of *any*
   `3 × 3` semi-magic-with-diagonals square is **odd** (`∈ {1, 3, 5, 7, 9}`, never `2, 4, 6, 8`),
   giving an exact algebraic explanation of Auel and Singer's decomposition `Z = Z_3 ∪ Z_5 ∪ Z_7`
   of the nondistinct locus (`arXiv:2609.09351`, Proposition 3.1), together with certification of
   the `(13², 7², 17²)` three-value cyclic magic square of squares on `Z_3`.
5. **Zero-Entry Exclusion and Positive/Integer/Rational Equivalence
   (`no_zero_entry_three_by_three_magic_square_of_squares_int`,
   `exists_rat_magic_square_of_squares_iff_exists_pos_int`)**: In every `3 × 3` magic square of
   nine distinct integer or rational squares, every root is nonzero and every squared entry is
   strictly positive (formalizing Auel and Singer `arXiv:2609.09351`, Lemma 1.2).
6. **Lucas's Complete `3 × 3` Bimagic Square Impossibility Barrier
   (`constant_of_three_by_three_bimagic_sums`, `no_three_by_three_bimagic_square`)**: Over every
   `2`-torsion-free integral domain `R`, any `3 × 3` matrix `X` such that both `X` and
   `hadamardSquare X` have equal row, column, and main-diagonal sums is constant, so no `3 × 3`
   bimagic square exists.
-/

set_option autoImplicit false

namespace TruthMines.MagicSquareOfSquares

open scoped BigOperators

/-! ## Core definitions for `n × n` magic squares and magic squares of squares -/

/-- Sum of row `i` of an `n × n` matrix `M`. -/
def rowSum {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R) (i : Fin n) : R :=
  ∑ j : Fin n, M i j

/-- Sum of column `j` of an `n × n` matrix `M`. -/
def colSum {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R) (j : Fin n) : R :=
  ∑ i : Fin n, M i j

/-- Sum along the main diagonal `(i, i)` of an `n × n` matrix `M`. -/
def mainDiagSum {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i : Fin n, M i i

/-- Sum along the anti-diagonal `(i, Fin.rev i)` of an `n × n` matrix `M`. -/
def antiDiagSum {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i : Fin n, M i (Fin.rev i)

/-- An `n × n` matrix `M` is semi-magic with diagonals of magic sum `s` if every row sum, every
column sum, the main diagonal sum, and the anti-diagonal sum all equal `s`. -/
structure IsSemiMagicWithDiagonals {n : ℕ} {R : Type*} [AddCommMonoid R]
    (M : Matrix (Fin n) (Fin n) R) (s : R) : Prop where
  row_eq : ∀ i : Fin n, rowSum M i = s
  col_eq : ∀ j : Fin n, colSum M j = s
  mainDiag_eq : mainDiagSum M = s
  antiDiag_eq : antiDiagSum M = s

/-- The `n²` entries of `M` are pairwise distinct. -/
def HasPairwiseDistinctEntries {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  Function.Injective (fun p : Fin n × Fin n => M p.1 p.2)

/-- An `n × n` magic square over `R` with magic sum `s`: equal row, column, main-diagonal, and
anti-diagonal sums together with pairwise distinct entries. -/
def IsMagicSquare {n : ℕ} {R : Type*} [AddCommMonoid R]
    (M : Matrix (Fin n) (Fin n) R) (s : R) : Prop :=
  IsSemiMagicWithDiagonals M s ∧ HasPairwiseDistinctEntries M

/-- Entrywise (Hadamard) square `(X i j)²` of a root matrix `X`. -/
def hadamardSquare {n : ℕ} {R : Type*} [Semiring R]
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j => (X i j) ^ 2

/-- `X` is the root matrix of an `n × n` magic square of squares with magic sum `s` if
`hadamardSquare X` is an `n × n` magic square with magic sum `s` (so the `n²` squared entries
`(X i j)²` are pairwise distinct). -/
def IsMagicSquareOfSquares {n : ℕ} {R : Type*} [Semiring R]
    (X : Matrix (Fin n) (Fin n) R) (s : R) : Prop :=
  IsMagicSquare (hadamardSquare X) s

/-- An `n × n` bimagic square (in the strong obstruction sense): `X` is a magic square with magic
sum `firstSum` whose entrywise square `hadamardSquare X` also has equal row, column, and diagonal
sums `secondSum` (not even requiring `hadamardSquare X` to have distinct entries). -/
def IsBimagicSquare {n : ℕ} {R : Type*} [Semiring R]
    (X : Matrix (Fin n) (Fin n) R) (firstSum secondSum : R) : Prop :=
  IsMagicSquare X firstSum ∧ IsSemiMagicWithDiagonals (hadamardSquare X) secondSum

/-! ## Universal `2 × 2` magic square impossibility -/

/-- In every `2 × 2` matrix with equal row-zero and column-zero sums over a cancellative additive
monoid, the off-diagonal entries `(0, 1)` and `(1, 0)` coincide. -/
theorem two_by_two_off_diag_eq {R : Type*} [AddCancelCommMonoid R]
    (M : Matrix (Fin 2) (Fin 2) R) (s : R) (hM : IsSemiMagicWithDiagonals M s) :
    M 0 1 = M 1 0 := by
  have hrow : M 0 0 + M 0 1 = s := by
    simpa [rowSum, Fin.sum_univ_two] using hM.row_eq 0
  have hcol : M 0 0 + M 1 0 = s := by
    simpa [colSum, Fin.sum_univ_two] using hM.col_eq 0
  exact add_left_cancel (hrow.trans hcol.symm)

/-- **Universal `2 × 2` Magic Square Impossibility**: Over every cancellative commutative additive
monoid `R`, no `2 × 2` magic square with pairwise distinct entries exists. -/
theorem no_two_by_two_magic_square {R : Type*} [AddCancelCommMonoid R]
    (M : Matrix (Fin 2) (Fin 2) R) (s : R) : ¬ IsMagicSquare M s := by
  rintro ⟨hsemi, hdist⟩
  have heq : M 0 1 = M 1 0 := two_by_two_off_diag_eq M s hsemi
  have hpair : ((0 : Fin 2), (1 : Fin 2)) = ((1 : Fin 2), (0 : Fin 2)) := hdist heq
  have hzero_eq_one : (0 : Fin 2) = 1 := congrArg Prod.fst hpair
  exact Fin.zero_ne_one hzero_eq_one

/-- Immediate corollary: no `2 × 2` magic square of squares exists over any commutative ring. -/
theorem no_two_by_two_magic_square_of_squares {R : Type*} [CommRing R]
    (X : Matrix (Fin 2) (Fin 2) R) (s : R) : ¬ IsMagicSquareOfSquares X s :=
  no_two_by_two_magic_square (hadamardSquare X) s

/-! ## Explicit `Fin 3` expansion helpers and Characteristic-Free Center Rigidity -/

lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

lemma fin_three_sum {R : Type*} [AddCommMonoid R] (f : Fin 3 → R) :
    (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

lemma fin_three_rev_zero : Fin.rev (0 : Fin 3) = 2 := by decide
lemma fin_three_rev_one : Fin.rev (1 : Fin 3) = 1 := by decide
lemma fin_three_rev_two : Fin.rev (2 : Fin 3) = 0 := by decide

/-- **Characteristic-Free `3 × 3` Center-Sum Theorem**: Over *every* commutative ring `R` (with no
assumption on `2` or `3`), the magic sum `s` of any `3 × 3` semi-magic-with-diagonals matrix `S`
satisfies `s = 3 * S 1 1`. -/
theorem three_by_three_magic_sum_eq_three_mul_center {R : Type*} [CommRing R]
    (S : Matrix (Fin 3) (Fin 3) R) (s : R) (hS : IsSemiMagicWithDiagonals S s) :
    s = 3 * S 1 1 := by
  have hr0 : S 0 0 + S 0 1 + S 0 2 = s := by
    simpa [rowSum, Fin.sum_univ_three] using hS.row_eq 0
  have hr2 : S 2 0 + S 2 1 + S 2 2 = s := by
    simpa [rowSum, Fin.sum_univ_three] using hS.row_eq 2
  have hc1 : S 0 1 + S 1 1 + S 2 1 = s := by
    simpa [colSum, Fin.sum_univ_three] using hS.col_eq 1
  have hd1 : S 0 0 + S 1 1 + S 2 2 = s := by
    simpa [mainDiagSum, Fin.sum_univ_three] using hS.mainDiag_eq
  have hd2 : S 0 2 + S 1 1 + S 2 0 = s := by
    simpa [antiDiagSum, Fin.sum_univ_three, fin_three_rev_zero, fin_three_rev_one,
      fin_three_rev_two] using hS.antiDiag_eq
  linear_combination hr0 + hr2 - hc1 - hd1 - hd2

/-- **Four Central Arithmetic Progressions**: In every `3 × 3` semi-magic-with-diagonals matrix `S`
over any commutative ring `R`, every cell `(i, j)` and its central opposite
`(Fin.rev i, Fin.rev j)` satisfy `S i j + S (Fin.rev i) (Fin.rev j) = 2 * S 1 1`. -/
theorem four_central_arithmetic_progressions {R : Type*} [CommRing R]
    (S : Matrix (Fin 3) (Fin 3) R) (s : R) (hS : IsSemiMagicWithDiagonals S s)
    (i j : Fin 3) :
    S i j + S (Fin.rev i) (Fin.rev j) = 2 * S 1 1 := by
  have hs : s = 3 * S 1 1 := three_by_three_magic_sum_eq_three_mul_center S s hS
  have hr1 : S 1 0 + S 1 1 + S 1 2 = s := by
    simpa [rowSum, Fin.sum_univ_three] using hS.row_eq 1
  have hc1 : S 0 1 + S 1 1 + S 2 1 = s := by
    simpa [colSum, Fin.sum_univ_three] using hS.col_eq 1
  have hd1 : S 0 0 + S 1 1 + S 2 2 = s := by
    simpa [mainDiagSum, Fin.sum_univ_three] using hS.mainDiag_eq
  have hd2 : S 0 2 + S 1 1 + S 2 0 = s := by
    simpa [antiDiagSum, Fin.sum_univ_three, fin_three_rev_zero, fin_three_rev_one,
      fin_three_rev_two] using hS.antiDiag_eq
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    simp only [fin_three_rev_zero, fin_three_rev_one, fin_three_rev_two]
  · linear_combination hd1 + hs
  · linear_combination hc1 + hs
  · linear_combination hd2 + hs
  · linear_combination hr1 + hs
  · ring
  · linear_combination hr1 + hs
  · linear_combination hd2 + hs
  · linear_combination hc1 + hs
  · linear_combination hd1 + hs

/-! ## Lucas's division-free three-parameter linear isomorphism -/

/-- **Lucas's `3 × 3` Magic Square Matrix (`1891`)**:
`lucasMatrix z x y` has center `z`, bottom-left `z + x`, and bottom-right `z + y`:
```
  z - y       z + x + y   z - x
  z - x + y   z           z + x - y
  z + x       z - x - y   z + y
```
Matching Equation (1) and Remark 1.5 (`z J - y N₁ + x N₂`) of Auel and Singer (`arXiv:2609.09351`). -/
def lucasMatrix {R : Type*} [CommRing R] (z x y : R) : Matrix (Fin 3) (Fin 3) R :=
  ![![z - y, z + x + y, z - x],
    ![z - x + y, z, z + x - y],
    ![z + x, z - x - y, z + y]]

/-- Every `lucasMatrix z x y` is semi-magic with diagonals of magic sum `3 * z`. -/
theorem isSemiMagicWithDiagonals_lucasMatrix {R : Type*} [CommRing R] (z x y : R) :
    IsSemiMagicWithDiagonals (lucasMatrix z x y) (3 * z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      simp [rowSum, lucasMatrix, Fin.sum_univ_three] <;> ring
  · intro j
    rcases fin_three_cases j with rfl | rfl | rfl <;>
      simp [colSum, lucasMatrix, Fin.sum_univ_three] <;> ring
  · simp [mainDiagSum, lucasMatrix, Fin.sum_univ_three]
    ring
  · simp [antiDiagSum, lucasMatrix, Fin.sum_univ_three, fin_three_rev_one,
      fin_three_rev_two]
    ring

/-- **Division-Free Lucas Structure Theorem**: Over *every* commutative ring `R`, any `3 × 3`
semi-magic-with-diagonals matrix `S` equals `lucasMatrix (S 1 1) (S 2 0 - S 1 1) (S 2 2 - S 1 1)`. -/
theorem eq_lucasMatrix_of_isSemiMagicWithDiagonals {R : Type*} [CommRing R]
    (S : Matrix (Fin 3) (Fin 3) R) (s : R) (hS : IsSemiMagicWithDiagonals S s) :
    S = lucasMatrix (S 1 1) (S 2 0 - S 1 1) (S 2 2 - S 1 1) := by
  have hs : s = 3 * S 1 1 := three_by_three_magic_sum_eq_three_mul_center S s hS
  have hr0 : S 0 0 + S 0 1 + S 0 2 = s := by
    simpa [rowSum, Fin.sum_univ_three] using hS.row_eq 0
  have hr2 : S 2 0 + S 2 1 + S 2 2 = s := by
    simpa [rowSum, Fin.sum_univ_three] using hS.row_eq 2
  have hc0 : S 0 0 + S 1 0 + S 2 0 = s := by
    simpa [colSum, Fin.sum_univ_three] using hS.col_eq 0
  have hc2 : S 0 2 + S 1 2 + S 2 2 = s := by
    simpa [colSum, Fin.sum_univ_three] using hS.col_eq 2
  have hd1 : S 0 0 + S 1 1 + S 2 2 = s := by
    simpa [mainDiagSum, Fin.sum_univ_three] using hS.mainDiag_eq
  have hd2 : S 0 2 + S 1 1 + S 2 0 = s := by
    simpa [antiDiagSum, Fin.sum_univ_three, fin_three_rev_zero, fin_three_rev_one,
      fin_three_rev_two] using hS.antiDiag_eq
  ext i j
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    simp [lucasMatrix]
  · linear_combination hd1 + hs
  · linear_combination hr0 - hd1 - hd2 - hs
  · linear_combination hd2 + hs
  · linear_combination hc0 - hd1
  · linear_combination hc2 - hd2
  · linear_combination hr2 + hs

/-- Complete equivalence between `IsSemiMagicWithDiagonals S s` and the division-free Lucas
parametrization over any commutative ring `R`. -/
theorem isSemiMagicWithDiagonals_iff_eq_lucasMatrix {R : Type*} [CommRing R]
    (S : Matrix (Fin 3) (Fin 3) R) (s : R) :
    IsSemiMagicWithDiagonals S s ↔
      ∃ z x y : R, s = 3 * z ∧ S = lucasMatrix z x y := by
  constructor
  · intro hS
    refine ⟨S 1 1, S 2 0 - S 1 1, S 2 2 - S 1 1,
      three_by_three_magic_sum_eq_three_mul_center S s hS,
      eq_lucasMatrix_of_isSemiMagicWithDiagonals S s hS⟩
  · rintro ⟨z, x, y, rfl, rfl⟩
    exact isSemiMagicWithDiagonals_lucasMatrix z x y

/-- **Exact Distinctness Criterion for `lucasMatrix z x y`**: Over any `2`-torsion-free commutative
ring `R`, the nine entries of `lucasMatrix z x y` are pairwise distinct if and only if the two
step displacements `(x, y)` avoid the eight forbidden linear hyperplanes
`x = 0`, `y = 0`, `x = y`, `x = -y`, `x = 2y`, `y = 2x`, `x = -2y`, and `y = -2x`. -/
theorem hasPairwiseDistinctEntries_lucasMatrix_iff {R : Type*} [CommRing R]
    (hTwo : ∀ a : R, 2 * a = 0 → a = 0) (z x y : R) :
    HasPairwiseDistinctEntries (lucasMatrix z x y) ↔
      x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x ≠ -y ∧ x ≠ 2 * y ∧ y ≠ 2 * x ∧ x ≠ -(2 * y) ∧ y ≠ -(2 * x) := by
  constructor
  · intro hInj
    have hne : ∀ p q : Fin 3 × Fin 3, p ≠ q →
        lucasMatrix z x y p.1 p.2 ≠ lucasMatrix z x y q.1 q.2 :=
      fun p q hpq hEq => hpq (hInj hEq)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hx
      apply hne (1, 1) (2, 0) (by decide)
      simp [lucasMatrix, hx]
    · intro hy
      apply hne (1, 1) (2, 2) (by decide)
      simp [lucasMatrix, hy]
    · intro hxy
      apply hne (2, 0) (2, 2) (by decide)
      simp [lucasMatrix, hxy]
    · intro hxy
      apply hne (0, 1) (1, 1) (by decide)
      simp [lucasMatrix, hxy]
    · intro hx2y
      apply hne (0, 0) (1, 0) (by decide)
      simp [lucasMatrix, hx2y]
      ring
    · intro hy2x
      apply hne (0, 2) (1, 2) (by decide)
      simp [lucasMatrix, hy2x]
      ring
    · intro hxm2y
      apply hne (0, 0) (0, 1) (by decide)
      simp [lucasMatrix, hxm2y]
      ring
    · intro hym2x
      apply hne (0, 1) (0, 2) (by decide)
      simp [lucasMatrix, hym2x]
      ring
  · rintro ⟨hx, hy, hxy, hxny, hx2y, hy2x, hxm2y, hym2x⟩
    intro p q hEq
    rcases p with ⟨i, j⟩
    rcases q with ⟨k, l⟩
    by_contra hpq
    have hSub : lucasMatrix z x y i j - lucasMatrix z x y k l = 0 := sub_eq_zero.mpr hEq
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;>
      rcases fin_three_cases k with rfl | rfl | rfl <;>
      rcases fin_three_cases l with rfl | rfl | rfl
    all_goals
      first
      | exact hpq rfl
      | (simp only [lucasMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons] at hSub
         first
         | exact hx (by linear_combination hSub)
         | exact hx (by linear_combination -hSub)
         | exact hx (hTwo x (by linear_combination hSub))
         | exact hx (hTwo x (by linear_combination -hSub))
         | exact hy (by linear_combination hSub)
         | exact hy (by linear_combination -hSub)
         | exact hy (hTwo y (by linear_combination hSub))
         | exact hy (hTwo y (by linear_combination -hSub))
         | exact hxy (eq_of_sub_eq_zero (by linear_combination hSub))
         | exact hxy (eq_of_sub_eq_zero (by linear_combination -hSub))
         | exact hxy (eq_of_sub_eq_zero (hTwo (x - y) (by linear_combination hSub)))
         | exact hxy (eq_of_sub_eq_zero (hTwo (x - y) (by linear_combination -hSub)))
         | exact hxny (eq_neg_of_add_eq_zero_left (by linear_combination hSub))
         | exact hxny (eq_neg_of_add_eq_zero_left (by linear_combination -hSub))
         | exact hxny (eq_neg_of_add_eq_zero_left (hTwo (x + y) (by linear_combination hSub)))
         | exact hxny (eq_neg_of_add_eq_zero_left (hTwo (x + y) (by linear_combination -hSub)))
         | exact hx2y (eq_of_sub_eq_zero (by linear_combination hSub))
         | exact hx2y (eq_of_sub_eq_zero (by linear_combination -hSub))
         | exact hy2x (eq_of_sub_eq_zero (by linear_combination hSub))
         | exact hy2x (eq_of_sub_eq_zero (by linear_combination -hSub))
         | exact hxm2y (eq_neg_of_add_eq_zero_left (by linear_combination hSub))
         | exact hxm2y (eq_neg_of_add_eq_zero_left (by linear_combination -hSub))
         | exact hym2x (eq_neg_of_add_eq_zero_left (by linear_combination hSub))
         | exact hym2x (eq_neg_of_add_eq_zero_left (by linear_combination -hSub)))

/-! ## Auel–Singer Gröbner quadric system (`arXiv:2609.09351`, §1.1) -/

/-- The six diagonal Gröbner quadrics cutting out the projective variety `V ⊂ ℙ⁸` of `3 × 3`
magic squares of squares in coordinates
`A = X 0 0, B = X 0 1, C = X 0 2, D = X 1 0, M = X 1 1, E = X 1 2, F = X 2 0, G = X 2 1, H = X 2 2`
(Auel and Singer, `arXiv:2609.09351`, Section 1.1). -/
structure SatisfiesAuelSingerGrobnerQuadrics {R : Type*} [CommRing R]
    (X : Matrix (Fin 3) (Fin 3) R) : Prop where
  quad_top_left :
    3 * (X 0 0) ^ 2 - 2 * (X 2 0) ^ 2 - 2 * (X 2 1) ^ 2 + (X 2 2) ^ 2 = 0
  quad_top_mid :
    3 * (X 0 1) ^ 2 - 2 * (X 2 0) ^ 2 + (X 2 1) ^ 2 - 2 * (X 2 2) ^ 2 = 0
  quad_top_right :
    3 * (X 0 2) ^ 2 + (X 2 0) ^ 2 - 2 * (X 2 1) ^ 2 - 2 * (X 2 2) ^ 2 = 0
  quad_mid_left :
    3 * (X 1 0) ^ 2 + 2 * (X 2 0) ^ 2 - (X 2 1) ^ 2 - 4 * (X 2 2) ^ 2 = 0
  quad_mid_right :
    3 * (X 1 2) ^ 2 - 4 * (X 2 0) ^ 2 - (X 2 1) ^ 2 + 2 * (X 2 2) ^ 2 = 0
  quad_center :
    3 * (X 1 1) ^ 2 - (X 2 0) ^ 2 - (X 2 1) ^ 2 - (X 2 2) ^ 2 = 0

/-- **Auel–Singer Gröbner Quadric Equivalence**: Over any `3`-regular commutative ring `R`,
`hadamardSquare X` is a `3 × 3` semi-magic-with-diagonals square of magic sum `s` if and only if
`s = 3 * (X 1 1) ^ 2` and `X` satisfies the six Auel–Singer Gröbner quadrics. -/
theorem auel_singer_grobner_quadrics_iff {R : Type*} [CommRing R]
    (hThree : ∀ a : R, 3 * a = 0 → a = 0)
    (X : Matrix (Fin 3) (Fin 3) R) (s : R) :
    IsSemiMagicWithDiagonals (hadamardSquare X) s ↔
      s = 3 * (X 1 1) ^ 2 ∧ SatisfiesAuelSingerGrobnerQuadrics X := by
  constructor
  · intro hS
    have hs : s = 3 * (X 1 1) ^ 2 :=
      three_by_three_magic_sum_eq_three_mul_center (hadamardSquare X) s hS
    have hL := eq_lucasMatrix_of_isSemiMagicWithDiagonals (hadamardSquare X) s hS
    have h00 : (X 0 0) ^ 2 = (X 1 1) ^ 2 - ((X 2 2) ^ 2 - (X 1 1) ^ 2) :=
      congrFun (congrFun hL 0) 0
    have h01 : (X 0 1) ^ 2 =
        (X 1 1) ^ 2 + ((X 2 0) ^ 2 - (X 1 1) ^ 2) + ((X 2 2) ^ 2 - (X 1 1) ^ 2) :=
      congrFun (congrFun hL 0) 1
    have h02 : (X 0 2) ^ 2 = (X 1 1) ^ 2 - ((X 2 0) ^ 2 - (X 1 1) ^ 2) :=
      congrFun (congrFun hL 0) 2
    have h10 : (X 1 0) ^ 2 =
        (X 1 1) ^ 2 - ((X 2 0) ^ 2 - (X 1 1) ^ 2) + ((X 2 2) ^ 2 - (X 1 1) ^ 2) :=
      congrFun (congrFun hL 1) 0
    have h12 : (X 1 2) ^ 2 =
        (X 1 1) ^ 2 + ((X 2 0) ^ 2 - (X 1 1) ^ 2) - ((X 2 2) ^ 2 - (X 1 1) ^ 2) :=
      congrFun (congrFun hL 1) 2
    have h21 : (X 2 1) ^ 2 =
        (X 1 1) ^ 2 - ((X 2 0) ^ 2 - (X 1 1) ^ 2) - ((X 2 2) ^ 2 - (X 1 1) ^ 2) :=
      congrFun (congrFun hL 2) 1
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination 3 * h00 - 2 * h21
    · linear_combination 3 * h01 + h21
    · linear_combination 3 * h02 - 2 * h21
    · linear_combination 3 * h10 - h21
    · linear_combination 3 * h12 - h21
    · linear_combination -h21
  · rintro ⟨rfl, hQ⟩
    rcases hQ with ⟨q00, q01, q02, q10, q12, q11⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        simp only [rowSum, hadamardSquare, Fin.sum_univ_three]
      · exact eq_of_sub_eq_zero (hThree _ (by linear_combination q00 + q01 + q02 - 3 * q11))
      · exact eq_of_sub_eq_zero (hThree _ (by linear_combination q10 + q12 - 2 * q11))
      · linear_combination -q11
    · intro j
      rcases fin_three_cases j with rfl | rfl | rfl <;>
        simp only [colSum, hadamardSquare, Fin.sum_univ_three]
      · exact eq_of_sub_eq_zero (hThree _ (by linear_combination q00 + q10 - 3 * q11))
      · exact eq_of_sub_eq_zero (hThree _ (by linear_combination q01 - 2 * q11))
      · exact eq_of_sub_eq_zero (hThree _ (by linear_combination q02 + q12 - 3 * q11))
    · simp only [mainDiagSum, hadamardSquare, Fin.sum_univ_three]
      exact eq_of_sub_eq_zero (hThree _ (by linear_combination q00 - 2 * q11))
    · simp only [antiDiagSum, hadamardSquare, Fin.sum_univ_three, fin_three_rev_zero,
        fin_three_rev_one, fin_three_rev_two]
      exact eq_of_sub_eq_zero (hThree _ (by linear_combination q02 - 2 * q11))

/-! ## Universal Odd Distinct-Entry Count Theorem & `Z_3` Rational Conic Witness -/

/-- The finite set of distinct entry values appearing in a `3 × 3` matrix `S`. -/
def distinctEntryValues {R : Type*} [DecidableEq R] (S : Matrix (Fin 3) (Fin 3) R) : Finset R :=
  Finset.univ.image (fun p : Fin 3 × Fin 3 => S p.1 p.2)

/-- **Universal Odd Distinct-Entry Count Theorem**: Over *every* `2`-torsion-free commutative ring
`R`, the set of distinct entry values of any `3 × 3` semi-magic-with-diagonals matrix `S` has
**odd cardinality** (`1, 3, 5, 7, or 9`, never `2, 4, 6, or 8`), because central reflection
`v ↦ 2 * S 1 1 - v` restricts to an involution on `distinctEntryValues S` whose unique fixed point
is `S 1 1`. This gives a conceptual proof of why the nondistinct locus `Z ⊂ V` in Auel and Singer
(`arXiv:2609.09351`, Proposition 3.1) decomposes strictly into `Z_3 ∪ Z_5 ∪ Z_7` alongside the
constant `1`-value points. -/
theorem odd_card_distinct_entries_three_by_three {R : Type*} [CommRing R] [DecidableEq R]
    (hTwo : ∀ a : R, 2 * a = 0 → a = 0)
    (S : Matrix (Fin 3) (Fin 3) R) (s : R) (hS : IsSemiMagicWithDiagonals S s) :
    Odd (distinctEntryValues S).card := by
  let c : R := S 1 1
  let U : Finset R := (distinctEntryValues S).erase c
  have hc_mem : c ∈ distinctEntryValues S := by
    refine Finset.mem_image.mpr ⟨(1, 1), Finset.mem_univ _, rfl⟩
  have hcard : (distinctEntryValues S).card = U.card + 1 :=
    (Finset.card_erase_add_one hc_mem).symm
  have hInv : ∀ v ∈ U, 2 * c - v ∈ U := by
    intro v hv
    have hv_ne : v ≠ c := (Finset.mem_erase.mp hv).1
    have hv_mem : v ∈ distinctEntryValues S := (Finset.mem_erase.mp hv).2
    rcases Finset.mem_image.mp hv_mem with ⟨⟨i, j⟩, _, rfl⟩
    dsimp only at hv_ne ⊢
    have hopp : S i j + S (Fin.rev i) (Fin.rev j) = 2 * c :=
      four_central_arithmetic_progressions S s hS i j
    have hval : 2 * c - S i j = S (Fin.rev i) (Fin.rev j) := by
      linear_combination -hopp
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hfix
      apply hv_ne
      linear_combination -hfix
    · rw [hval]
      exact Finset.mem_image.mpr ⟨(Fin.rev i, Fin.rev j), Finset.mem_univ _, rfl⟩
  have hNoFix : ∀ v ∈ U, 2 * c - v ≠ v := by
    intro v hv hfix
    have hv_ne : v ≠ c := (Finset.mem_erase.mp hv).1
    apply hv_ne
    apply eq_of_sub_eq_zero
    exact hTwo (v - c) (by linear_combination -hfix)
  have hEvenAux : ∀ (n : ℕ) (F : Finset R),
      F.card = n → (∀ v ∈ F, 2 * c - v ∈ F) → (∀ v ∈ F, 2 * c - v ≠ v) → Even F.card := by
    intro n
    refine Nat.strongRecOn n (fun n ih => ?_)
    intro F hFn hFclosed hFfree
    rcases F.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · let w : R := 2 * c - v
      have hw : w ∈ F := hFclosed v hv
      have hvw : w ≠ v := hFfree v hv
      let F' : Finset R := (F.erase v).erase w
      have hw_in_erase : w ∈ F.erase v := Finset.mem_erase.mpr ⟨hvw, hw⟩
      have hcard1 : (F.erase v).card + 1 = F.card := Finset.card_erase_add_one hv
      have hcard2 : F'.card + 1 = (F.erase v).card := Finset.card_erase_add_one hw_in_erase
      have hF'lt : F'.card < n := by omega
      have hF'closed : ∀ u ∈ F', 2 * c - u ∈ F' := by
        intro u hu
        have huw : u ≠ w := (Finset.mem_erase.mp hu).1
        have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have huF : u ∈ F := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hFclosed u huF⟩⟩
        · intro hEq
          apply huv
          dsimp only [w] at hEq
          linear_combination -hEq
        · intro hEq
          apply huw
          dsimp only [w]
          rw [← hEq]
          ring
      have hF'free : ∀ u ∈ F', 2 * c - u ≠ u :=
        fun u hu => hFfree u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
      rcases ih F'.card hF'lt F' rfl hF'closed hF'free with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      omega
  rcases hEvenAux U.card U rfl hInv hNoFix with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega

/-- Corollary: the cardinality of `distinctEntryValues S` for any `3 × 3` semi-magic-with-diagonals
matrix over a `2`-torsion-free commutative ring belongs strictly to `{1, 3, 5, 7, 9}`. -/
theorem card_distinct_entries_mem_odd_set {R : Type*} [CommRing R] [DecidableEq R]
    (hTwo : ∀ a : R, 2 * a = 0 → a = 0)
    (S : Matrix (Fin 3) (Fin 3) R) (s : R) (hS : IsSemiMagicWithDiagonals S s) :
    (distinctEntryValues S).card ∈ ({1, 3, 5, 7, 9} : Finset ℕ) := by
  have hle : (distinctEntryValues S).card ≤ 9 := by
    calc (distinctEntryValues S).card
      _ ≤ (Finset.univ : Finset (Fin 3 × Fin 3)).card := Finset.card_image_le
      _ = 9 := by decide
  rcases odd_card_distinct_entries_three_by_three hTwo S s hS with ⟨k, hk⟩
  have hk_le : k ≤ 4 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Explicit `3`-distinct-entry cyclic magic square of squares on Auel and Singer's rational conic
locus `Z_3` (`7² + 17² = 2 · 13² = 338`, magic sum `3 · 169 = 507`, `arXiv:2609.09351`, §3.1). -/
def cyclicThreeEntryRootMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![13, 7, 17],
    ![17, 13, 7],
    ![7, 17, 13]]

theorem isSemiMagicWithDiagonals_cyclicThreeEntry :
    IsSemiMagicWithDiagonals (hadamardSquare cyclicThreeEntryRootMatrix) 507 ∧
      (distinctEntryValues (hadamardSquare cyclicThreeEntryRootMatrix)).card = 3 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro j; fin_cases j <;> decide
    · decide
    · decide
  · decide

/-! ## Zero-Entry Exclusion and Positive / Integer / Rational Equivalence (Auel–Singer Lemma 1.2) -/

/-- Elementary `2`-adic infinite-descent lemma: in `ℕ`, `m * m = 2 * (n * n)` implies `m = 0 ∧ n = 0`. -/
private lemma nat_sq_eq_two_mul_sq_imp_zero :
    ∀ s m n : ℕ, m + n = s → m * m = 2 * (n * n) → m = 0 ∧ n = 0 := by
  intro s
  refine Nat.strongRecOn s (fun s ih => ?_)
  intro m n hsum heq
  by_cases h0 : m + n = 0
  · omega
  · have hm2 : m % 2 = 0 := by
      rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0m | h1m
      · exact h0m
      · exfalso
        have hm_split : m = 2 * (m / 2) + 1 := by omega
        have hodd_sq : m * m = 4 * ((m / 2) * (m / 2) + (m / 2)) + 1 := by
          conv_lhs => rw [hm_split]
          ring
        omega
    let m' : ℕ := m / 2
    have hm_eq : m = 2 * m' := by omega
    have hn_eq_sq : n * n = 2 * (m' * m') := by
      rw [hm_eq] at heq
      nlinarith
    have hn2 : n % 2 = 0 := by
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0n | h1n
      · exact h0n
      · exfalso
        have hn_split : n = 2 * (n / 2) + 1 := by omega
        have hodd_sq : n * n = 4 * ((n / 2) * (n / 2) + (n / 2)) + 1 := by
          conv_lhs => rw [hn_split]
          ring
        omega
    let n' : ℕ := n / 2
    have hn_eq : n = 2 * n' := by omega
    have hlt_s : m' + n' < s := by omega
    have heq' : m' * m' = 2 * (n' * n') := by
      rw [hn_eq] at hn_eq_sq
      nlinarith
    rcases ih (m' + n') hlt_s m' n' rfl heq' with ⟨hm', hn'⟩
    omega

/-- No integer pair satisfies `a² = 2 * b²` except `a = 0` and `b = 0`. -/
lemma int_sq_eq_two_mul_sq_imp_zero {a b : ℤ} (h : a ^ 2 = 2 * b ^ 2) : a = 0 ∧ b = 0 := by
  have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
    zify
    simpa [sq, Int.natAbs_mul_self'] using h
  rcases nat_sq_eq_two_mul_sq_imp_zero (a.natAbs + b.natAbs) a.natAbs b.natAbs rfl hnat with
    ⟨ha, hb⟩
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

/-- Elementary `3`-adic infinite-descent lemma: in `ℕ`, `m * m = 3 * (n * n)` implies `m = 0 ∧ n = 0`. -/
lemma nat_sq_eq_three_mul_sq_imp_zero :
    ∀ s m n : ℕ, m + n = s → m * m = 3 * (n * n) → m = 0 ∧ n = 0 := by
  intro s
  refine Nat.strongRecOn s (fun s ih => ?_)
  intro m n hsum heq
  by_cases h0 : m + n = 0
  · omega
  · have hm3 : m % 3 = 0 := by
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h0m | h1m | h2m
      · exact h0m
      · exfalso
        have hm_split : m = 3 * (m / 3) + 1 := by omega
        have hsq : m * m = 3 * (3 * (m / 3) * (m / 3) + 2 * (m / 3)) + 1 := by
          conv_lhs => rw [hm_split]
          ring
        omega
      · exfalso
        have hm_split : m = 3 * (m / 3) + 2 := by omega
        have hsq : m * m = 3 * (3 * (m / 3) * (m / 3) + 4 * (m / 3) + 1) + 1 := by
          conv_lhs => rw [hm_split]
          ring
        omega
    let m' : ℕ := m / 3
    have hm_eq : m = 3 * m' := by omega
    have hn_eq_sq : n * n = 3 * (m' * m') := by
      rw [hm_eq] at heq
      nlinarith
    have hn3 : n % 3 = 0 := by
      rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0n | h1n | h2n
      · exact h0n
      · exfalso
        have hn_split : n = 3 * (n / 3) + 1 := by omega
        have hsq : n * n = 3 * (3 * (n / 3) * (n / 3) + 2 * (n / 3)) + 1 := by
          conv_lhs => rw [hn_split]
          ring
        omega
      · exfalso
        have hn_split : n = 3 * (n / 3) + 2 := by omega
        have hsq : n * n = 3 * (3 * (n / 3) * (n / 3) + 4 * (n / 3) + 1) + 1 := by
          conv_lhs => rw [hn_split]
          ring
        omega
    let n' : ℕ := n / 3
    have hn_eq : n = 3 * n' := by omega
    have hlt_s : m' + n' < s := by omega
    have heq' : m' * m' = 3 * (n' * n') := by
      rw [hn_eq] at hn_eq_sq
      nlinarith
    rcases ih (m' + n') hlt_s m' n' rfl heq' with ⟨hm', hn'⟩
    omega

/-- No integer pair satisfies `a² = 3 * b²` except `a = 0` and `b = 0`. -/
lemma int_sq_eq_three_mul_sq_imp_zero {a b : ℤ} (h : a ^ 2 = 3 * b ^ 2) : a = 0 ∧ b = 0 := by
  have hnat : a.natAbs * a.natAbs = 3 * (b.natAbs * b.natAbs) := by
    zify
    simpa [sq, Int.natAbs_mul_self'] using h
  rcases nat_sq_eq_three_mul_sq_imp_zero (a.natAbs + b.natAbs) a.natAbs b.natAbs rfl hnat with
    ⟨ha, hb⟩
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

/-- **Zero-Entry Exclusion over `ℤ` (Auel–Singer Lemma 1.2)**: Every `3 × 3` magic square of nine
pairwise distinct integer squares has all nine roots strictly nonzero and all nine squared entries
strictly positive. -/
theorem no_zero_entry_three_by_three_magic_square_of_squares_int
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ) (hX : IsMagicSquareOfSquares X s) :
    ∀ i j : Fin 3, X i j ≠ 0 ∧ 0 < (X i j) ^ 2 := by
  rcases hX with ⟨hsemi, hdist⟩
  intro i j
  have hnz : X i j ≠ 0 := by
    intro hzero
    by_cases hcenter : (i, j) = (1, 1)
    · rcases Prod.mk.inj hcenter with ⟨rfl, rfl⟩
      have hopp := four_central_arithmetic_progressions (hadamardSquare X) s hsemi 0 0
      simp only [hadamardSquare, fin_three_rev_zero, hzero] at hopp
      have hsum0 : (X 0 0) ^ 2 + (X 2 2) ^ 2 = 0 := by linarith
      have h00 : (X 0 0) ^ 2 = 0 := by nlinarith [sq_nonneg (X 0 0), sq_nonneg (X 2 2)]
      have h22 : (X 2 2) ^ 2 = 0 := by nlinarith [sq_nonneg (X 0 0), sq_nonneg (X 2 2)]
      have hpair : ((0 : Fin 3), (0 : Fin 3)) = (2, 2) :=
        hdist (by simp [hadamardSquare, h00, h22])
      exact absurd (congrArg Prod.fst hpair) (by decide)
    · have hopp := four_central_arithmetic_progressions (hadamardSquare X) s hsemi i j
      dsimp [hadamardSquare] at hopp
      rw [hzero] at hopp
      have h2sq : (X (Fin.rev i) (Fin.rev j)) ^ 2 = 2 * (X 1 1) ^ 2 := by linarith
      rcases int_sq_eq_two_mul_sq_imp_zero h2sq with ⟨_, h11⟩
      have hpair : (i, j) = (1, 1) :=
        hdist (by simp [hadamardSquare, hzero, h11])
      exact hcenter hpair
  exact ⟨hnz, sq_pos_of_ne_zero hnz⟩

/-- Scaling a `3 × 3` magic square of squares over an integral domain by a nonzero constant `d ≠ 0`
preserves `IsMagicSquareOfSquares` while scaling the magic sum by `d²`. -/
theorem isMagicSquareOfSquares_smul {n : ℕ} {R : Type*} [CommRing R] [NoZeroDivisors R]
    (X : Matrix (Fin n) (Fin n) R) (s d : R) (hd : d ≠ 0)
    (hX : IsMagicSquareOfSquares X s) :
    IsMagicSquareOfSquares (d • X) (d ^ 2 * s) := by
  rcases hX with ⟨hsemi, hdist⟩
  have hsq : ∀ i j : Fin n, hadamardSquare (d • X) i j = d ^ 2 * (X i j) ^ 2 := by
    intro i j
    simp [hadamardSquare]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    dsimp only [rowSum]
    simp_rw [hsq, ← Finset.mul_sum]
    exact congrArg (fun t => d ^ 2 * t) (hsemi.row_eq i)
  · intro j
    dsimp only [colSum]
    simp_rw [hsq, ← Finset.mul_sum]
    exact congrArg (fun t => d ^ 2 * t) (hsemi.col_eq j)
  · dsimp only [mainDiagSum]
    simp_rw [hsq, ← Finset.mul_sum]
    exact congrArg (fun t => d ^ 2 * t) hsemi.mainDiag_eq
  · dsimp only [antiDiagSum]
    simp_rw [hsq, ← Finset.mul_sum]
    exact congrArg (fun t => d ^ 2 * t) hsemi.antiDiag_eq
  · intro p q hEq
    apply hdist
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have hEq' : d ^ 2 * (X p.1 p.2) ^ 2 = d ^ 2 * (X q.1 q.2) ^ 2 := by
      simpa only [hsq] using hEq
    exact mul_left_cancel₀ hd2 hEq'

/-- **Exact Equivalence of Rational, Integer, and Positive-Integer `3 × 3` Magic Squares of
Squares**: Existence of a `3 × 3` magic square of nine distinct rational squares is equivalent to
existence of a `3 × 3` magic square of nine distinct positive integer squares with strictly
positive roots. -/
theorem exists_rat_magic_square_of_squares_iff_exists_pos_int :
    (∃ (Q : Matrix (Fin 3) (Fin 3) ℚ) (s : ℚ), IsMagicSquareOfSquares Q s) ↔
      (∃ (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ),
        IsMagicSquareOfSquares X s ∧ ∀ i j : Fin 3, 0 < X i j) := by
  constructor
  · rintro ⟨Q, s, hQ⟩
    let D : ℕ := ∏ p : Fin 3 × Fin 3, (Q p.1 p.2).den
    have hD_pos : 0 < D := Finset.prod_pos (fun p _ => (Q p.1 p.2).pos)
    have hD_ne_rat : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
    have hScaled : IsMagicSquareOfSquares ((D : ℚ) • Q) ((D : ℚ) ^ 2 * s) :=
      isMagicSquareOfSquares_smul Q s (D : ℚ) hD_ne_rat hQ
    let Z : Matrix (Fin 3) (Fin 3) ℤ :=
      fun i j => (Q i j).num * ↑(D / (Q i j).den)
    have hZ_cast : ∀ i j : Fin 3, (Z i j : ℚ) = (D : ℚ) * Q i j := by
      intro i j
      set r : ℚ := Q i j
      have hden_dvd : r.den ∣ D :=
        Finset.dvd_prod_of_mem (fun p : Fin 3 × Fin 3 => (Q p.1 p.2).den) (Finset.mem_univ (i, j))
      have hD_split : ((D / r.den : ℕ) : ℚ) * (r.den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hden_dvd
      have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      change ((r.num * ↑(D / r.den) : ℤ) : ℚ) = (D : ℚ) * r
      push_cast
      conv_rhs => rw [hr_eq]
      calc (r.num : ℚ) * ((D / r.den : ℕ) : ℚ)
        _ = ((D / r.den : ℕ) : ℚ) * (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by
            field_simp [hden_ne]
        _ = (D : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by rw [hD_split]
    let sZ : ℤ := 3 * (Z 1 1) ^ 2
    have hs_eq : (D : ℚ) ^ 2 * s = (sZ : ℚ) := by
      have hc := three_by_three_magic_sum_eq_three_mul_center
        (hadamardSquare ((D : ℚ) • Q)) ((D : ℚ) ^ 2 * s) hScaled.1
      dsimp [hadamardSquare, sZ] at hc ⊢
      push_cast
      rw [hZ_cast 1 1]
      simpa using hc
    have hZ_magic : IsMagicSquareOfSquares Z sZ := by
      rcases hScaled with ⟨hsemiQ, hdistQ⟩
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        apply Int.cast_injective (α := ℚ)
        have h := hsemiQ.row_eq i
        rw [hs_eq] at h
        simpa [rowSum, hadamardSquare, Fin.sum_univ_three, hZ_cast] using h
      · intro j
        apply Int.cast_injective (α := ℚ)
        have h := hsemiQ.col_eq j
        rw [hs_eq] at h
        simpa [colSum, hadamardSquare, Fin.sum_univ_three, hZ_cast] using h
      · apply Int.cast_injective (α := ℚ)
        have h := hsemiQ.mainDiag_eq
        rw [hs_eq] at h
        simpa [mainDiagSum, hadamardSquare, Fin.sum_univ_three, hZ_cast] using h
      · apply Int.cast_injective (α := ℚ)
        have h := hsemiQ.antiDiag_eq
        rw [hs_eq] at h
        simpa [antiDiagSum, hadamardSquare, Fin.sum_univ_three, hZ_cast] using h
      · intro p q hEq
        apply hdistQ
        have hEqQ : ((Z p.1 p.2 : ℚ) ^ 2) = ((Z q.1 q.2 : ℚ) ^ 2) := by
          exact_mod_cast hEq
        simpa [hadamardSquare, hZ_cast] using hEqQ
    let Zpos : Matrix (Fin 3) (Fin 3) ℤ := fun i j => |Z i j|
    have hsq_abs : hadamardSquare Zpos = hadamardSquare Z := by
      ext i j
      simp [hadamardSquare, Zpos, sq_abs]
    refine ⟨Zpos, sZ, ?_, ?_⟩
    · simpa [IsMagicSquareOfSquares, hsq_abs] using hZ_magic
    · intro i j
      have hnz := (no_zero_entry_three_by_three_magic_square_of_squares_int Z sZ hZ_magic i j).1
      exact abs_pos.mpr hnz
  · rintro ⟨X, s, ⟨hsemi, hdist⟩, _⟩
    refine ⟨fun i j => (X i j : ℚ), (s : ℚ), ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · intro i
      simpa [rowSum, hadamardSquare, Fin.sum_univ_three] using
        congrArg (Int.cast : ℤ → ℚ) (hsemi.row_eq i)
    · intro j
      simpa [colSum, hadamardSquare, Fin.sum_univ_three] using
        congrArg (Int.cast : ℤ → ℚ) (hsemi.col_eq j)
    · simpa [mainDiagSum, hadamardSquare, Fin.sum_univ_three] using
        congrArg (Int.cast : ℤ → ℚ) hsemi.mainDiag_eq
    · simpa [antiDiagSum, hadamardSquare, Fin.sum_univ_three] using
        congrArg (Int.cast : ℤ → ℚ) hsemi.antiDiag_eq
    · intro p q hEq
      apply hdist
      exact Int.cast_injective (α := ℚ) (by simpa [hadamardSquare] using hEq)

/-! ## Lucas's Complete `3 × 3` Bimagic Square Impossibility Barrier -/

/-- **Lucas's `3 × 3` Bimagic Collapse Theorem**: Over every `2`-torsion-free integral domain `R`,
if a `3 × 3` matrix `X` has equal row, column, and diagonal sums `firstSum` *and* its entrywise
square `hadamardSquare X` also has equal row, column, and diagonal sums `secondSum`, then `X` is a
constant matrix (`∀ i j, X i j = X 1 1`). -/
theorem constant_of_three_by_three_bimagic_sums {R : Type*} [CommRing R] [NoZeroDivisors R]
    (hTwo : (2 : R) ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) R) (firstSum secondSum : R)
    (hX : IsSemiMagicWithDiagonals X firstSum)
    (hSq : IsSemiMagicWithDiagonals (hadamardSquare X) secondSum) :
    ∀ i j : Fin 3, X i j = X 1 1 := by
  have hL : X = lucasMatrix (X 1 1) (X 2 0 - X 1 1) (X 2 2 - X 1 1) :=
    eq_lucasMatrix_of_isSemiMagicWithDiagonals X firstSum hX
  set c : R := X 1 1
  set u : R := X 2 0 - X 1 1
  set v : R := X 2 2 - X 1 1
  have hdiag1 := four_central_arithmetic_progressions (hadamardSquare X) secondSum hSq 0 0
  have hdiag2 := four_central_arithmetic_progressions (hadamardSquare X) secondSum hSq 0 2
  have h00 : X 0 0 = c - v := by
    simpa [lucasMatrix] using congrFun (congrFun hL 0) 0
  have h22 : X 2 2 = c + v := by
    simpa [lucasMatrix] using congrFun (congrFun hL 2) 2
  have h02 : X 0 2 = c - u := by
    simpa [lucasMatrix] using congrFun (congrFun hL 0) 2
  have h20 : X 2 0 = c + u := by
    simpa [lucasMatrix] using congrFun (congrFun hL 2) 0
  simp only [hadamardSquare, fin_three_rev_zero, fin_three_rev_two] at hdiag1 hdiag2
  rw [h00, h22] at hdiag1
  rw [h02, h20] at hdiag2
  have hv2 : 2 * v ^ 2 = 0 := by linear_combination hdiag1
  have hu2 : 2 * u ^ 2 = 0 := by linear_combination hdiag2
  have hv : v = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hv2).resolve_left hTwo)
  have hu : u = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hu2).resolve_left hTwo)
  intro i j
  have hij := congrFun (congrFun hL i) j
  rw [hu, hv] at hij
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    simpa [lucasMatrix] using hij

/-- **Lucas's `3 × 3` Bimagic Square Impossibility Barrier (`1876/1891`)**: Over every
`2`-torsion-free integral domain `R`, no `3 × 3` bimagic square exists — even without requiring
the squared entries to be pairwise distinct. -/
theorem no_three_by_three_bimagic_square {R : Type*} [CommRing R] [NoZeroDivisors R]
    (hTwo : (2 : R) ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) R) (firstSum secondSum : R) :
    ¬ IsBimagicSquare X firstSum secondSum := by
  rintro ⟨⟨hX, hdist⟩, hSq⟩
  have hconst := constant_of_three_by_three_bimagic_sums hTwo X firstSum secondSum hX hSq
  have hpair : ((0 : Fin 3), (0 : Fin 3)) = (1, 1) :=
    hdist ((hconst 0 0).trans (hconst 1 1).symm)
  exact absurd (congrArg Prod.fst hpair) (by decide)

end TruthMines.MagicSquareOfSquares

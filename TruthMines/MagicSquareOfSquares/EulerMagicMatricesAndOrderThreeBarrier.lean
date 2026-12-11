import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TruthMines.MagicSquareOfSquares.LucasParametrizationAndBimagicBarrier

/-!
# Euler Magic Matrices, Complete Order-Three Impossibility, Mirror Givens Rotations, and Orders Four and Five

An **Euler magic matrix** of order `n` over a commutative ring `R` with nonzero scale `γ ∈ R` is a
matrix `M ∈ R^{n × n}` satisfying `M * Mᵀ = γ • I_n` together with equal squared diagonal sums
`∑_i M_{i,i}² = γ` and `∑_i M_{i, rev i}² = γ`; it is **proper** if the `n²` squared entries
`M_{i,j}²` are pairwise distinct (Euler 1770; Müller, *Acta Arithmetica* 222 (2026), 71–82;
Kominers, `arXiv:2607.19416`, July 2026; Mehat, `arXiv:2608.15318`, August 2026).

This module establishes:
1. **All-Order Adjugate Symmetry and Transfer (`transpose_mul_eq_of_mul_transpose`,
   `isSemiMagicWithDiagonals_hadamardSquare_of_isEulerMagicMatrix`,
   `isMagicSquareOfSquares_of_isProperEulerMagicMatrix`)**: Over *every* integral domain `R` and
   every `n : ℕ`, `M * Mᵀ = γ • I_n` (`γ ≠ 0`) forces `M.det² = γⁿ ≠ 0` and `Mᵀ * M = γ • I_n`,
   so every proper Euler magic matrix of order `n` unconditionally produces an `n × n` magic square
   of `n²` pairwise distinct squares.
2. **Müller's Complete Order-Three Euler Magic Matrix Impossibility Barrier
   (`order_three_euler_magic_det_identity`, `isSquare_three_of_euler_magic_matrix_order_three`,
   `no_euler_magic_matrix_order_three_rat`, `no_euler_magic_matrix_order_three_int`)**: Over every
   integral domain `R`, any order-`3` Euler magic matrix (even *improper*, without requiring
   distinct entries) satisfies `γ = 3 * (M 1 1)²` and `(M.det)² = 3 * (3 * (M 1 1)³)²` with
   `M 1 1 ≠ 0`. Hence over any field `K`, existence of an order-`3` Euler magic matrix implies
   `IsSquare (3 : K)`. In particular, **no Euler magic matrix of order `3` exists over `ℚ` or `ℤ`**,
   completely closing Euler's orthogonal-matrix route to the `3 × 3` magic square of squares.
3. **Division-Free Mirror-Pair Givens Rotation Invariance (`leftScaledMirrorGivens`,
   `rightScaledMirrorGivens`, `leftScaledMirrorGivens_diag_add_antiDiag`,
   `twoSidedScaledMirrorGivens_isEulerMagicMatrix_iff`)**: Formalizes Theorem 3.1 and Corollary 3.2
   of Kominers (`arXiv:2607.19416`, July 2026) uniformly over *every* commutative ring `R` and
   every `n : ℕ`, proving that any scaled planar Givens rotation (`c² + s² = d²`) on a mirror pair
   `{a, Fin.rev a}` (`a ≠ Fin.rev a`) scales both `M * Mᵀ` and the combined diagonal functional
   `D(M) + A(M)` by `d²`, collapsing the two diagonal constraints to `D(N) = A(N)`.
4. **Constructive Order-Four (Euler 1770) and Order-Five (Müller 2026 Seed & Kominers July 2026
   Proper Matrix) Certifications**:
   - `eulerOrderFourProperMatrix` (`γ = 8515`): `16` pairwise distinct positive integer squares.
   - `mullerOrderFiveSeedMatrix` (`γ = 143² = 20449`): `24`-value order-`5` Euler magic seed.
   - `kominersOrderFiveProperMatrix` (`γ = 26364190140431² = 695070521760799151500865761`,
     entrywise coprime): machine-checked pure-kernel verification of Kominers's July 2026 proper
     Euler magic matrix of order `5` (`arXiv:2607.19416`, Theorem 4.1), obtained from
     `mullerOrderFiveSeedMatrix` via two-sided mirror Givens rotations at `(755, 547)` and
     `(671, 631)`, yielding an explicit `5 × 5` magic square of `25` distinct positive squares.
5. **Kronecker Product Closure (`isEulerMagicMatrix_kronecker`)**: Over every integral domain `R`,
   the Kronecker product of Euler magic matrices of orders `m` and `n` is an Euler magic matrix of
   order `m * n`.
-/

set_option autoImplicit false

namespace TruthMines.MagicSquareOfSquares

open scoped BigOperators Matrix Kronecker

/-! ## Definitions and All-Order Adjugate Transfer -/

/-- An `n × n` matrix `M` over `R` is an **Euler magic matrix** with scale `γ` if `γ ≠ 0`,
`M * Mᵀ = γ • I_n`, and the squared entries along both main diagonals sum to `γ`. -/
structure IsEulerMagicMatrix {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (γ : R) : Prop where
  scale_ne_zero : γ ≠ 0
  mul_transpose_eq : M * M.transpose = γ • (1 : Matrix (Fin n) (Fin n) R)
  mainDiag_sq_eq : mainDiagSum (hadamardSquare M) = γ
  antiDiag_sq_eq : antiDiagSum (hadamardSquare M) = γ

/-- A **proper** Euler magic matrix has `n²` pairwise distinct squared entries `M_{i,j}²`. -/
def IsProperEulerMagicMatrix {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (γ : R) : Prop :=
  IsEulerMagicMatrix M γ ∧ HasPairwiseDistinctEntries (hadamardSquare M)

/-- For every `n × n` matrix `M` over a commutative ring `R`, `M * Mᵀ = γ • I_n` implies
`(M.det)² = γⁿ`. -/
theorem det_sq_eq_scale_pow_of_mul_transpose {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (γ : R)
    (h : M * M.transpose = γ • (1 : Matrix (Fin n) (Fin n) R)) :
    M.det ^ 2 = γ ^ n := by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one, ← sq] at hdet
  exact hdet

/-- Over *every* integral domain `R`, right-scaled orthogonality `M * Mᵀ = γ • I_n` with `γ ≠ 0`
implies left-scaled orthogonality `Mᵀ * M = γ • I_n` via the adjugate identity
`adjugate M * M = M.det • I_n`. -/
theorem transpose_mul_eq_of_mul_transpose {n : ℕ} {R : Type*} [CommRing R] [NoZeroDivisors R]
    (M : Matrix (Fin n) (Fin n) R) (γ : R) (hγ : γ ≠ 0)
    (h : M * M.transpose = γ • (1 : Matrix (Fin n) (Fin n) R)) :
    M.transpose * M = γ • (1 : Matrix (Fin n) (Fin n) R) := by
  have hdet_sq : M.det ^ 2 = γ ^ n := det_sq_eq_scale_pow_of_mul_transpose M γ h
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    apply pow_ne_zero n hγ
    rw [← hdet_sq, h0, zero_pow (by decide : 2 ≠ 0)]
  have hSandwich :
      M.adjugate * (M * M.transpose) * M =
        M.adjugate * (γ • (1 : Matrix (Fin n) (Fin n) R)) * M := by
    rw [h]
  have hLeft :
      M.adjugate * (M * M.transpose) * M = M.det • (M.transpose * M) := by
    calc M.adjugate * (M * M.transpose) * M
      _ = (M.adjugate * M) * (M.transpose * M) := by simp [Matrix.mul_assoc]
      _ = (M.det • (1 : Matrix (Fin n) (Fin n) R)) * (M.transpose * M) := by
          rw [Matrix.adjugate_mul]
      _ = M.det • (M.transpose * M) := by simp
  have hRight :
      M.adjugate * (γ • (1 : Matrix (Fin n) (Fin n) R)) * M =
        M.det • (γ • (1 : Matrix (Fin n) (Fin n) R)) := by
    calc M.adjugate * (γ • (1 : Matrix (Fin n) (Fin n) R)) * M
      _ = γ • (M.adjugate * M) := by simp
      _ = γ • (M.det • (1 : Matrix (Fin n) (Fin n) R)) := by rw [Matrix.adjugate_mul]
      _ = M.det • (γ • (1 : Matrix (Fin n) (Fin n) R)) := smul_comm γ M.det _
  rw [hLeft, hRight] at hSandwich
  ext i j
  have hij := congrFun (congrFun hSandwich i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hdet_ne hij

/-- Every Euler magic matrix of order `n` over an integral domain `R` has entrywise square
`hadamardSquare M` semi-magic with diagonals of magic sum `γ`. -/
theorem isSemiMagicWithDiagonals_hadamardSquare_of_isEulerMagicMatrix
    {n : ℕ} {R : Type*} [CommRing R] [NoZeroDivisors R]
    (M : Matrix (Fin n) (Fin n) R) (γ : R) (hM : IsEulerMagicMatrix M γ) :
    IsSemiMagicWithDiagonals (hadamardSquare M) γ := by
  have hMT : M.transpose * M = γ • (1 : Matrix (Fin n) (Fin n) R) :=
    transpose_mul_eq_of_mul_transpose M γ hM.scale_ne_zero hM.mul_transpose_eq
  refine ⟨?_, ?_, hM.mainDiag_sq_eq, hM.antiDiag_sq_eq⟩
  · intro i
    have hii := congrFun (congrFun hM.mul_transpose_eq i) i
    simpa [rowSum, hadamardSquare, Matrix.mul_apply, sq] using hii
  · intro j
    have hjj := congrFun (congrFun hMT j) j
    simpa [colSum, hadamardSquare, Matrix.mul_apply, sq] using hjj

/-- **Euler's Orthogonal-to-Magic Transfer Theorem**: Every proper Euler magic matrix of order `n`
over an integral domain `R` produces an `n × n` magic square of `n²` pairwise distinct squares with
magic sum `γ`. -/
theorem isMagicSquareOfSquares_of_isProperEulerMagicMatrix
    {n : ℕ} {R : Type*} [CommRing R] [NoZeroDivisors R]
    (M : Matrix (Fin n) (Fin n) R) (γ : R) (hM : IsProperEulerMagicMatrix M γ) :
    IsMagicSquareOfSquares M γ :=
  ⟨isSemiMagicWithDiagonals_hadamardSquare_of_isEulerMagicMatrix M γ hM.1, hM.2⟩

/-- No proper Euler magic matrix of order `2` exists over any integral domain `R`. -/
theorem no_proper_euler_magic_matrix_order_two {R : Type*} [CommRing R] [NoZeroDivisors R]
    (M : Matrix (Fin 2) (Fin 2) R) (γ : R) : ¬ IsProperEulerMagicMatrix M γ := by
  intro hM
  exact no_two_by_two_magic_square_of_squares M γ
    (isMagicSquareOfSquares_of_isProperEulerMagicMatrix M γ hM)

/-! ## Müller's Complete Order-Three Euler Magic Matrix Impossibility Barrier -/

/-- **Universal Order-Three Euler Magic Determinant Identity**: Over *every* integral domain `R`,
any order-`3` Euler magic matrix `M` with scale `γ` (not even requiring distinct entries!) forces
`γ = 3 * (M 1 1)²`, `M 1 1 ≠ 0`, `(3 : R) ≠ 0`, and `(M.det)² = 3 * (3 * (M 1 1)³)²`. -/
theorem order_three_euler_magic_det_identity {R : Type*} [CommRing R] [NoZeroDivisors R]
    (M : Matrix (Fin 3) (Fin 3) R) (γ : R) (hM : IsEulerMagicMatrix M γ) :
    γ = 3 * (M 1 1) ^ 2 ∧ M 1 1 ≠ 0 ∧ (3 : R) ≠ 0 ∧
      M.det ^ 2 = 3 * (3 * (M 1 1) ^ 3) ^ 2 := by
  have hsemi := isSemiMagicWithDiagonals_hadamardSquare_of_isEulerMagicMatrix M γ hM
  have hγ : γ = 3 * (M 1 1) ^ 2 :=
    three_by_three_magic_sum_eq_three_mul_center (hadamardSquare M) γ hsemi
  have hcenter : M 1 1 ≠ 0 := by
    intro h0
    apply hM.scale_ne_zero
    rw [hγ, h0]
    ring
  have hthree : (3 : R) ≠ 0 := by
    intro h0
    apply hM.scale_ne_zero
    rw [hγ, h0, zero_mul]
  have hdet : M.det ^ 2 = γ ^ 3 := det_sq_eq_scale_pow_of_mul_transpose M γ hM.mul_transpose_eq
  refine ⟨hγ, hcenter, hthree, ?_⟩
  rw [hdet, hγ]
  ring

/-- Over *every* field `K`, existence of an order-`3` Euler magic matrix over `K` forces `3` to be
a square in `K`. -/
theorem isSquare_three_of_euler_magic_matrix_order_three {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (γ : K) (hM : IsEulerMagicMatrix M γ) :
    IsSquare (3 : K) := by
  rcases order_three_euler_magic_det_identity M γ hM with ⟨_, hcenter, hthree, hdet⟩
  have hdenom : 3 * (M 1 1) ^ 3 ≠ 0 := mul_ne_zero hthree (pow_ne_zero 3 hcenter)
  refine ⟨M.det / (3 * (M 1 1) ^ 3), ?_⟩
  rw [← sq]
  symm
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hdenom)]
  exact hdet

/-- `3` is not a square in `ℚ`. -/
theorem not_isSquare_three_rat : ¬ IsSquare (3 : ℚ) := by
  rintro ⟨q, hq⟩
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hrat : ((q.num : ℚ)) ^ 2 = 3 * ((q.den : ℚ)) ^ 2 := by
    have hsq : q ^ 2 = 3 := by rw [sq, ← hq]
    rw [hq_eq, div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at hsq
    exact hsq
  have hint : q.num ^ 2 = 3 * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hrat
  rcases int_sq_eq_three_mul_sq_imp_zero hint with ⟨_, hden0⟩
  exact q.den_nz (Int.ofNat_eq_zero.mp hden0)

/-- **Müller's Complete Order-Three Euler Magic Matrix Impossibility Theorem over `ℚ`
(`Acta Arithmetica` 222 (2026), Theorem 1.2)**: No `3 × 3` Euler magic matrix exists over `ℚ`
(neither proper nor improper). -/
theorem no_euler_magic_matrix_order_three_rat
    (M : Matrix (Fin 3) (Fin 3) ℚ) (γ : ℚ) : ¬ IsEulerMagicMatrix M γ :=
  fun hM => not_isSquare_three_rat (isSquare_three_of_euler_magic_matrix_order_three M γ hM)

/-- **Müller's Complete Order-Three Euler Magic Matrix Impossibility Theorem over `ℤ`**: No `3 × 3`
Euler magic matrix exists over `ℤ` (neither proper nor improper), ruling out Euler's
orthogonal-matrix method completely for `3 × 3` magic squares of squares. -/
theorem no_euler_magic_matrix_order_three_int
    (M : Matrix (Fin 3) (Fin 3) ℤ) (γ : ℤ) : ¬ IsEulerMagicMatrix M γ := by
  intro hM
  let MQ : Matrix (Fin 3) (Fin 3) ℚ := M.map (Int.cast : ℤ → ℚ)
  refine no_euler_magic_matrix_order_three_rat MQ (γ : ℚ) ⟨?_, ?_, ?_, ?_⟩
  · exact Int.cast_ne_zero.mpr hM.scale_ne_zero
  · ext i j
    have hij := congrFun (congrFun hM.mul_transpose_eq i) j
    simp only [MQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
    by_cases heq : i = j
    · subst heq
      simp only [ ↓reduceIte, mul_one] at hij ⊢
      exact_mod_cast hij
    · simp only [heq, ↓reduceIte, mul_zero] at hij ⊢
      exact_mod_cast hij
  · have h := hM.mainDiag_sq_eq
    simpa [MQ, mainDiagSum, hadamardSquare, Fin.sum_univ_three] using
      congrArg (Int.cast : ℤ → ℚ) h
  · have h := hM.antiDiag_sq_eq
    simpa [MQ, antiDiagSum, hadamardSquare, Fin.sum_univ_three, fin_three_rev_zero,
      fin_three_rev_one, fin_three_rev_two] using congrArg (Int.cast : ℤ → ℚ) h

/-! ## Division-Free Mirror-Pair Givens Rotation Invariance (Kominers, `arXiv:2607.19416`, §3) -/

/-- Left action of a scaled planar Givens rotation (`c² + s² = d²`) supported on a mirror pair
`{a, Fin.rev a}`: mixes rows `a` and `Fin.rev a` by `(c, -s; s, c)` and scales all other rows by
`d` (recovering exact orthogonal Givens rotations when `d = 1`, and clearing denominators over `ℤ`
when `d = m² + n², c = n² - m², s = 2 m n`). -/
def leftScaledMirrorGivens {n : ℕ} {R : Type*} [CommRing R]
    (d c s : R) (a : Fin n) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if i = a then c * M a j - s * M (Fin.rev a) j
    else if i = Fin.rev a then s * M a j + c * M (Fin.rev a) j
    else d * M i j

/-- Right action `(leftScaledMirrorGivens d c s a Mᵀ)ᵀ`, corresponding to `M * G(t)` in Kominers
(`arXiv:2607.19416`, Section 3). -/
def rightScaledMirrorGivens {n : ℕ} {R : Type*} [CommRing R]
    (d c s : R) (a : Fin n) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (leftScaledMirrorGivens d c (-s) a M.transpose).transpose

private lemma sum_linear_comb_dot {n : ℕ} {R : Type*} [CommRing R]
    (aOne bOne aTwo bTwo : R) (uOne vOne uTwo vTwo : Fin n → R) :
    (∑ k : Fin n, (aOne * uOne k + bOne * vOne k) * (aTwo * uTwo k + bTwo * vTwo k)) =
      aOne * aTwo * (∑ k : Fin n, uOne k * uTwo k) +
        aOne * bTwo * (∑ k : Fin n, uOne k * vTwo k) +
        bOne * aTwo * (∑ k : Fin n, vOne k * uTwo k) +
        bOne * bTwo * (∑ k : Fin n, vOne k * vTwo k) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Left multiplication by `leftScaledMirrorGivens d c s a` (`c² + s² = d²`, `a ≠ Fin.rev a`)
preserves row orthogonality `M * Mᵀ = γ • I_n`, scaling `γ` to `d² * γ`. -/
theorem leftScaledMirrorGivens_mul_transpose {n : ℕ} {R : Type*} [CommRing R]
    (d c s : R) (hcs : c ^ 2 + s ^ 2 = d ^ 2)
    (a : Fin n) (ha : a ≠ Fin.rev a)
    (M : Matrix (Fin n) (Fin n) R) (γ : R)
    (hM : M * M.transpose = γ • (1 : Matrix (Fin n) (Fin n) R)) :
    let N := leftScaledMirrorGivens d c s a M
    N * N.transpose = (d ^ 2 * γ) • (1 : Matrix (Fin n) (Fin n) R) := by
  dsimp only
  have hdot : ∀ u v : Fin n,
      (∑ k : Fin n, M u k * M v k) = if u = v then γ else 0 := by
    intro u v
    have huv := congrFun (congrFun hM u) v
    simpa [Matrix.mul_apply, Matrix.one_apply] using huv
  have ha_symm : Fin.rev a ≠ a := ha.symm
  have h_aa : (∑ k : Fin n, M a k * M a k) = γ := by
    simpa using hdot a a
  have h_rr : (∑ k : Fin n, M (Fin.rev a) k * M (Fin.rev a) k) = γ := by
    simpa using hdot (Fin.rev a) (Fin.rev a)
  have h_ar : (∑ k : Fin n, M a k * M (Fin.rev a) k) = 0 := by
    simpa [ha] using hdot a (Fin.rev a)
  have h_ra : (∑ k : Fin n, M (Fin.rev a) k * M a k) = 0 := by
    simpa [ha_symm] using hdot (Fin.rev a) a
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hia : i = a
  · subst hia
    by_cases hja : j = i
    · subst hja
      simp only [leftScaledMirrorGivens, ↓reduceIte]
      have hexpand := sum_linear_comb_dot c (-s) c (-s) (M j) (M (Fin.rev j)) (M j) (M (Fin.rev j))
      simp only [sub_eq_add_neg, neg_mul] at hexpand ⊢
      rw [hexpand, h_aa, h_rr, h_ar, h_ra]
      linear_combination γ * hcs
    · by_cases hjr : j = Fin.rev i
      · subst hjr
        simp only [leftScaledMirrorGivens, ha, ha_symm, ↓reduceIte]
        have hexpand := sum_linear_comb_dot c (-s) s c (M i) (M (Fin.rev i)) (M i) (M (Fin.rev i))
        simp only [sub_eq_add_neg, neg_mul] at hexpand ⊢
        rw [hexpand, h_aa, h_rr, h_ar, h_ra]
        ring
      · simp only [leftScaledMirrorGivens, hja, Ne.symm hja, hjr, ↓reduceIte]
        have h_ij : (∑ k : Fin n, M i k * M j k) = 0 := by
          simpa [Ne.symm hja] using hdot i j
        have h_rj : (∑ k : Fin n, M (Fin.rev i) k * M j k) = 0 := by
          simpa [Ne.symm hjr] using hdot (Fin.rev i) j
        have hexpand := sum_linear_comb_dot c (-s) d 0 (M i) (M (Fin.rev i)) (M j) (M j)
        simp only [sub_eq_add_neg, neg_mul, zero_mul, add_zero, mul_zero] at hexpand ⊢
        rw [hexpand, h_ij, h_rj]
        ring
  · by_cases hir : i = Fin.rev a
    · subst hir
      by_cases hja : j = a
      · subst hja
        simp only [leftScaledMirrorGivens, ha_symm, ↓reduceIte]
        have hexpand := sum_linear_comb_dot s c c (-s) (M j) (M (Fin.rev j)) (M j) (M (Fin.rev j))
        simp only [sub_eq_add_neg, neg_mul] at hexpand ⊢
        rw [hexpand, h_aa, h_rr, h_ar, h_ra]
        ring
      · by_cases hjr : j = Fin.rev a
        · subst hjr
          simp only [leftScaledMirrorGivens, ha_symm, ↓reduceIte]
          have hexpand := sum_linear_comb_dot s c s c (M a) (M (Fin.rev a)) (M a) (M (Fin.rev a))
          rw [hexpand, h_aa, h_rr, h_ar, h_ra]
          linear_combination γ * hcs
        · simp only [leftScaledMirrorGivens, ha_symm, hja, hjr, Ne.symm hjr, ↓reduceIte]
          have h_aj : (∑ k : Fin n, M a k * M j k) = 0 := by
            simpa [Ne.symm hja] using hdot a j
          have h_rj : (∑ k : Fin n, M (Fin.rev a) k * M j k) = 0 := by
            simpa [Ne.symm hjr] using hdot (Fin.rev a) j
          have hexpand := sum_linear_comb_dot s c d 0 (M a) (M (Fin.rev a)) (M j) (M j)
          simp only [zero_mul, add_zero, mul_zero] at hexpand ⊢
          rw [hexpand, h_aj, h_rj]
          ring
    · by_cases hja : j = a
      · subst hja
        simp only [leftScaledMirrorGivens, hia, hir, ↓reduceIte]
        have h_ia : (∑ k : Fin n, M i k * M j k) = 0 := by
          simpa [hia] using hdot i j
        have h_ir : (∑ k : Fin n, M i k * M (Fin.rev j) k) = 0 := by
          simpa [hir] using hdot i (Fin.rev j)
        have hexpand := sum_linear_comb_dot d 0 c (-s) (M i) (M i) (M j) (M (Fin.rev j))
        simp only [sub_eq_add_neg, neg_mul, zero_mul, add_zero] at hexpand ⊢
        rw [hexpand, h_ia, h_ir]
        ring
      · by_cases hjr : j = Fin.rev a
        · subst hjr
          simp only [leftScaledMirrorGivens, hia, hir, ha_symm, ↓reduceIte]
          have h_ia : (∑ k : Fin n, M i k * M a k) = 0 := by
            simpa [hia] using hdot i a
          have h_ir : (∑ k : Fin n, M i k * M (Fin.rev a) k) = 0 := by
            simpa [hir] using hdot i (Fin.rev a)
          have hexpand := sum_linear_comb_dot d 0 s c (M i) (M i) (M a) (M (Fin.rev a))
          simp only [zero_mul, add_zero] at hexpand ⊢
          rw [hexpand, h_ia, h_ir]
          ring
        · simp only [leftScaledMirrorGivens, hia, hir, hja, hjr, ↓reduceIte]
          have hexpand :
              (∑ k : Fin n, (d * M i k) * (d * M j k)) =
                d ^ 2 * (∑ k : Fin n, M i k * M j k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => by ring)
          rw [hexpand, hdot i j]
          by_cases hij : i = j
          · simp [hij]
          · simp [hij]

/-- **Kominers's Mirror-Pair Givens Rotation Invariance Theorem (`arXiv:2607.19416`, Theorem 3.1)**:
For *every* `n × n` matrix `M` over *any* commutative ring `R` and any mirror pair `{a, Fin.rev a}`
(`a ≠ Fin.rev a`) with `c² + s² = d²`, left-multiplying by `leftScaledMirrorGivens d c s a`
homogeneously scales the combined diagonal functional `D + A` by `d²` (and preserves `D + A`
identically when `d = 1`, i.e., `c² + s² = 1`). -/
theorem leftScaledMirrorGivens_diag_add_antiDiag {n : ℕ} {R : Type*} [CommRing R]
    (d c s : R) (hcs : c ^ 2 + s ^ 2 = d ^ 2)
    (a : Fin n) (ha : a ≠ Fin.rev a) (M : Matrix (Fin n) (Fin n) R) :
    let N := leftScaledMirrorGivens d c s a M
    mainDiagSum (hadamardSquare N) + antiDiagSum (hadamardSquare N) =
      d ^ 2 * (mainDiagSum (hadamardSquare M) + antiDiagSum (hadamardSquare M)) := by
  intro N
  dsimp [mainDiagSum, antiDiagSum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  let fN : Fin n → R := fun i => (N i i) ^ 2 + (N i (Fin.rev i)) ^ 2
  let fM : Fin n → R := fun i => (M i i) ^ 2 + (M i (Fin.rev i)) ^ 2
  change (∑ i : Fin n, fN i) = d ^ 2 * (∑ i : Fin n, fM i)
  have ha_in : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
  have hr_in : Fin.rev a ∈ (Finset.univ : Finset (Fin n)).erase a :=
    Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ fN ha_in,
    ← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase a) fN hr_in,
    ← Finset.add_sum_erase Finset.univ fM ha_in,
    ← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase a) fM hr_in]
  have hrest :
      (∑ i ∈ ((Finset.univ : Finset (Fin n)).erase a).erase (Fin.rev a), fN i) =
        d ^ 2 * (∑ i ∈ ((Finset.univ : Finset (Fin n)).erase a).erase (Fin.rev a), fM i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hir : i ≠ Fin.rev a := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    dsimp [fN, fM, N, leftScaledMirrorGivens]
    simp only [hia, hir, ↓reduceIte]
    ring
  have hpair : fN a + fN (Fin.rev a) = d ^ 2 * (fM a + fM (Fin.rev a)) := by
    dsimp [fN, fM, N, leftScaledMirrorGivens]
    simp only [ha.symm, ↓reduceIte, Fin.rev_rev]
    linear_combination ((M a a) ^ 2 + (M (Fin.rev a) a) ^ 2 +
      (M a (Fin.rev a)) ^ 2 + (M (Fin.rev a) (Fin.rev a)) ^ 2) * hcs
  rw [hrest]
  linear_combination hpair

/-- Transpose preserves `mainDiagSum (hadamardSquare M)` and `antiDiagSum (hadamardSquare M)`. -/
lemma mainDiagSum_hadamardSquare_transpose {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    mainDiagSum (hadamardSquare M.transpose) = mainDiagSum (hadamardSquare M) := rfl

lemma antiDiagSum_hadamardSquare_transpose {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    antiDiagSum (hadamardSquare M.transpose) = antiDiagSum (hadamardSquare M) := by
  dsimp [antiDiagSum, hadamardSquare, Matrix.transpose]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Fin.revPerm_apply, Fin.rev_rev]

/-- Right mirror-pair Givens rotation preserves `N * Nᵀ` and `D(N) + A(N)` over every integral
domain `R`. -/
theorem rightScaledMirrorGivens_mul_transpose_and_diag {n : ℕ} {R : Type*}
    [CommRing R] [NoZeroDivisors R]
    (d c s : R) (hd : d ≠ 0) (hcs : c ^ 2 + s ^ 2 = d ^ 2)
    (a : Fin n) (ha : a ≠ Fin.rev a)
    (M : Matrix (Fin n) (Fin n) R) (γ : R) (hγ : γ ≠ 0)
    (hM : M * M.transpose = γ • (1 : Matrix (Fin n) (Fin n) R)) :
    let N := rightScaledMirrorGivens d c s a M
    N * N.transpose = (d ^ 2 * γ) • (1 : Matrix (Fin n) (Fin n) R) ∧
      mainDiagSum (hadamardSquare N) + antiDiagSum (hadamardSquare N) =
        d ^ 2 * (mainDiagSum (hadamardSquare M) + antiDiagSum (hadamardSquare M)) := by
  intro N
  have hMT : M.transpose * M = γ • (1 : Matrix (Fin n) (Fin n) R) :=
    transpose_mul_eq_of_mul_transpose M γ hγ hM
  have hcs_neg : c ^ 2 + (-s) ^ 2 = d ^ 2 := by simpa using hcs
  let L := leftScaledMirrorGivens d c (-s) a M.transpose
  have hL_ortho : L * L.transpose = (d ^ 2 * γ) • (1 : Matrix (Fin n) (Fin n) R) :=
    leftScaledMirrorGivens_mul_transpose d c (-s) hcs_neg a ha M.transpose γ (by simpa using hMT)
  have hd2_γ : d ^ 2 * γ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd) hγ
  have hLT_ortho : L.transpose * L = (d ^ 2 * γ) • (1 : Matrix (Fin n) (Fin n) R) :=
    transpose_mul_eq_of_mul_transpose L (d ^ 2 * γ) hd2_γ hL_ortho
  have hN_eq : N = L.transpose := rfl
  constructor
  · simpa [hN_eq] using hLT_ortho
  · rw [hN_eq, mainDiagSum_hadamardSquare_transpose, antiDiagSum_hadamardSquare_transpose]
    rw [leftScaledMirrorGivens_diag_add_antiDiag d c (-s) hcs_neg a ha M.transpose,
      mainDiagSum_hadamardSquare_transpose, antiDiagSum_hadamardSquare_transpose]

/-- **Single-Equation Reduction Corollary (`arXiv:2607.19416`, Corollary 3.2)**: Applying left and
right scaled mirror-pair Givens rotations to an Euler magic seed `(M, γ)` over any `2`-torsion-free
integral domain produces an Euler magic matrix with scale `(d₁ * d₂)² * γ` **if and only if** the
single scalar equation `mainDiagSum (hadamardSquare N) = (d₁ * d₂)² * γ` holds! -/
theorem twoSidedScaledMirrorGivens_isEulerMagicMatrix_iff {n : ℕ} {R : Type*}
    [CommRing R] [NoZeroDivisors R]
    (dOne cOne sOne dTwo cTwo sTwo : R)
    (hdOne : dOne ≠ 0) (hdTwo : dTwo ≠ 0)
    (hcsOne : cOne ^ 2 + sOne ^ 2 = dOne ^ 2)
    (hcsTwo : cTwo ^ 2 + sTwo ^ 2 = dTwo ^ 2)
    (aOne aTwo : Fin n) (haOne : aOne ≠ Fin.rev aOne) (haTwo : aTwo ≠ Fin.rev aTwo)
    (M : Matrix (Fin n) (Fin n) R) (γ : R) (hM : IsEulerMagicMatrix M γ) :
    let N := rightScaledMirrorGivens dTwo cTwo sTwo aTwo
      (leftScaledMirrorGivens dOne cOne sOne aOne M)
    let γNew := (dOne * dTwo) ^ 2 * γ
    IsEulerMagicMatrix N γNew ↔ mainDiagSum (hadamardSquare N) = γNew := by
  intro N γNew
  constructor
  · exact fun hN => hN.mainDiag_sq_eq
  · intro hDiag
    let M₁ := leftScaledMirrorGivens dOne cOne sOne aOne M
    have hM₁_ortho : M₁ * M₁.transpose = (dOne ^ 2 * γ) • (1 : Matrix (Fin n) (Fin n) R) :=
      leftScaledMirrorGivens_mul_transpose dOne cOne sOne hcsOne aOne haOne M γ hM.mul_transpose_eq
    have hM₁_sum :
        mainDiagSum (hadamardSquare M₁) + antiDiagSum (hadamardSquare M₁) = 2 * (dOne ^ 2 * γ) := by
      rw [leftScaledMirrorGivens_diag_add_antiDiag dOne cOne sOne hcsOne aOne haOne M,
        hM.mainDiag_sq_eq, hM.antiDiag_sq_eq]
      ring
    have hγ₁ : dOne ^ 2 * γ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hdOne) hM.scale_ne_zero
    rcases rightScaledMirrorGivens_mul_transpose_and_diag dTwo cTwo sTwo hdTwo hcsTwo
      aTwo haTwo M₁ (dOne ^ 2 * γ) hγ₁ hM₁_ortho with ⟨hN_ortho, hN_sum⟩
    have hScaleEq : dTwo ^ 2 * (dOne ^ 2 * γ) = γNew := by
      dsimp [γNew]; ring
    rw [hScaleEq] at hN_ortho
    rw [hM₁_sum] at hN_sum
    have hAnti : antiDiagSum (hadamardSquare N) = γNew := by
      dsimp [γNew] at hDiag ⊢
      linear_combination hN_sum - hDiag
    refine ⟨?_, hN_ortho, hDiag, hAnti⟩
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hdOne hdTwo)) hM.scale_ne_zero

/-! ## Constructive Order-Four (Euler 1770) and Order-Five (Kominers July 2026) Certifications -/

/-- **Euler's Proper Order-Four Euler Magic Matrix (`1770`)**, with scale `γ = 8515`, producing
Euler's classical `4 × 4` magic square of `16` distinct positive integer squares. -/
def eulerOrderFourProperMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![68, 29, 41, 37],
    ![17, 31, -79, 32],
    ![59, -28, -23, -61],
    ![11, -77, -8, 49]]

theorem isProperEulerMagicMatrix_eulerOrderFour :
    IsProperEulerMagicMatrix eulerOrderFourProperMatrix 8515 := by
  refine ⟨⟨by decide, ?_, by decide, by decide⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro p q hEq
    rcases p with ⟨i, j⟩
    rcases q with ⟨k, l⟩
    revert hEq
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide

/-- Explicit `4 × 4` magic square of `16` distinct positive integer squares certified via Euler's
proper order-`4` Euler magic matrix (`γ = 8515`). -/
theorem exists_four_by_four_magic_square_of_squares :
    ∃ (X : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
      IsMagicSquareOfSquares X s ∧ ∀ i j : Fin 4, 0 < (X i j) ^ 2 := by
  refine ⟨eulerOrderFourProperMatrix, 8515,
    isMagicSquareOfSquares_of_isProperEulerMagicMatrix _ _ isProperEulerMagicMatrix_eulerOrderFour,
    ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Müller's Order-Five Euler Magic Seed (`Acta Arithmetica` 222 (2026), §4)**, with scale
`γ₀ = 143² = 20449` and `24` distinct squared entries (coinciding only at `(2, 1)` and `(4, 2)`
with value `20² = 400`). -/
def mullerOrderFiveSeedMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-106, -32, -8, -75, -50],
    ![-4, -38, -120, 58, -35],
    ![24, 20, -73, -88, 80],
    ![61, 66, -16, -46, -100],
    ![70, -115, 20, -40, -18]]

theorem isEulerMagicMatrix_mullerOrderFiveSeed :
    IsEulerMagicMatrix mullerOrderFiveSeedMatrix 20449 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Kominers's Proper Order-Five Euler Magic Matrix (`arXiv:2607.19416`, Theorem 4.1, July 2026)**:
Obtained by applying the denominator-cleared mirror-pair Givens rotations on `{1, 3}` (0-indexed,
i.e. `{2, 4}` 1-indexed) at `x₀ = 755 / 547` (`d₁ = 547² + 755² = 869234 / 2 = 434617`,
`c₁ = -135408`, `s₁ = 412985`) and `y₀ = 671 / 631` (`d₂ = 424201`, `c₂ = -26040`, `s₂ = 423401`)
to `mullerOrderFiveSeedMatrix`. -/
def kominersOrderFiveProperMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-19542686397802, -13439137777515, -1474919728136, 6737359718344, -9218248300850],
    ![-10456746813053, 5294014476286, 9695843480720, 9071853210066, 19529272313780],
    ![4424759184408, -16419868506296, -13458642519241, -2684411900500, 14749197281360],
    ![-4204607349428, 13420420317418, -20103594654072, 9642581583638, -387581848675],
    ![12905547621190, -6059186828480, 3687299320340, 21614683395155, -3318569388306]]

/-- The magic scale `γ₅ = 26364190140431² = 695070521760799151500865761` of Kominers's order-`5`
proper Euler magic matrix. -/
def kominersOrderFiveScale : ℤ := 695070521760799151500865761

private lemma fin_five_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

/-- Exact verification that `kominersOrderFiveProperMatrix` coincides entry-for-entry with the
two-sided mirror-pair Givens rotation of `mullerOrderFiveSeedMatrix`. -/
theorem kominersOrderFiveProperMatrix_eq_mirrorGivens :
    kominersOrderFiveProperMatrix =
      rightScaledMirrorGivens 424201 (-26040) 423401 (1 : Fin 5)
        (leftScaledMirrorGivens 434617 (-135408) 412985 (1 : Fin 5)
          mullerOrderFiveSeedMatrix) := by
  ext i j
  rcases fin_five_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin_five_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp [kominersOrderFiveProperMatrix, rightScaledMirrorGivens, leftScaledMirrorGivens,
      mullerOrderFiveSeedMatrix, Fin.rev]

/-- `kominersOrderFiveProperMatrix` is an Euler magic matrix of order `5` with scale
`kominersOrderFiveScale = 26364190140431²`, deduced via our symbolic mirror-pair Givens reduction
from `mullerOrderFiveSeedMatrix` plus a single 5-term diagonal check. -/
theorem isEulerMagicMatrix_kominersOrderFive :
    IsEulerMagicMatrix kominersOrderFiveProperMatrix kominersOrderFiveScale := by
  have hScale : (434617 * 424201 : ℤ) ^ 2 * 20449 = kominersOrderFiveScale := by decide
  have hIff := twoSidedScaledMirrorGivens_isEulerMagicMatrix_iff
    (434617 : ℤ) (-135408) 412985 424201 (-26040) 423401
    (by decide) (by decide) (by decide) (by decide)
    (1 : Fin 5) (1 : Fin 5) (by decide) (by decide)
    mullerOrderFiveSeedMatrix 20449 isEulerMagicMatrix_mullerOrderFiveSeed
  dsimp only at hIff
  rw [← kominersOrderFiveProperMatrix_eq_mirrorGivens, hScale] at hIff
  apply hIff.mpr
  simp [mainDiagSum, hadamardSquare, Fin.sum_univ_five, kominersOrderFiveProperMatrix,
    kominersOrderFiveScale]

/-- Enumeration of the `25` cells of `Fin 5 × Fin 5` sorted in strictly increasing order of
`|kominersOrderFiveProperMatrix i j|`, enabling `O(24)` pure-kernel verification of all
`300` pairwise distinctness inequalities. -/
private def kominersSortedCells : Fin 25 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (3, 4)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (2, 3)
  | ⟨3, _⟩ => (4, 4)
  | ⟨4, _⟩ => (4, 2)
  | ⟨5, _⟩ => (3, 0)
  | ⟨6, _⟩ => (2, 0)
  | ⟨7, _⟩ => (1, 1)
  | ⟨8, _⟩ => (4, 1)
  | ⟨9, _⟩ => (0, 3)
  | ⟨10, _⟩ => (1, 3)
  | ⟨11, _⟩ => (0, 4)
  | ⟨12, _⟩ => (3, 3)
  | ⟨13, _⟩ => (1, 2)
  | ⟨14, _⟩ => (1, 0)
  | ⟨15, _⟩ => (4, 0)
  | ⟨16, _⟩ => (3, 1)
  | ⟨17, _⟩ => (0, 1)
  | ⟨18, _⟩ => (2, 2)
  | ⟨19, _⟩ => (2, 4)
  | ⟨20, _⟩ => (2, 1)
  | ⟨21, _⟩ => (1, 4)
  | ⟨22, _⟩ => (0, 0)
  | ⟨23, _⟩ => (3, 2)
  | ⟨24, _⟩ => (4, 3)
  | ⟨_ + 25, h⟩ => absurd h (by omega)

private lemma kominersSortedCells_injective : Function.Injective kominersSortedCells := by
  intro a b hEq
  revert hEq
  fin_cases a <;> fin_cases b <;> decide

private lemma kominersSortedCells_surjective : Function.Surjective kominersSortedCells :=
  ((Fintype.bijective_iff_injective_and_card kominersSortedCells).mpr
    ⟨kominersSortedCells_injective, by decide⟩).2

private lemma strictMono_of_fin_lt_succ {n : ℕ} {f : Fin (n + 1) → ℤ}
    (hstep : ∀ k : Fin n, f k.castSucc < f k.succ) : StrictMono f := by
  have hcast (k : Fin n) : k.castSucc = ⟨k.val, by omega⟩ := rfl
  have hsucc (k : Fin n) : k.succ = ⟨k.val + 1, by omega⟩ := rfl
  have hnat : ∀ (d a : ℕ) (ha : a + d + 1 < n + 1),
      f ⟨a, by omega⟩ < f ⟨a + d + 1, ha⟩ := by
    intro d
    induction d with
    | zero =>
      intro a ha
      have h := hstep ⟨a, by omega⟩
      rw [hcast, hsucc] at h
      exact h
    | succ d ih =>
      intro a ha
      have h1 : f ⟨a, by omega⟩ < f ⟨a + d + 1, by omega⟩ := ih a (by omega)
      have h2 : f ⟨a + d + 1, by omega⟩ < f ⟨a + (d + 1) + 1, ha⟩ := by
        have h := hstep ⟨a + d + 1, by omega⟩
        rw [hcast, hsucc] at h
        simpa [Nat.add_assoc] using h
      exact lt_trans h1 h2
  intro a b hab
  have hd : b.val = a.val + (b.val - a.val - 1) + 1 := by omega
  have hb_eq : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := Fin.ext hd
  rw [hb_eq]
  exact hnat (b.val - a.val - 1) a.val (by omega)

private lemma kominersSortedSquares_strictMono :
    StrictMono (fun k : Fin 25 =>
      hadamardSquare kominersOrderFiveProperMatrix
        (kominersSortedCells k).1 (kominersSortedCells k).2) := by
  exact strictMono_of_fin_lt_succ (by decide)

/-- **Kominers's Order-Five Proper Euler Magic Matrix Theorem (`arXiv:2607.19416`, Theorem 4.1,
July 2026)**: `kominersOrderFiveProperMatrix` is a proper Euler magic matrix of order `5` over `ℤ`
with scale `kominersOrderFiveScale = 26364190140431²` and entrywise greatest common divisor `1`. -/
theorem isProperEulerMagicMatrix_kominersOrderFive :
    IsProperEulerMagicMatrix kominersOrderFiveProperMatrix kominersOrderFiveScale ∧
      ∀ d : ℤ, (∀ i j : Fin 5, d ∣ kominersOrderFiveProperMatrix i j) → IsUnit d := by
  refine ⟨⟨isEulerMagicMatrix_kominersOrderFive, ?_⟩, ?_⟩
  · intro p q hEq
    rcases kominersSortedCells_surjective p with ⟨kp, rfl⟩
    rcases kominersSortedCells_surjective q with ⟨kq, rfl⟩
    exact congrArg kominersSortedCells (kominersSortedSquares_strictMono.injective hEq)
  · intro d hd
    have h01 : d ∣ kominersOrderFiveProperMatrix 0 1 := hd 0 1
    have h10 : d ∣ kominersOrderFiveProperMatrix 1 0 := hd 1 0
    have hbezout :
        (2429955972620 : ℤ) * kominersOrderFiveProperMatrix 0 1 +
          (-3123008875817 : ℤ) * kominersOrderFiveProperMatrix 1 0 = 1 := by
      decide
    have hdvd1 : d ∣ 1 := by
      rw [← hbezout]
      exact dvd_add (dvd_mul_of_dvd_right h01 _) (dvd_mul_of_dvd_right h10 _)
    exact isUnit_of_dvd_one hdvd1

/-- Explicit `5 × 5` magic square of `25` distinct positive integer squares certified via
Kominers's proper order-`5` Euler magic matrix (`arXiv:2607.19416`, July 2026). -/
theorem exists_five_by_five_magic_square_of_squares :
    ∃ (X : Matrix (Fin 5) (Fin 5) ℤ) (s : ℤ),
      IsMagicSquareOfSquares X s ∧ ∀ i j : Fin 5, 0 < (X i j) ^ 2 := by
  refine ⟨kominersOrderFiveProperMatrix, kominersOrderFiveScale,
    isMagicSquareOfSquares_of_isProperEulerMagicMatrix _ _
      isProperEulerMagicMatrix_kominersOrderFive.1,
    ?_⟩
  intro i j
  rcases kominersSortedCells_surjective (i, j) with ⟨k, hk⟩
  have h0 : 0 < hadamardSquare kominersOrderFiveProperMatrix
      (kominersSortedCells 0).1 (kominersSortedCells 0).2 := by
    simp [kominersSortedCells, hadamardSquare, kominersOrderFiveProperMatrix]
  have hle : hadamardSquare kominersOrderFiveProperMatrix
      (kominersSortedCells 0).1 (kominersSortedCells 0).2 ≤
      hadamardSquare kominersOrderFiveProperMatrix
        (kominersSortedCells k).1 (kominersSortedCells k).2 :=
    kominersSortedSquares_strictMono.monotone (Fin.zero_le k)
  have hpos := lt_of_lt_of_le h0 hle
  rw [hk] at hpos
  exact hpos

/-! ## Kronecker Product Closure (`arXiv:2607.19416`, §5 / `arXiv:2609.05530`) -/

/-- Explicit block-Kronecker product `(i, j) ↦ A (i / n) (j / n) * B (i % n) (j % n)` on
`Fin (m * n)`, closed under `IsEulerMagicMatrix` with scale `γA * γB`. -/
def blockEulerKronecker {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin (m * n)) R :=
  fun I J =>
    let e := finProdFinEquiv.symm
    A (e I).1 (e J).1 * B (e I).2 (e J).2

/-- Reversing a lexicographic product index `I : Fin (m * n)` reverses both block and inner
coordinates under `finProdFinEquiv`. -/
private lemma finProdFinEquiv_symm_rev {m n : ℕ} (p : Fin m × Fin n) :
    finProdFinEquiv.symm (Fin.rev (finProdFinEquiv p)) = (Fin.rev p.1, Fin.rev p.2) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  rcases p with ⟨a, b⟩
  ext
  change (Fin.rev (finProdFinEquiv (a, b)) : ℕ) = (finProdFinEquiv (Fin.rev a, Fin.rev b) : ℕ)
  have ha1 : (a : ℕ) + 1 ≤ m := a.isLt
  have hb1 : (b : ℕ) + 1 ≤ n := b.isLt
  have hbound : (b : ℕ) + n * (a : ℕ) + 1 ≤ m * n := by nlinarith
  simp only [Fin.val_rev, finProdFinEquiv_apply_val]
  zify [ha1, hb1, hbound]
  ring

/-- **Kronecker Product Closure for Euler Magic Matrices**: Over *every* commutative ring `R`
without zero-divisors, the block Kronecker product of an order-`m` Euler magic matrix `(A, γA)`
and an order-`n` Euler magic matrix `(B, γB)` is an order-`(m * n)` Euler magic matrix with scale
`γA * γB`. -/
theorem isEulerMagicMatrix_blockEulerKronecker {m n : ℕ} {R : Type*}
    [CommRing R] [NoZeroDivisors R]
    (A : Matrix (Fin m) (Fin m) R) (γA : R) (hA : IsEulerMagicMatrix A γA)
    (B : Matrix (Fin n) (Fin n) R) (γB : R) (hB : IsEulerMagicMatrix B γB) :
    IsEulerMagicMatrix (blockEulerKronecker A B) (γA * γB) := by
  refine ⟨mul_ne_zero hA.scale_ne_zero hB.scale_ne_zero, ?_, ?_, ?_⟩
  · ext I J
    simp only [Matrix.mul_apply, Matrix.transpose_apply, blockEulerKronecker, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hsplit :
        (∑ x : Fin m, ∑ y : Fin n,
          A (finProdFinEquiv.symm I).1 x * B (finProdFinEquiv.symm I).2 y *
            (A (finProdFinEquiv.symm J).1 x * B (finProdFinEquiv.symm J).2 y)) =
          (∑ x : Fin m, A (finProdFinEquiv.symm I).1 x * A (finProdFinEquiv.symm J).1 x) *
            (∑ y : Fin n, B (finProdFinEquiv.symm I).2 y * B (finProdFinEquiv.symm J).2 y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hsplit]
    have hAij := congrFun (congrFun hA.mul_transpose_eq (finProdFinEquiv.symm I).1)
      (finProdFinEquiv.symm J).1
    have hBij := congrFun (congrFun hB.mul_transpose_eq (finProdFinEquiv.symm I).2)
      (finProdFinEquiv.symm J).2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hAij hBij
    rw [hAij, hBij]
    by_cases hIJ : I = J
    · subst hIJ
      simp
    · have hpair : finProdFinEquiv.symm I ≠ finProdFinEquiv.symm J :=
        fun h => hIJ (finProdFinEquiv.symm.injective h)
      by_cases h1 : (finProdFinEquiv.symm I).1 = (finProdFinEquiv.symm J).1
      · have h2 : (finProdFinEquiv.symm I).2 ≠ (finProdFinEquiv.symm J).2 :=
          fun h2 => hpair (Prod.ext h1 h2)
        simp only [hIJ, h1, h2, ↓reduceIte, mul_one, mul_zero]
      · simp only [hIJ, h1, ↓reduceIte, mul_zero, zero_mul]
  · dsimp [mainDiagSum, hadamardSquare, blockEulerKronecker]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hsplit :
        (∑ x : Fin m, ∑ y : Fin n, (A x x * B y y) ^ 2) =
          (∑ x : Fin m, (A x x) ^ 2) * (∑ y : Fin n, (B y y) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hsplit]
    exact congrArg₂ (· * ·) hA.mainDiag_sq_eq hB.mainDiag_sq_eq
  · dsimp [antiDiagSum, hadamardSquare, blockEulerKronecker]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Fintype.sum_prod_type]
    have hrev :
        (∑ x : Fin m, ∑ y : Fin n,
          (A (finProdFinEquiv.symm (finProdFinEquiv (x, y))).1
              (finProdFinEquiv.symm (Fin.rev (finProdFinEquiv (x, y)))).1 *
            B (finProdFinEquiv.symm (finProdFinEquiv (x, y))).2
              (finProdFinEquiv.symm (Fin.rev (finProdFinEquiv (x, y)))).2) ^ 2) =
          (∑ x : Fin m, (A x (Fin.rev x)) ^ 2) * (∑ y : Fin n, (B y (Fin.rev y)) ^ 2) := by
      simp_rw [Equiv.symm_apply_apply, finProdFinEquiv_symm_rev]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hrev]
    exact congrArg₂ (· * ·) hA.antiDiag_sq_eq hB.antiDiag_sq_eq

end TruthMines.MagicSquareOfSquares

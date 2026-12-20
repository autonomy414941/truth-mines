import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Skew-Hadamard, Symmetric Hadamard, Symmetric Conference, and Quaternary Matrices

Core definitions and foundational algebraic identities for skew-Hadamard matrices (smallest open
order `n = 404 = 4 × 101` in the December 2026 census `arXiv:2612.12658`), symmetric Hadamard
matrices (smallest open order `n = 428 = 4 × 107` and the five remaining open prime-power `q ≡ 5 (mod 8)`
orders `4(q + 2) ∈ {7516, 8860, 9436, 9532, 9564}` below `10,000`), symmetric conference matrices
(smallest open order `n = 146`), and Turyn's symmetric real doubling of complex-symmetric
quaternary Hadamard matrices `(X, Y)` over `ℤ`.
-/

set_option autoImplicit false

namespace TruthMines.SkewAndSymmetricHadamardOpenOrders

open scoped Matrix

/-- A matrix over `ℤ` has entries in `{1, -1}`. -/
def IsPmOne {m n : Type*} (M : Matrix m n ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

/-- A matrix over `ℤ` has zero diagonal and `{1, -1}` off-diagonal entries. -/
def IsConferencePattern {n : Type*} (C : Matrix n n ℤ) : Prop :=
  (∀ i, C i i = 0) ∧ ∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)

/-- A real Hadamard matrix of order `n` is a `{1, -1}`-matrix satisfying `H * Hᵀ = n • I_n`. -/
def IsHadamard (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsPmOne H ∧ H * H.transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- A symmetric Hadamard matrix of order `n` is a symmetric `{1, -1}`-matrix with
`H * Hᵀ = n • I_n`. -/
def IsSymmetricHadamard (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsHadamard n H ∧ H.transpose = H

/-- A skew-Hadamard matrix of order `n` is a `{1, -1}`-matrix satisfying `H * Hᵀ = n • I_n` and
`H + Hᵀ = 2 • I_n`. -/
def IsSkewHadamard (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsHadamard n H ∧ H + H.transpose = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- A symmetric conference matrix of order `n` is a symmetric zero-diagonal, `{1, -1}`
off-diagonal matrix satisfying `C * C = (n - 1) • I_n`. -/
def IsSymmetricConference (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsConferencePattern C ∧ C.transpose = C ∧
    C * C = ((n : ℤ) - 1) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- An integer pair `(X, Y)` represents a complex-symmetric quaternary Hadamard matrix `X + i Y`
of order `m` (entries in `{±1, ±i}`): `X` and `Y` are symmetric `{0, ±1}` matrices with
complementary supports (`(X i j)^2 + (Y i j)^2 = 1`), `X * X + Y * Y = m • I_m`, and
`X * Y = Y * X` (since `(X + i Y)(X - i Y) = (X^2 + Y^2) + i(Y X - X Y)`). -/
def IsSymmetricQuaternaryHadamard (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  X.transpose = X ∧
  Y.transpose = Y ∧
  (∀ i j, X i j * X i j + Y i j * Y i j = 1) ∧
  X * X + Y * Y = (m : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) ∧
  X * Y = Y * X

/-- Turyn's real symmetric `2m × 2m` block doubling `[[X + Y, X - Y], [X - Y, -X - Y]]` of a
symmetric quaternary pair `(X, Y)`. -/
def turynSymmetricDoubling {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ :=
  Matrix.fromBlocks (X + Y) (X - Y) (X - Y) (-(X + Y))

lemma pmOne_of_complementary_sq_sum_one {x y : ℤ} (h : x * x + y * y = 1) :
    (x + y = 1 ∨ x + y = -1) ∧ (x - y = 1 ∨ x - y = -1) := by
  have hnonneg_x : 0 ≤ x * x := mul_self_nonneg x
  have hnonneg_y : 0 ≤ y * y := mul_self_nonneg y
  have hx_cases : x = 0 ∨ x = 1 ∨ x = -1 := by
    by_contra hc
    push Not at hc
    have hge : 2 ≤ |x| := by
      have h0 : |x| ≠ 0 := by simpa using hc.1
      have h1 : |x| ≠ 1 := by
        intro habs
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with rfl | rfl
        · exact hc.2.1 rfl
        · exact hc.2.2 rfl
      have hnn : 0 ≤ |x| := abs_nonneg x
      omega
    have hsq : 4 ≤ x * x := by
      have hmul : (2 : ℤ) * 2 ≤ |x| * |x| := mul_le_mul hge hge (by norm_num) (abs_nonneg x)
      simpa [abs_mul_abs_self] using hmul
    linarith
  rcases hx_cases with rfl | rfl | rfl
  · have hy2 : y * y = 1 := by linarith
    have hy : y = 1 ∨ y = -1 := by
      have : (y - 1) * (y + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linarith
      · right; linarith
    rcases hy with rfl | rfl <;> norm_num
  · have hy0 : y * y = 0 := by linarith
    have hy : y = 0 := mul_self_eq_zero.mp hy0
    subst hy; norm_num
  · have hy0 : y * y = 0 := by linarith
    have hy : y = 0 := mul_self_eq_zero.mp hy0
    subst hy; norm_num

/-- **Turyn Symmetric Quaternary-to-Real Bridge (`Sum` indexing):**
Every complex-symmetric quaternary Hadamard pair `(X, Y)` of order `m` maps under
`turynSymmetricDoubling` to a symmetric `{1, -1}`-matrix `H` satisfying `Hᵀ = H` and
`H * Hᵀ = (2 * m) • I`. -/
theorem turynSymmetricDoubling_symmetric_and_orthogonal {m : ℕ}
    {X Y : Matrix (Fin m) (Fin m) ℤ} (hXY : IsSymmetricQuaternaryHadamard m X Y) :
    IsPmOne (turynSymmetricDoubling X Y) ∧
    (turynSymmetricDoubling X Y).transpose = turynSymmetricDoubling X Y ∧
    (turynSymmetricDoubling X Y) * (turynSymmetricDoubling X Y).transpose =
      ((2 * m : ℕ) : ℤ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) := by
  rcases hXY with ⟨hXt, hYt, hsupp, hnorm, hcomm⟩
  have hsym : (turynSymmetricDoubling X Y).transpose = turynSymmetricDoubling X Y := by
    simp [turynSymmetricDoubling, Matrix.fromBlocks_transpose, Matrix.transpose_add,
      Matrix.transpose_sub, Matrix.transpose_neg, hXt, hYt]
  refine ⟨?_, hsym, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact (pmOne_of_complementary_sq_sum_one (hsupp i j)).1
    · exact (pmOne_of_complementary_sq_sum_one (hsupp i j)).2
    · exact (pmOne_of_complementary_sq_sum_one (hsupp i j)).2
    · rcases (pmOne_of_complementary_sq_sum_one (hsupp i j)).1 with h | h
      · right; dsimp [turynSymmetricDoubling]; simp [h]
      · left; dsimp [turynSymmetricDoubling]; simp [h]
  · rw [hsym]
    have h11 : (X + Y) * (X + Y) + (X - Y) * (X - Y) =
        ((2 * m : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
      have hexp : (X + Y) * (X + Y) + (X - Y) * (X - Y) = (2 : ℤ) • (X * X + Y * Y) := by
        ext i j
        simp [Matrix.mul_apply, mul_add, add_mul, sub_eq_add_neg]
        ring
      rw [hexp, hnorm, smul_smul, Nat.cast_mul, Nat.cast_ofNat]
    have h12 : (X + Y) * (X - Y) + (X - Y) * (-(X + Y)) = 0 := by
      have hcomm_pm : (X + Y) * (X - Y) = (X - Y) * (X + Y) := by
        simp [add_mul, mul_add, sub_mul, mul_sub, hcomm]
        abel
      rw [Matrix.mul_neg, hcomm_pm, add_neg_cancel]
    have h21 : (X - Y) * (X + Y) + (-(X + Y)) * (X - Y) = 0 := by
      have hcomm_pm : (X + Y) * (X - Y) = (X - Y) * (X + Y) := by
        simp [add_mul, mul_add, sub_mul, mul_sub, hcomm]
        abel
      rw [Matrix.neg_mul, hcomm_pm, add_neg_cancel]
    have h22 : (X - Y) * (X - Y) + (-(X + Y)) * (-(X + Y)) =
        ((2 * m : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm ((X - Y) * (X - Y)), h11]
    rw [turynSymmetricDoubling, Matrix.fromBlocks_multiply, h11, h12, h21, h22,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

/-- Every skew-Hadamard matrix `H` decomposes its skew core `S = H - I_n` as an antisymmetric
zero-diagonal `{1, -1}` off-diagonal matrix satisfying `S * S = -(n - 1) • I_n`. -/
theorem IsSkewHadamard.skewCore_sq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsSkewHadamard n H) :
    let S := H - (1 : Matrix (Fin n) (Fin n) ℤ)
    IsConferencePattern S ∧ S.transpose = -S ∧
      S * S = -(((n : ℤ) - 1) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  rcases hH with ⟨⟨hpm, horth⟩, hskew⟩
  dsimp only
  have hSt : (H - 1).transpose = -(H - 1) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
    ext i j
    have hij := congr_fun (congr_fun hskew i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at hij ⊢
    split_ifs at hij ⊢ <;> linarith
  refine ⟨⟨?_, ?_⟩, hSt, ?_⟩
  · intro i
    have hii := congr_fun (congr_fun hskew i) i
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at hii
    simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte]
    linarith
  · intro i j hij
    simpa [Matrix.sub_apply, Matrix.one_apply, hij] using hpm i j
  · have hmul : (H - 1) * (H - 1).transpose = ((n : ℤ) - 1) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      have hexp : (H - 1) * (H - 1).transpose = H * H.transpose - (H + H.transpose) + 1 := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub, mul_sub, Matrix.one_mul,
          Matrix.mul_one, Matrix.mul_one]
        abel
      rw [hexp, horth, hskew]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> ring
    rw [hSt, Matrix.mul_neg] at hmul
    exact neg_eq_iff_eq_neg.mp hmul

end TruthMines.SkewAndSymmetricHadamardOpenOrders

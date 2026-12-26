module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Statements for Skew-Hadamard, Symmetric Hadamard, and Symmetric Orthogonal Design Obstructions
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SkewAndSymmetricHadamardOpenOrders

open scoped Matrix

/-- A matrix over `ℤ` has entries in `{1, -1}`. -/
def IsPmOne {m n : Type*} (M : Matrix m n ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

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

/-- Data of a symmetric orthogonal design `OD(m; 1, 1, m - 2)` over `{0, 1, -1}`: three symmetric
matrices `P₁, P₂, N` with disjoint supports partitioning `m × m`, `P₁² = I`, `P₂² = I`,
`N² = (m - 2) I`, and pairwise anticommutation `P₁ P₂ + P₂ P₁ = 0`, `N P₁ + P₁ N = 0`,
`N P₂ + P₂ N = 0`. -/
structure IsSymmetricOneOneDesign (m : ℕ) (P₁ P₂ N : Matrix (Fin m) (Fin m) ℤ) : Prop where
  first_symm : P₁.transpose = P₁
  second_symm : P₂.transpose = P₂
  core_symm : N.transpose = N
  entries_partition : ∀ i j, P₁ i j * P₁ i j + P₂ i j * P₂ i j + N i j * N i j = 1
  first_sq : P₁ * P₁ = (1 : Matrix (Fin m) (Fin m) ℤ)
  second_sq : P₂ * P₂ = (1 : Matrix (Fin m) (Fin m) ℤ)
  core_sq : N * N = ((m : ℤ) - 2) • (1 : Matrix (Fin m) (Fin m) ℤ)
  first_second_anti : P₁ * P₂ + P₂ * P₁ = 0
  core_first_anti : N * P₁ + P₁ * N = 0
  core_second_anti : N * P₂ + P₂ * N = 0

/-- A Yamada symmetric commuting pair `(M, N)` of order `n`: `M` is symmetric with `0` diagonal
and `{±1}` off-diagonal, `N` is symmetric `{±1}`, `M N = N M`, and `M² + N² = (2n - 1) I_n`. -/
structure IsYamadaPair (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℤ) : Prop where
  m_symm : M.transpose = M
  n_symm : N.transpose = N
  m_diag : ∀ i, M i i = 0
  m_off : ∀ i j, i ≠ j → (M i j = 1 ∨ M i j = -1)
  n_pm : IsPmOne N
  comm : M * N = N * M
  sq_sum : M * M + N * N = ((2 * (n : ℤ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- Every symmetric orthogonal design `OD(m; 1, 1, m - 2)` over `{0, 1, -1}` satisfies `m ≤ 4`. -/
def Claim.symmetric_one_one_design_order_le_four : Prop :=
  ∀ {m : ℕ} {P₁ P₂ N : Matrix (Fin m) (Fin m) ℤ},
    IsSymmetricOneOneDesign m P₁ P₂ N → m ≤ 4

/-- For every `m ≥ 1`, a symmetric `OD(m; 1, 1, m - 2)` exists iff `m = 2 ∨ m = 4`. -/
def Claim.symmetric_one_one_design_exists_iff : Prop :=
  ∀ {m : ℕ}, 1 ≤ m →
    ((∃ P₁ P₂ N : Matrix (Fin m) (Fin m) ℤ, IsSymmetricOneOneDesign m P₁ P₂ N) ↔
      (m = 2 ∨ m = 4))

/-- No symmetric `OD(4n; 1, 1, 4n - 2)` exists for any `n > 1`. -/
def Claim.no_symmetric_one_one_design_of_one_lt : Prop :=
  ∀ {n : ℕ}, 1 < n → ∀ {P₁ P₂ N : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ},
    ¬ IsSymmetricOneOneDesign (4 * n) P₁ P₂ N

/-- Exact classification and universal `n > 1` nonexistence of symmetric orthogonal designs
`OD(m; 1, 1, m - 2)`. -/
def Claim.noSymmetricOneOneDesignTheorem : Prop :=
  (∀ (m : ℕ) (P_first P_second N : Matrix (Fin m) (Fin m) ℤ),
    IsSymmetricOneOneDesign m P_first P_second N → m ≤ 4) ∧
  (∀ m : ℕ, 1 ≤ m →
    ((∃ P_first P_second N : Matrix (Fin m) (Fin m) ℤ,
      IsSymmetricOneOneDesign m P_first P_second N) ↔ (m = 2 ∨ m = 4))) ∧
  (∀ (n : ℕ) (P_first P_second N : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ),
    1 < n → ¬ IsSymmetricOneOneDesign (4 * n) P_first P_second N)

/-- Kiyasu–Yamada symmetric Hadamard transfer from a Yamada pair of order `n` and a
skew-Hadamard matrix of order `n + 1` to a symmetric Hadamard matrix of order `4(2n + 1)`. -/
def Claim.yamadaKiyasu_symmetric_transfer : Prop :=
  ∀ {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ} {Hw : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ},
    IsYamadaPair n M N → IsSkewHadamard (n + 1) Hw →
    ∃ H : Matrix (Fin (4 * (2 * n + 1))) (Fin (4 * (2 * n + 1))) ℤ,
      IsSymmetricHadamard (4 * (2 * n + 1)) H

/-- Determinant-parity obstruction for matrices over `ZMod ℓ` with `A² = d I_c` when `d` is a
quadratic nonresidue mod an odd prime `ℓ`. -/
def Claim.even_cycle_count_of_comm_sq_zmod : Prop :=
  ∀ {c ℓ : ℕ} {d : ℤ},
    Nat.Prime ℓ → ℓ % 2 = 1 →
    ∀ (A : Matrix (Fin c) (Fin c) (ZMod ℓ)),
      A * A = (d : ZMod ℓ) • (1 : Matrix (Fin c) (Fin c) (ZMod ℓ)) →
      (d : ZMod ℓ) ^ ((ℓ - 1) / 2) = (-1 : ZMod ℓ) →
      Even c

end TruthMines.Results.SkewAndSymmetricHadamardOpenOrders

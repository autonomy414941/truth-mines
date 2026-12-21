import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.SkewAndSymmetricHadamardOpenOrders.Defs

/-!
# Quaternary Yamada–Kiyasu Symmetric Transfer (Kumar Theorem B / Census Theorem 13)

This module gives a pure-kernel Lean 4 formalization over `ℤ` of the quaternary symmetric Hadamard
transfer underlying **Kumar (2026, Theorem B)** (`https://generalised.si/research/skew-symmetric-hadamard`)
and **Đoković–Kotsireas–Kumar–Ó Catháin–Seberry (`arXiv:2612.12658`, Theorem 13)**, originating
from **Kiyasu (1988)** and **Yamada (1989)** (*J. Austral. Math. Soc. Ser. A* 46(3):371–383):

Given any Yamada symmetric commuting pair `(M, N)` of order `n = (q + 1) / 2` (`Mᵀ = M`, `Nᵀ = N`,
`M * N = N * M`, `M² + N² = q I_n`, `diag(M) = 0`, off-diagonal `M_{ij} ∈ {±1}`, `N_{ij} ∈ {±1}`)
and any skew-Hadamard matrix `H_w` of order `w = n + 1 = (q + 3) / 2`, we construct an explicit
symmetric quaternary Hadamard pair `(X, Y)` of order `2(q + 2) = 4n + 2` and hence, via Turyn's
doubling, a real symmetric Hadamard matrix of order `4(q + 2) = 8n + 4`.

In the December 2026 census (`arXiv:2612.12658`, Table 1, Theorem 13, and Appendix A entry `1711`,
code `B`), Russo and Vincent's construction of a skew-Hadamard matrix of order `856 = (1709 + 3)/2`
combined with Theorem 13 (`q = 1709`) settles symmetric Hadamard order `6844 = 4 × 1711`, while the
five prime-power `q ≡ 5 (mod 8)` symmetric orders `{7516, 8860, 9436, 9532, 9564}`
(`q ∈ {1877, 2213, 2357, 2381, 2389}`) remain open below `10,000`. We also include a
kernel-checked realization at `q = 5` (`order 28`).
-/

set_option autoImplicit false

namespace TruthMines.SkewAndSymmetricHadamardOpenOrders

open scoped Matrix

/-- A Yamada symmetric commuting pair `(M, N)` of order `n` for `q = 2n - 1`: `M` and `N` are
symmetric commuting `n × n` integer matrices with `M` zero-diagonal and `{±1}` off-diagonal,
`N` `{±1}`-valued, and `M² + N² = (2n - 1) I_n`. -/
structure IsYamadaPair (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℤ) : Prop where
  m_symm : M.transpose = M
  n_symm : N.transpose = N
  m_diag : ∀ i, M i i = 0
  m_off : ∀ i j, i ≠ j → (M i j = 1 ∨ M i j = -1)
  n_pm : IsPmOne N
  comm : M * N = N * M
  sq_sum : M * M + N * N = ((2 * (n : ℤ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- A normalized skew core `S` of order `n` (arising from a skew-Hadamard matrix of order `n + 1`):
skew-symmetric, zero-diagonal, `{±1}` off-diagonal, zero row sums, and `S² = J_n - n I_n`. -/
structure IsNormalizedSkewCore (n : ℕ) (S : Matrix (Fin n) (Fin n) ℤ) : Prop where
  skew : S.transpose = -S
  diag : ∀ i, S i i = 0
  off : ∀ i j, i ≠ j → (S i j = 1 ∨ S i j = -1)
  row_sum : ∀ i, ∑ j : Fin n, S i j = 0
  sq_eq : S * S = Matrix.of (fun _ _ => (1 : ℤ)) - (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- **Skew-Hadamard Normalization Theorem:**
Every skew-Hadamard matrix `H_w` of order `n + 1` normalizes by diagonal `{±1}` conjugation
(which preserves skew-Hadamardness) to yield a normalized skew core `S` of order `n`. -/
theorem skewHadamard_exists_normalized_skewCore {n : ℕ}
    {Hw : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hH : IsSkewHadamard (n + 1) Hw) :
    ∃ S : Matrix (Fin n) (Fin n) ℤ, IsNormalizedSkewCore n S := by
  let d : Fin (n + 1) → ℤ := fun i => if i = 0 then 1 else Hw 0 i
  have hd_pm : ∀ i, d i = 1 ∨ d i = -1 := fun i => by
    dsimp [d]
    split_ifs
    · left; rfl
    · exact hH.1.1 0 i
  have hd_sq : ∀ i, d i * d i = 1 := fun i => by
    rcases hd_pm i with h | h <;> simp [h]
  let H' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => d i * Hw i j * d j
  have hH'_skew : IsSkewHadamard (n + 1) H' := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j
      rcases hd_pm i with hi | hi <;> rcases hH.1.1 i j with hij | hij <;>
        rcases hd_pm j with hj | hj <;> simp [H', hi, hij, hj]
    · ext i j
      have horth := congr_fun (congr_fun hH.1.2 i) j
      dsimp only [H']
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at horth ⊢
      have hterm : ∀ k : Fin (n + 1),
          (d i * Hw i k * d k) * (d j * Hw j k * d k) = d i * d j * (Hw i k * Hw j k) := fun k => by
        calc (d i * Hw i k * d k) * (d j * Hw j k * d k)
            = d i * d j * (Hw i k * Hw j k) * (d k * d k) := by ring
          _ = d i * d j * (Hw i k * Hw j k) * 1 := by rw [hd_sq k]
          _ = d i * d j * (Hw i k * Hw j k) := mul_one _
      simp_rw [hterm, ← Finset.mul_sum]
      rw [horth]
      split_ifs with hij
      · subst hij; rw [← mul_assoc, hd_sq i]; ring
      · ring
    · ext i j
      have hsk := congr_fun (congr_fun hH.2 i) j
      dsimp only [H']
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at hsk ⊢
      have heq : d i * Hw i j * d j + d j * Hw j i * d i = d i * d j * (Hw i j + Hw j i) := by ring
      rw [heq, hsk]
      split_ifs with hij
      · subst hij; rw [← mul_assoc, hd_sq i]; ring
      · ring
  have h00 : H' 0 0 = 1 := by
    have hsk0 := congr_fun (congr_fun hH'_skew.2 0) 0
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at hsk0
    linarith
  have h0_succ : ∀ j : Fin n, H' 0 j.succ = 1 := fun j => by
    dsimp [H', d]
    rcases hH.1.1 0 j.succ with h | h <;> rw [h] <;> norm_num
  have h_succ0 : ∀ i : Fin n, H' i.succ 0 = -1 := fun i => by
    have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have hsk := congr_fun (congr_fun hH'_skew.2 0) i.succ
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      hne, ↓reduceIte, smul_eq_mul, mul_zero] at hsk
    have h0j := h0_succ i
    linarith
  let S : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => H' i.succ j.succ - if i = j then 1 else 0
  have hcore := hH'_skew.skewCore_sq
  dsimp only at hcore
  refine ⟨S, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · ext i j
    have hst := congr_fun (congr_fun hcore.2.1 i.succ) j.succ
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.one_apply,
      Fin.succ_inj] at hst
    simpa [S, eq_comm] using hst
  · intro i
    have hcd := hcore.1.1 i.succ
    simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte] at hcd
    simpa [S] using hcd
  · intro i j hij
    have hco := hcore.1.2 i.succ j.succ (Fin.succ_injective _ |>.ne hij)
    simp only [Matrix.sub_apply, Matrix.one_apply, Fin.succ_inj, hij, ↓reduceIte, sub_zero] at hco
    simpa [S, hij] using hco
  · intro i
    have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have horth := congr_fun (congr_fun hH'_skew.1.2 0) i.succ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      hne, ↓reduceIte, smul_eq_mul, mul_zero] at horth
    rw [Fin.sum_univ_succ] at horth
    simp only [h00, h_succ0, h0_succ, one_mul] at horth
    have hsum1 : ∑ j : Fin n, H' i.succ j.succ = 1 := by linarith
    calc ∑ j : Fin n, S i j
        = ∑ j : Fin n, (H' i.succ j.succ - if i = j then (1 : ℤ) else 0) := rfl
      _ = (∑ j : Fin n, H' i.succ j.succ) - ∑ j : Fin n, (if i = j then (1 : ℤ) else 0) :=
          Finset.sum_sub_distrib _ _
      _ = 1 - 1 := by simp [hsum1]
      _ = 0 := sub_self 1
  · ext i j
    have hsq := congr_fun (congr_fun hcore.2.2 i.succ) j.succ
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul] at hsq
    rw [Fin.sum_univ_succ] at hsq
    have hne_i : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
    have hne_j : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp only [hne_i, hne_j, Fin.succ_inj, ↓reduceIte, sub_zero, h_succ0, h0_succ,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hsq
    dsimp only [S]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    linarith

private abbrev YKIdx (n : ℕ) : Type :=
  (Fin 1 ⊕ (Fin n × Fin 2)) ⊕ (Fin 1 ⊕ (Fin n × Fin 2))

private def ykHalf (x : ℤ) : ℤ := x / 2

private lemma ykHalf_mul_two {x : ℤ} (h : Even x) : 2 * ykHalf x = x := by
  rcases h with ⟨k, rfl⟩
  dsimp [ykHalf]
  omega

private def ykKron {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℤ :=
  Matrix.of fun r c => A r.1 c.1 * B r.2 c.2

private def ykJTwo : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ => 1
private def ykPTwo : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun p q => if p = q then 1 else -1
private def ykETwo (n : ℕ) : Matrix (Fin 1) (Fin n × Fin 2) ℤ := Matrix.of fun _ _ => 2
private def ykJn (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun _ _ => 1

@[simp] private lemma ykKron_mul {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℤ)
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    ykKron A₁ B₁ * ykKron A₂ B₂ = ykKron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [ykKron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ x : Fin n, ∑ t : Fin 2, (A₁ i x * B₁ p t) * (A₂ x j * B₂ t q)
      = ∑ x : Fin n, (A₁ i x * A₂ x j) * (∑ t : Fin 2, B₁ p t * B₂ t q) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
    _ = (∑ x : Fin n, A₁ i x * A₂ x j) * (∑ t : Fin 2, B₁ p t * B₂ t q) := by
        rw [← Finset.sum_mul]

private lemma ykKron_add_l {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ykKron (A₁ + A₂) B = ykKron A₁ B + ykKron A₂ B := by
  ext ⟨i, p⟩ ⟨j, q⟩; simp [ykKron, add_mul]

private lemma ykKron_add_r {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    ykKron A (B₁ + B₂) = ykKron A B₁ + ykKron A B₂ := by
  ext ⟨i, p⟩ ⟨j, q⟩; simp [ykKron, mul_add]

private lemma ykKron_sub_l {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ykKron (A₁ - A₂) B = ykKron A₁ B - ykKron A₂ B := by
  ext ⟨i, p⟩ ⟨j, q⟩; simp [ykKron, sub_mul]

private lemma ykKron_neg_l {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ykKron (-A) B = -ykKron A B := by
  ext ⟨i, p⟩ ⟨j, q⟩; simp [ykKron]

@[simp] private lemma ykKron_smul_l {n : ℕ} (c : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ykKron (c • A) B = c • ykKron A B := by
  ext ⟨i, p⟩ ⟨j, q⟩; simp [ykKron, mul_assoc]

@[simp] private lemma ykKron_smul_r {n : ℕ} (c : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ykKron A (c • B) = c • ykKron A B := by
  ext ⟨i, p⟩ ⟨j, q⟩; simp [ykKron]; ring

private lemma ykKron_one {n : ℕ} :
    ykKron (1 : Matrix (Fin n) (Fin n) ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [ykKron, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases hi : i = j <;> by_cases hp : p = q <;> simp [hi, hp]

private lemma ykKron_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    (ykKron A B).transpose = ykKron A.transpose B.transpose := by
  ext ⟨i, p⟩ ⟨j, q⟩; simp [ykKron]

@[simp] private lemma ykJTwo_mul_JTwo : ykJTwo * ykJTwo = (2 : ℤ) • ykJTwo := by
  ext p q; fin_cases p <;> fin_cases q <;> decide

@[simp] private lemma ykPTwo_mul_PTwo : ykPTwo * ykPTwo = (2 : ℤ) • ykPTwo := by
  ext p q; fin_cases p <;> fin_cases q <;> decide

@[simp] private lemma ykJTwo_mul_PTwo : ykJTwo * ykPTwo = 0 := by
  ext p q; fin_cases p <;> fin_cases q <;> decide

@[simp] private lemma ykPTwo_mul_JTwo : ykPTwo * ykJTwo = 0 := by
  ext p q; fin_cases p <;> fin_cases q <;> decide

private lemma ykJTwo_add_PTwo : ykJTwo + ykPTwo = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext p q; fin_cases p <;> fin_cases q <;> decide

@[simp] private lemma ykETwo_mul_kron_PTwo {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ykETwo n * ykKron A ykPTwo = 0 := by
  ext r ⟨j, q⟩
  simp only [ykETwo, ykKron, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  fin_cases q <;> simp [ykPTwo]

@[simp] private lemma ykKron_PTwo_mul_eTwoT {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ykKron A ykPTwo * (ykETwo n).transpose = 0 := by
  ext ⟨i, p⟩ c
  simp only [ykETwo, ykKron, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.zero_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  fin_cases p <;> simp [ykPTwo]

private lemma ykETwo_mul_kron_JTwo_of_row_sum_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hcol : ∀ j, ∑ i : Fin n, A i j = 0) :
    ykETwo n * ykKron A ykJTwo = 0 := by
  ext r ⟨j, q⟩
  simp only [ykETwo, ykKron, ykJTwo, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, mul_one]
  calc ∑ x : Fin n, (2 * A x j + 2 * A x j)
      = 4 * ∑ x : Fin n, A x j := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    _ = 0 := by rw [hcol j, mul_zero]

private lemma ykKron_JTwo_mul_eTwoT_of_row_sum_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) :
    ykKron A ykJTwo * (ykETwo n).transpose = 0 := by
  ext ⟨i, p⟩ c
  simp only [ykETwo, ykKron, ykJTwo, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.zero_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mul_one]
  calc ∑ x : Fin n, (A i x * 2 + A i x * 2)
      = 4 * ∑ x : Fin n, A i x := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    _ = 0 := by rw [hrow i, mul_zero]

@[simp] private lemma ykKron_zero_r {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ykKron A 0 = 0 := by
  ext ⟨i, p⟩ ⟨j, q⟩; simp [ykKron]

@[simp] private lemma ykKron_zero_l {n : ℕ} (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ykKron (0 : Matrix (Fin n) (Fin n) ℤ) B = 0 := by
  ext ⟨i, p⟩ ⟨j, q⟩; simp [ykKron]

@[simp] private lemma ykETwo_mul_kron_one_JTwo {n : ℕ} :
    ykETwo n * ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo = (2 : ℤ) • ykETwo n := by
  ext r ⟨j, q⟩
  simp only [ykETwo, ykKron, ykJTwo, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · norm_num
  · intro k _ hkj; simp [hkj]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

@[simp] private lemma ykKron_one_JTwo_mul_eTwoT {n : ℕ} :
    ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo * (ykETwo n).transpose = (2 : ℤ) • (ykETwo n).transpose := by
  ext ⟨i, p⟩ c
  simp only [ykETwo, ykKron, ykJTwo, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.smul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · norm_num
  · intro k _ hki; simp [Ne.symm hki]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

@[simp] private lemma ykETwo_mul_eTwoT {n : ℕ} :
    ykETwo n * (ykETwo n).transpose = (8 * (n : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  ext r c
  fin_cases r; fin_cases c
  simp [ykETwo, Matrix.mul_apply]
  ring

@[simp] private lemma ykETwoT_mul_eTwo {n : ℕ} :
    (ykETwo n).transpose * ykETwo n = (4 : ℤ) • ykKron (ykJn n) ykJTwo := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp [ykETwo, ykKron, ykJn, ykJTwo, Matrix.mul_apply]

@[simp] private lemma yk_two_mul_eTwo {n : ℕ} :
    (2 : Matrix (Fin 1) (Fin 1) ℤ) * ykETwo n = (2 : ℤ) • ykETwo n := by
  ext r c; fin_cases r
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul]
  rfl

@[simp] private lemma yk_eTwoT_mul_two {n : ℕ} :
    (ykETwo n).transpose * (2 : Matrix (Fin 1) (Fin 1) ℤ) = (2 : ℤ) • (ykETwo n).transpose := by
  ext r c; fin_cases c
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul]
  exact mul_comm _ 2

@[simp] private lemma yk_finOne_two : (2 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 = 2 := rfl
@[simp] private lemma yk_finOne_eight : (8 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 = 8 := rfl
@[simp] private lemma yk_finOne_natCast (k : ℕ) : (k : Matrix (Fin 1) (Fin 1) ℤ) 0 0 = (k : ℤ) := rfl

private def ykXTwo {n : ℕ} (M N S : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (YKIdx n) (YKIdx n) ℤ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks ((-2 : ℤ) • 1) (-ykETwo n) (-(ykETwo n).transpose)
      (ykKron 1 ykJTwo + ykKron (M + N) ykPTwo))
    (Matrix.fromBlocks ((-2 : ℤ) • 1) 0 0 (-((2 : ℤ) • ykKron S ykJTwo)))
    (Matrix.fromBlocks ((-2 : ℤ) • 1) 0 0 ((2 : ℤ) • ykKron S ykJTwo))
    (Matrix.fromBlocks ((2 : ℤ) • 1) (ykETwo n) ((ykETwo n).transpose)
      (-(ykKron 1 ykJTwo) + ykKron (M + N) ykPTwo))

private def ykYTwo {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (YKIdx n) (YKIdx n) ℤ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks 0 0 0 (ykKron 1 ykJTwo + ykKron (M - N) ykPTwo))
    (Matrix.fromBlocks 0 (ykETwo n) (-(ykETwo n).transpose) (-((2 : ℤ) • ykKron 1 ykPTwo)))
    (Matrix.fromBlocks 0 (-(ykETwo n)) ((ykETwo n).transpose) (-((2 : ℤ) • ykKron 1 ykPTwo)))
    (Matrix.fromBlocks 0 0 0 (ykKron 1 ykJTwo - ykKron (M - N) ykPTwo))

private lemma yk_entries_even {n : ℕ} {M N S : Matrix (Fin n) (Fin n) ℤ}
    (hMN : IsYamadaPair n M N) (r c : YKIdx n) :
    Even (ykXTwo M N S r c) ∧ Even (ykYTwo M N r c) := by
  have hdiag : ∀ i (p q : Fin 2),
      Even (ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo (i, p) (i, q) +
        ykKron (M + N) ykPTwo (i, p) (i, q)) ∧
      Even (ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo (i, p) (i, q) +
        ykKron (M - N) ykPTwo (i, p) (i, q)) := by
    intro i p q
    simp only [ykKron, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Matrix.add_apply,
      Matrix.sub_apply, hMN.m_diag i, zero_add, zero_sub, ykJTwo, ykPTwo, one_mul]
    rcases hMN.n_pm i i with hN | hN <;> by_cases hpq : p = q <;>
      simp [hN, hpq]
  have hoff : ∀ i j (p q : Fin 2), i ≠ j →
      Even (ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo (i, p) (j, q) +
        ykKron (M + N) ykPTwo (i, p) (j, q)) ∧
      Even (ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo (i, p) (j, q) +
        ykKron (M - N) ykPTwo (i, p) (j, q)) := by
    intro i j p q hij
    simp only [ykKron, Matrix.of_apply, Matrix.one_apply, hij, ↓reduceIte, zero_mul, zero_add,
      Matrix.add_apply, Matrix.sub_apply, ykPTwo]
    rcases hMN.m_off i j hij with hM | hM <;> rcases hMN.n_pm i j with hN | hN <;>
      by_cases hpq : p = q <;> simp [hM, hN, hpq]
  rcases r with (r | ⟨i, p⟩) | (r | ⟨i, p⟩) <;> rcases c with (c | ⟨j, q⟩) | (c | ⟨j, q⟩)
  all_goals simp only [ykXTwo, ykYTwo, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, ykETwo, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.sub_apply, Matrix.add_apply]
  · fin_cases r; fin_cases c; exact ⟨⟨-1, rfl⟩, ⟨0, rfl⟩⟩
  · exact ⟨⟨-1, rfl⟩, ⟨0, rfl⟩⟩
  · fin_cases r; fin_cases c; exact ⟨⟨-1, rfl⟩, ⟨0, rfl⟩⟩
  · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · exact ⟨⟨-1, rfl⟩, ⟨0, rfl⟩⟩
  · by_cases hij : i = j
    · subst hij; exact hdiag i p q
    · exact hoff i j p q hij
  · exact ⟨⟨0, rfl⟩, ⟨-1, rfl⟩⟩
  · exact ⟨⟨-(ykKron S ykJTwo (i, p) (j, q)), by ring⟩,
      ⟨-(ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykPTwo (i, p) (j, q)), by ring⟩⟩
  · fin_cases r; fin_cases c; exact ⟨⟨-1, rfl⟩, ⟨0, rfl⟩⟩
  · exact ⟨⟨0, rfl⟩, ⟨-1, rfl⟩⟩
  · fin_cases r; fin_cases c; exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
  · exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
  · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · exact ⟨⟨ykKron S ykJTwo (i, p) (j, q), by ring⟩,
      ⟨-(ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykPTwo (i, p) (j, q)), by ring⟩⟩
  · exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
  · by_cases hij : i = j
    · subst hij
      have hd := hdiag i p q
      refine ⟨?_, ?_⟩
      · rcases hd.1 with ⟨k, hk⟩
        have hsum : -(ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo (i, p) (i, q)) +
            ykKron (M + N) ykPTwo (i, p) (i, q) =
            2 * k - 2 * ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo (i, p) (i, q) := by linarith
        rw [hsum]; exact ⟨k - ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo (i, p) (i, q), by ring⟩
      · rcases hd.2 with ⟨k, hk⟩
        have hsum : ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo (i, p) (i, q) -
            ykKron (M - N) ykPTwo (i, p) (i, q) =
            2 * ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo (i, p) (i, q) - 2 * k := by linarith
        rw [hsum]; exact ⟨ykKron (1 : Matrix (Fin n) (Fin n) ℤ) ykJTwo (i, p) (i, q) - k, by ring⟩
    · have ho := hoff i j p q hij
      refine ⟨?_, ?_⟩
      · rcases ho.1 with ⟨k, hk⟩
        simp only [ykKron, ykJTwo, Matrix.of_apply, Matrix.one_apply, hij, ↓reduceIte, zero_mul,
          zero_add, neg_zero] at hk ⊢
        exact ⟨k, hk⟩
      · rcases ho.2 with ⟨k, hk⟩
        simp only [ykKron, ykJTwo, Matrix.of_apply, Matrix.one_apply, hij, ↓reduceIte, zero_mul,
          zero_add, zero_sub] at hk ⊢
        exact ⟨-k, by linarith⟩

/-- **General Quaternary Yamada–Kiyasu Symmetric Transfer Theorem:**
Given any Yamada symmetric commuting pair `(M, N)` of order `n` (`q = 2n - 1`) and any
skew-Hadamard matrix `H_w` of order `n + 1 = (q + 3) / 2`, there exists a real symmetric
Hadamard matrix of order `4 * (2 * n + 1) = 4 * (q + 2)`. -/
theorem yamadaKiyasu_symmetric_transfer {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℤ} {Hw : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hMN : IsYamadaPair n M N) (hHw : IsSkewHadamard (n + 1) Hw) :
    ∃ H : Matrix (Fin (4 * (2 * n + 1))) (Fin (4 * (2 * n + 1))) ℤ,
      IsSymmetricHadamard (4 * (2 * n + 1)) H := by
  rcases skewHadamard_exists_normalized_skewCore hHw with ⟨S, hS⟩
  have hcolS : ∀ j : Fin n, ∑ i : Fin n, S i j = 0 := fun j => by
    have hst : ∀ i, S i j = -S j i := fun i => by
      have hs := congr_fun (congr_fun hS.skew j) i
      simpa using hs
    simp_rw [hst, Finset.sum_neg_distrib, hS.row_sum j, neg_zero]
  let X2 := ykXTwo M N S
  let Y2 := ykYTwo M N
  have hX2_symm : X2.transpose = X2 := by
    simp only [X2, ykXTwo, Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_add, Matrix.transpose_transpose,
      ykKron_transpose, hMN.m_symm, hMN.n_symm, hS.skew]
    have hJ2T : ykJTwo.transpose = ykJTwo := by ext p q; simp [ykJTwo]
    have hP2T : ykPTwo.transpose = ykPTwo := by ext p q; simp [ykPTwo, eq_comm]
    simp [hJ2T, hP2T, ykKron_neg_l, smul_neg]
  have hY2_symm : Y2.transpose = Y2 := by
    simp only [Y2, ykYTwo, Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_transpose, ykKron_transpose, hMN.m_symm, hMN.n_symm]
    have hJ2T : ykJTwo.transpose = ykJTwo := by ext p q; simp [ykJTwo]
    have hP2T : ykPTwo.transpose = ykPTwo := by ext p q; simp [ykPTwo, eq_comm]
    simp [hJ2T, hP2T]
  have hS_sq_kron : ykKron S ykJTwo * ykKron S ykJTwo =
      (2 : ℤ) • ykKron (ykJn n) ykJTwo - (2 * (n : ℤ)) • ykKron 1 ykJTwo := by
    rw [ykKron_mul, hS.sq_eq, ykJTwo_mul_JTwo, ykKron_sub_l, ykKron_smul_l, ykKron_smul_r,
      ykKron_smul_r, smul_smul]
    change (2 : ℤ) • ykKron (ykJn n) ykJTwo - ((n : ℤ) * 2) • ykKron 1 ykJTwo = _
    rw [mul_comm (n : ℤ) 2]
  have hX2Y2_sq : X2 * X2 + Y2 * Y2 = ((16 * (n : ℤ) + 8)) • (1 : Matrix (YKIdx n) (YKIdx n) ℤ) := by
    have hMMNN : (M + N) * (M + N) + (M - N) * (M - N) =
        ((4 * (n : ℤ) - 2)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      have hexp : (M + N) * (M + N) + (M - N) * (M - N) = (2 : ℤ) • (M * M + N * N) := by
        ext i j; simp [Matrix.mul_apply, mul_add, add_mul, sub_eq_add_neg]; ring
      rw [hexp, hMN.sq_sum, smul_smul]
      congr 1; ring
    dsimp only [X2, Y2, ykXTwo, ykYTwo]
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    conv_rhs =>
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero,
        ← Matrix.fromBlocks_zero]
    rw [Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (1, 1) outer block
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext r c; fin_cases r; fin_cases c; simp [-zsmul_eq_mul, Matrix.mul_apply]; ring
      · simp [-zsmul_eq_mul, Matrix.mul_add]
      · simp [-zsmul_eq_mul, Matrix.add_mul]
      · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_zero, ykKron_mul, ykJTwo_mul_JTwo, ykPTwo_mul_PTwo,
          ykJTwo_mul_PTwo, ykPTwo_mul_JTwo, ykKron_zero_r, ykKron_smul_r, ykETwoT_mul_eTwo,
          hS_sq_kron, add_zero, zero_add]
        ext ⟨i, p⟩ ⟨j, q⟩
        have hmn := congr_fun (congr_fun hMMNN i) j
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmn
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply,
          Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, ykKron, ykJTwo, ykJn, ykPTwo,
          Matrix.of_apply, smul_eq_mul]
        by_cases hij : i = j <;> by_cases hpq : p = q <;> simp [hij, hpq] at hmn ⊢ <;> linarith
    · -- (1, 2) outer block
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext r c; fin_cases r; fin_cases c; simp [-zsmul_eq_mul]
      · simp [-zsmul_eq_mul, Matrix.mul_sub, ykETwo_mul_kron_JTwo_of_row_sum_zero hcolS]
      · simp [-zsmul_eq_mul, Matrix.add_mul, ykKron_JTwo_mul_eTwoT_of_row_sum_zero hS.row_sum]
      · simp [-zsmul_eq_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub]
    · -- (2, 1) outer block
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext r c; fin_cases r; fin_cases c; simp [-zsmul_eq_mul]
      · simp [-zsmul_eq_mul, Matrix.mul_add, ykETwo_mul_kron_JTwo_of_row_sum_zero hcolS]
      · simp [-zsmul_eq_mul, Matrix.sub_mul, ykKron_JTwo_mul_eTwoT_of_row_sum_zero hS.row_sum]
      · simp [-zsmul_eq_mul, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul]
    · -- (2, 2) outer block
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext r c; fin_cases r; fin_cases c; simp [-zsmul_eq_mul, Matrix.mul_apply]; ring
      · simp [-zsmul_eq_mul, Matrix.mul_add]
      · simp [-zsmul_eq_mul, Matrix.add_mul]
      · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, ykKron_mul,
          ykJTwo_mul_JTwo, ykPTwo_mul_PTwo, ykJTwo_mul_PTwo, ykPTwo_mul_JTwo, ykKron_zero_r,
          ykKron_smul_r, ykETwoT_mul_eTwo, hS_sq_kron, add_zero, zero_add]
        ext ⟨i, p⟩ ⟨j, q⟩
        have hmn := congr_fun (congr_fun hMMNN i) j
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmn
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.one_apply, ykKron, ykJTwo, ykJn, ykPTwo, Matrix.of_apply, smul_eq_mul]
        by_cases hij : i = j <;> by_cases hpq : p = q <;> simp [hij, hpq] at hmn ⊢ <;> linarith
  have hX2Y2_comm : X2 * Y2 = Y2 * X2 := by
    have hcomm_mn : (M + N) * (M - N) = (M - N) * (M + N) := by
      simp [add_mul, mul_add, sub_mul, mul_sub, hMN.comm]; abel
    dsimp only [X2, Y2, ykXTwo, ykYTwo]
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    rw [Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (1, 1) outer block
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · simp [-zsmul_eq_mul, Matrix.mul_add, ykETwo_mul_kron_JTwo_of_row_sum_zero hcolS]
      · simp [-zsmul_eq_mul, Matrix.add_mul, ykKron_JTwo_mul_eTwoT_of_row_sum_zero hS.row_sum]
      · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one,
          Matrix.zero_mul, Matrix.mul_zero, ykKron_mul, ykJTwo_mul_JTwo, ykPTwo_mul_PTwo,
          ykJTwo_mul_PTwo, ykPTwo_mul_JTwo, ykKron_zero_r, ykKron_smul_r, hcomm_mn,
          smul_zero, neg_zero, add_zero, zero_add]
    · -- (1, 2) outer block
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · simp [-zsmul_eq_mul, Matrix.mul_add]
      · simp [-zsmul_eq_mul, Matrix.add_mul]
      · simp [-zsmul_eq_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub]; abel
    · -- (2, 1) outer block
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · simp [-zsmul_eq_mul, Matrix.mul_add]
      · simp [-zsmul_eq_mul, Matrix.add_mul]
      · simp [-zsmul_eq_mul, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul]; abel
    · -- (2, 2) outer block
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · simp [-zsmul_eq_mul, Matrix.mul_sub, ykETwo_mul_kron_JTwo_of_row_sum_zero hcolS]
      · simp [-zsmul_eq_mul, Matrix.sub_mul, ykKron_JTwo_mul_eTwoT_of_row_sum_zero hS.row_sum]
      · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, ykKron_mul,
          ykJTwo_mul_JTwo, ykPTwo_mul_PTwo, ykJTwo_mul_PTwo, ykPTwo_mul_JTwo, ykKron_zero_r,
          ykKron_smul_r, hcomm_mn, add_zero, zero_add]
        ext ⟨i, p⟩ ⟨j, q⟩; simp; ring
  -- Reindex onto Fin (4 * n + 2)
  let eIdx : YKIdx n ≃ Fin (4 * n + 2) :=
    (Fintype.equivFin (YKIdx n)).trans (finCongr (by
      simp [YKIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring))
  let X : Matrix (Fin (4 * n + 2)) (Fin (4 * n + 2)) ℤ :=
    Matrix.of fun a b => ykHalf (X2 (eIdx.symm a) (eIdx.symm b))
  let Y : Matrix (Fin (4 * n + 2)) (Fin (4 * n + 2)) ℤ :=
    Matrix.of fun a b => ykHalf (Y2 (eIdx.symm a) (eIdx.symm b))
  have h2X : (2 : ℤ) • X = Matrix.of fun a b => X2 (eIdx.symm a) (eIdx.symm b) := by
    ext a b; exact ykHalf_mul_two (yk_entries_even hMN (eIdx.symm a) (eIdx.symm b)).1
  have h2Y : (2 : ℤ) • Y = Matrix.of fun a b => Y2 (eIdx.symm a) (eIdx.symm b) := by
    ext a b; exact ykHalf_mul_two (yk_entries_even (S := S) hMN (eIdx.symm a) (eIdx.symm b)).2
  have hXY_quat : IsSymmetricQuaternaryHadamard (4 * n + 2) X Y := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext a b
      have h := congr_fun (congr_fun hX2_symm (eIdx.symm a)) (eIdx.symm b)
      have h2 := congr_fun (congr_fun h2X b) a
      have h2' := congr_fun (congr_fun h2X a) b
      simp only [Matrix.transpose_apply] at h ⊢
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h2 h2'
      linarith
    · ext a b
      have h := congr_fun (congr_fun hY2_symm (eIdx.symm a)) (eIdx.symm b)
      have h2 := congr_fun (congr_fun h2Y b) a
      have h2' := congr_fun (congr_fun h2Y a) b
      simp only [Matrix.transpose_apply] at h ⊢
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h2 h2'
      linarith
    · intro a b
      have hx2 := congr_fun (congr_fun h2X a) b
      have hy2 := congr_fun (congr_fun h2Y a) b
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at hx2 hy2
      have hnorm : X2 (eIdx.symm a) (eIdx.symm b) * X2 (eIdx.symm a) (eIdx.symm b) +
          Y2 (eIdx.symm a) (eIdx.symm b) * Y2 (eIdx.symm a) (eIdx.symm b) = 4 := by
        -- Actually check directly from ykXTwo, ykYTwo block definitions
        have : ∀ r c : YKIdx n, X2 r c * X2 r c + Y2 r c * Y2 r c = 4 := by
          intro r c
          rcases r with (r | ⟨i, p⟩) | (r | ⟨i, p⟩) <;> rcases c with (c | ⟨j, q⟩) | (c | ⟨j, q⟩)
          all_goals simp only [X2, Y2, ykXTwo, ykYTwo, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.zero_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, ykETwo,
            Matrix.of_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply]
          · fin_cases r; fin_cases c; norm_num
          · norm_num
          · fin_cases r; fin_cases c; norm_num
          · norm_num
          · norm_num
          · by_cases hij : i = j
            · subst hij
              simp only [ykKron, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Matrix.add_apply,
                Matrix.sub_apply, hMN.m_diag i, zero_add, zero_sub, ykJTwo, ykPTwo, one_mul]
              rcases hMN.n_pm i i with hN | hN <;> by_cases hpq : p = q <;> simp [hN, hpq]
            · simp only [ykKron, Matrix.of_apply, Matrix.one_apply, hij, ↓reduceIte, zero_mul,
                zero_add, ykPTwo]
              rcases hMN.m_off i j hij with hM | hM <;> rcases hMN.n_pm i j with hN | hN <;>
                by_cases hpq : p = q <;> simp [hM, hN, hpq]
          · norm_num
          · by_cases hij : i = j
            · subst hij
              simp only [ykKron, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, hS.diag i,
                ykJTwo, ykPTwo, zero_mul, mul_zero, one_mul]
              by_cases hpq : p = q <;> simp [hpq]
            · simp only [ykKron, Matrix.of_apply, Matrix.one_apply, hij, ↓reduceIte, zero_mul,
                ykJTwo, ykPTwo, mul_one]
              rcases hS.off i j hij with hSij | hSij <;> simp [hSij]
          · fin_cases r; fin_cases c; norm_num
          · norm_num
          · fin_cases r; fin_cases c; norm_num
          · norm_num
          · norm_num
          · by_cases hij : i = j
            · subst hij
              simp only [ykKron, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, hS.diag i,
                ykJTwo, ykPTwo, zero_mul, mul_zero, one_mul]
              by_cases hpq : p = q <;> simp [hpq]
            · simp only [ykKron, Matrix.of_apply, Matrix.one_apply, hij, ↓reduceIte, zero_mul,
                ykJTwo, ykPTwo, mul_one]
              rcases hS.off i j hij with hSij | hSij <;> simp [hSij]
          · norm_num
          · by_cases hij : i = j
            · subst hij
              simp only [ykKron, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Matrix.add_apply,
                Matrix.sub_apply, hMN.m_diag i, zero_add, zero_sub, ykJTwo, ykPTwo, one_mul]
              rcases hMN.n_pm i i with hN | hN <;> by_cases hpq : p = q <;> simp [hN, hpq]
            · simp only [ykKron, Matrix.of_apply, Matrix.one_apply, hij, ↓reduceIte, zero_mul,
                zero_sub, ykPTwo]
              rcases hMN.m_off i j hij with hM | hM <;> rcases hMN.n_pm i j with hN | hN <;>
                by_cases hpq : p = q <;> simp [hM, hN, hpq]
        exact this (eIdx.symm a) (eIdx.symm b)
      have h4 : 4 * (X a b * X a b + Y a b * Y a b) = 4 := by
        calc 4 * (X a b * X a b + Y a b * Y a b)
            = (2 * X a b) * (2 * X a b) + (2 * Y a b) * (2 * Y a b) := by ring
          _ = X2 (eIdx.symm a) (eIdx.symm b) * X2 (eIdx.symm a) (eIdx.symm b) +
              Y2 (eIdx.symm a) (eIdx.symm b) * Y2 (eIdx.symm a) (eIdx.symm b) := by rw [hx2, hy2]
          _ = 4 := hnorm
      linarith
    · ext a b
      have hsq := congr_fun (congr_fun hX2Y2_sq (eIdx.symm a)) (eIdx.symm b)
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at hsq
      have hreindex : ∀ (A : Matrix (YKIdx n) (YKIdx n) ℤ),
          ∑ k : YKIdx n, A (eIdx.symm a) k * A k (eIdx.symm b) =
            ∑ k : Fin (4 * n + 2), A (eIdx.symm a) (eIdx.symm k) * A (eIdx.symm k) (eIdx.symm b) :=
        fun A => (Equiv.sum_comp eIdx.symm (fun k => A (eIdx.symm a) k * A k (eIdx.symm b))).symm
      rw [hreindex X2, hreindex Y2] at hsq
      have h4 : 4 * ((X * X + Y * Y) a b) =
          4 * ((((4 * n + 2 : ℕ) : ℤ) • (1 : Matrix (Fin (4 * n + 2)) (Fin (4 * n + 2)) ℤ)) a b) := by
        calc 4 * ((X * X + Y * Y) a b)
            = (∑ k : Fin (4 * n + 2), (2 * X a k) * (2 * X k b)) +
              (∑ k : Fin (4 * n + 2), (2 * Y a k) * (2 * Y k b)) := by
              simp only [Matrix.add_apply, Matrix.mul_apply]
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
          _ = (∑ k : Fin (4 * n + 2), X2 (eIdx.symm a) (eIdx.symm k) * X2 (eIdx.symm k) (eIdx.symm b)) +
              (∑ k : Fin (4 * n + 2), Y2 (eIdx.symm a) (eIdx.symm k) * Y2 (eIdx.symm k) (eIdx.symm b)) := by
              congr 1 <;> refine Finset.sum_congr rfl fun k _ => by
                have hxa := congr_fun (congr_fun h2X a) k
                have hxb := congr_fun (congr_fun h2X k) b
                have hya := congr_fun (congr_fun h2Y a) k
                have hyb := congr_fun (congr_fun h2Y k) b
                simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at hxa hxb hya hyb
                simp [hxa, hxb, hya, hyb]
          _ = (16 * (n : ℤ) + 8) * (if eIdx.symm a = eIdx.symm b then 1 else 0) := hsq
          _ = 4 * ((((4 * n + 2 : ℕ) : ℤ) • (1 : Matrix (Fin (4 * n + 2)) (Fin (4 * n + 2)) ℤ)) a b) := by
              simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eIdx.symm.apply_eq_iff_eq]
              push_cast; split_ifs <;> ring
      linarith
    · ext a b
      have hc := congr_fun (congr_fun hX2Y2_comm (eIdx.symm a)) (eIdx.symm b)
      simp only [Matrix.mul_apply] at hc
      have hre1 : ∑ k : YKIdx n, X2 (eIdx.symm a) k * Y2 k (eIdx.symm b) =
          ∑ k : Fin (4 * n + 2), X2 (eIdx.symm a) (eIdx.symm k) * Y2 (eIdx.symm k) (eIdx.symm b) :=
        (Equiv.sum_comp eIdx.symm _).symm
      have hre2 : ∑ k : YKIdx n, Y2 (eIdx.symm a) k * X2 k (eIdx.symm b) =
          ∑ k : Fin (4 * n + 2), Y2 (eIdx.symm a) (eIdx.symm k) * X2 (eIdx.symm k) (eIdx.symm b) :=
        (Equiv.sum_comp eIdx.symm _).symm
      rw [hre1, hre2] at hc
      have h4 : 4 * (X * Y) a b = 4 * (Y * X) a b := by
        calc 4 * (X * Y) a b
            = ∑ k : Fin (4 * n + 2), (2 * X a k) * (2 * Y k b) := by
              simp only [Matrix.mul_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k : Fin (4 * n + 2), X2 (eIdx.symm a) (eIdx.symm k) * Y2 (eIdx.symm k) (eIdx.symm b) := by
              refine Finset.sum_congr rfl fun k _ => by
                have hxa := congr_fun (congr_fun h2X a) k
                have hyb := congr_fun (congr_fun h2Y k) b
                simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at hxa hyb
                rw [hxa, hyb]
          _ = ∑ k : Fin (4 * n + 2), Y2 (eIdx.symm a) (eIdx.symm k) * X2 (eIdx.symm k) (eIdx.symm b) := hc
          _ = ∑ k : Fin (4 * n + 2), (2 * Y a k) * (2 * X k b) := by
              refine Finset.sum_congr rfl fun k _ => by
                have hya := congr_fun (congr_fun h2Y a) k
                have hxb := congr_fun (congr_fun h2X k) b
                simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at hya hxb
                rw [hya, hxb]
          _ = 4 * (Y * X) a b := by
              simp only [Matrix.mul_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
      linarith
  have hDoub := turynSymmetricDoubling_symmetric_and_orthogonal hXY_quat
  let eOut : (Fin (4 * n + 2) ⊕ Fin (4 * n + 2)) ≃ Fin (4 * (2 * n + 1)) :=
    (Fintype.equivFin _).trans (finCongr (by
      simp [Fintype.card_sum, Fintype.card_fin]; ring))
  let H : Matrix (Fin (4 * (2 * n + 1))) (Fin (4 * (2 * n + 1))) ℤ :=
    Matrix.of fun i j => turynSymmetricDoubling X Y (eOut.symm i) (eOut.symm j)
  refine ⟨H, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i j; exact hDoub.1 (eOut.symm i) (eOut.symm j)
  · ext i j
    have horth := congr_fun (congr_fun hDoub.2.2 (eOut.symm i)) (eOut.symm j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at horth ⊢
    have hre : ∑ k : Fin (4 * n + 2) ⊕ Fin (4 * n + 2),
        turynSymmetricDoubling X Y (eOut.symm i) k *
          turynSymmetricDoubling X Y (eOut.symm j) k =
        ∑ k : Fin (4 * (2 * n + 1)), H i k * H j k :=
      (Equiv.sum_comp eOut.symm _).symm
    rw [← hre, horth]
    simp only [eOut.symm.apply_eq_iff_eq]
    push_cast
    split_ifs <;> ring
  · ext i j
    exact congr_fun (congr_fun hDoub.2.1 (eOut.symm i)) (eOut.symm j)

/-- Kernel-checked Yamada symmetric commuting pair for `q = 5` (`n = 3`), yielding symmetric
Hadamard order `28` from Paley's skew-Hadamard matrix of order `4`. -/
def yamadaPairFiveM : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => if i = j then 0 else 1
def yamadaPairFiveN : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => if i = j then 1 else -1

theorem yamadaPairFive_valid : IsYamadaPair 3 yamadaPairFiveM yamadaPairFiveN := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [yamadaPairFiveM]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [yamadaPairFiveN]

/-- Kernel-checked Paley skew-Hadamard matrix of order `4`, yielding a real symmetric Hadamard
matrix of order `28` via `yamadaKiyasu_symmetric_transfer`. -/
def paleySkewOrderFour : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, _ => 1
    | _, 0 => -1
    | 1, 3 => -1
    | 2, 1 => -1
    | 3, 2 => -1
    | _, _ => 1

theorem paleySkewOrderFour_isSkew : IsSkewHadamard 4 paleySkewOrderFour := by
  refine ⟨⟨?_, by decide⟩, by decide⟩
  intro i j; fin_cases i <;> fin_cases j <;> simp [paleySkewOrderFour]

theorem yamadaKiyasu_order_28_exists :
    ∃ H : Matrix (Fin 28) (Fin 28) ℤ, IsSymmetricHadamard 28 H :=
  yamadaKiyasu_symmetric_transfer yamadaPairFive_valid paleySkewOrderFour_isSkew

end TruthMines.SkewAndSymmetricHadamardOpenOrders

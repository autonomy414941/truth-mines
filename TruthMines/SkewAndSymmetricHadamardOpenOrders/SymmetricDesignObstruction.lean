import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Classification and Universal `m > 4` Nonexistence of Symmetric `OD(m; 1, 1, m - 2)`

This module establishes the complete characterization of symmetric orthogonal designs
`OD(m; 1, 1, m - 2)` over `{0, 1, -1}` (`IsSymmetricOneOneDesign m P₁ P₂ N`):

1. **Universal upper bound (`symmetric_one_one_design_order_le_four`)**: Every symmetric
   `OD(m; 1, 1, m - 2)` satisfies `m ≤ 4`. In particular (`no_symmetric_one_one_design_of_one_lt`),
   **no symmetric `OD(4n; 1, 1, 4n - 2)` exists for any `n > 1`**, contrasting sharply with
   skew-type `OD(n; 1, 1, n - 2)` designs (known at `n = 28, 52, 76, 100, ...`, powering Theorem 14
   of `arXiv:2612.12658`).
2. **Exact classification across all positive orders (`symmetric_one_one_design_exists_iff`)**:
   Combining `m ≤ 4` with parity/support impossibility at `m = 1` and `m = 3` and explicit
   kernel-verified realizations at `m = 2` and `m = 4`, for every `m ≥ 1`:
   `(∃ P₁ P₂ N, IsSymmetricOneOneDesign m P₁ P₂ N) ↔ m = 2 ∨ m = 4`.
-/

set_option autoImplicit false

namespace TruthMines.SkewAndSymmetricHadamardOpenOrders

open scoped Matrix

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

private lemma sq_sum_one_cases {a b c : ℤ} (h : a * a + b * b + c * c = 1) :
    (a = 1 ∨ a = -1) ∨ a = 0 := by
  have ha : 0 ≤ a * a := mul_self_nonneg a
  have hb : 0 ≤ b * b := mul_self_nonneg b
  have hc : 0 ≤ c * c := mul_self_nonneg c
  by_contra hnot
  push Not at hnot
  have hge : 2 ≤ |a| := by
    have h0 : |a| ≠ 0 := by simpa using hnot.2
    have h1 : |a| ≠ 1 := by
      intro habs
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with rfl | rfl
      · exact hnot.1.1 rfl
      · exact hnot.1.2 rfl
    have hnn : 0 ≤ |a| := abs_nonneg a
    omega
  have hsq : 4 ≤ a * a := by
    by_cases ha0 : 0 ≤ a
    · have : 2 ≤ a := by rw [abs_of_nonneg ha0] at hge; exact hge
      nlinarith
    · have : a ≤ -2 := by rw [abs_of_neg (lt_of_not_ge ha0)] at hge; omega
      nlinarith
  linarith

private lemma signed_perm_unique_row {m : ℕ} {P : Matrix (Fin m) (Fin m) ℤ}
    (hsq : P * P = 1) (ht : P.transpose = P)
    (hvals : ∀ i j, P i j = 0 ∨ P i j = 1 ∨ P i j = -1) (i : Fin m) :
    ∃! j : Fin m, P i j ≠ 0 := by
  have hsum : ∑ j : Fin m, P i j * P i j = 1 := by
    have h := congr_fun (congr_fun hsq i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    have hji : P j i = P i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun ht i) j
    rw [hji]
  have hex : ∃ j : Fin m, P i j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ j : Fin m, P i j * P i j = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hnone j]
    linarith
  rcases hex with ⟨j₀, hj₀⟩
  refine ⟨j₀, hj₀, ?_⟩
  intro j₁ hj₁
  by_contra hne
  have hge1 : 1 ≤ P i j₀ * P i j₀ := by
    rcases hvals i j₀ with h | h | h
    · exact absurd h hj₀
    · simp [h]
    · simp [h]
  have hge2 : 1 ≤ P i j₁ * P i j₁ := by
    rcases hvals i j₁ with h | h | h
    · exact absurd h hj₁
    · simp [h]
    · simp [h]
  have hle : P i j₀ * P i j₀ + P i j₁ * P i j₁ ≤ ∑ j : Fin m, P i j * P i j := by
    have hsub : ({j₀, j₁} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => mul_self_nonneg (P i j))
    rw [Finset.sum_pair (Ne.symm hne)] at hsum_le
    exact hsum_le
  linarith

/-- **Universal Nonexistence of Symmetric `OD(4n; 1, 1, 4n - 2)` for `n > 1`:**
Every symmetric orthogonal design `OD(m; 1, 1, m - 2)` has order `m ≤ 4`. Consequently, no
symmetric `OD(4n; 1, 1, 4n - 2)` exists for any `n > 1`. -/
theorem symmetric_one_one_design_order_le_four {m : ℕ}
    {P₁ P₂ N : Matrix (Fin m) (Fin m) ℤ} (hD : IsSymmetricOneOneDesign m P₁ P₂ N) :
    m ≤ 4 := by
  have hp1_vals : ∀ i j, P₁ i j = 0 ∨ P₁ i j = 1 ∨ P₁ i j = -1 := fun i j => by
    rcases sq_sum_one_cases (hD.entries_partition i j) with h | h
    · right; exact h
    · left; exact h
  have hp2_vals : ∀ i j, P₂ i j = 0 ∨ P₂ i j = 1 ∨ P₂ i j = -1 := fun i j => by
    have h' := hD.entries_partition i j
    rw [add_comm (P₁ i j * P₁ i j)] at h'
    rcases sq_sum_one_cases h' with h | h
    · right; exact h
    · left; exact h
  have h1_ex : ∀ i : Fin m, ∃! j : Fin m, P₁ i j ≠ 0 :=
    fun i => signed_perm_unique_row hD.first_sq hD.first_symm hp1_vals i
  have h2_ex : ∀ i : Fin m, ∃! j : Fin m, P₂ i j ≠ 0 :=
    fun i => signed_perm_unique_row hD.second_sq hD.second_symm hp2_vals i
  choose τ₁ hτ₁_ne hτ₁_uniq using h1_ex
  choose τ₂ hτ₂_ne hτ₂_uniq using h2_ex
  let s₁ : Fin m → ℤ := fun i => P₁ i (τ₁ i)
  let s₂ : Fin m → ℤ := fun i => P₂ i (τ₂ i)
  have hs₁_pm : ∀ i, s₁ i = 1 ∨ s₁ i = -1 := fun i => by
    rcases hp1_vals i (τ₁ i) with h | h | h
    · exact absurd h (hτ₁_ne i)
    · left; exact h
    · right; exact h
  have hs₂_pm : ∀ i, s₂ i = 1 ∨ s₂ i = -1 := fun i => by
    rcases hp2_vals i (τ₂ i) with h | h | h
    · exact absurd h (hτ₂_ne i)
    · left; exact h
    · right; exact h
  have hτ₁_eq : ∀ i j, P₁ i j ≠ 0 ↔ j = τ₁ i := fun i j =>
    ⟨fun h => hτ₁_uniq i j h, fun h => by subst h; exact hτ₁_ne i⟩
  have hτ₂_eq : ∀ i j, P₂ i j ≠ 0 ↔ j = τ₂ i := fun i j =>
    ⟨fun h => hτ₂_uniq i j h, fun h => by subst h; exact hτ₂_ne i⟩
  have hτ₁_inv : ∀ i, τ₁ (τ₁ i) = i := fun i => by
    have hsym := congr_fun (congr_fun hD.first_symm (τ₁ i)) i
    simp only [Matrix.transpose_apply] at hsym
    exact ((hτ₁_eq (τ₁ i) i).mp (hsym ▸ hτ₁_ne i)).symm
  have hτ₂_inv : ∀ i, τ₂ (τ₂ i) = i := fun i => by
    have hsym := congr_fun (congr_fun hD.second_symm (τ₂ i)) i
    simp only [Matrix.transpose_apply] at hsym
    exact ((hτ₂_eq (τ₂ i) i).mp (hsym ▸ hτ₂_ne i)).symm
  -- Helper for evaluating (A * P₁) i j and (P₁ * A) i j
  have mul_p1_r : ∀ (A : Matrix (Fin m) (Fin m) ℤ) i j, (A * P₁) i j = A i (τ₁ j) * s₁ j := by
    intro A i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (τ₁ j)]
    · have hsym : P₁ (τ₁ j) j = s₁ j := by
        simpa [s₁] using (congr_fun (congr_fun hD.first_symm (τ₁ j)) j).symm
      rw [hsym]
    · intro k _ hkne
      have hk0 : P₁ j k = 0 := by
        by_contra hnz
        exact hkne ((hτ₁_eq j k).mp hnz)
      have hsym : P₁ k j = P₁ j k := (congr_fun (congr_fun hD.first_symm k) j).symm
      simp [hsym, hk0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have p1_mul_l : ∀ (A : Matrix (Fin m) (Fin m) ℤ) i j, (P₁ * A) i j = s₁ i * A (τ₁ i) j := by
    intro A i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (τ₁ i)]
    · intro k _ hkne
      have hk0 : P₁ i k = 0 := by
        by_contra hnz
        exact hkne ((hτ₁_eq i k).mp hnz)
      simp [hk0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have mul_p2_r : ∀ (A : Matrix (Fin m) (Fin m) ℤ) i j, (A * P₂) i j = A i (τ₂ j) * s₂ j := by
    intro A i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (τ₂ j)]
    · have hsym : P₂ (τ₂ j) j = s₂ j := by
        simpa [s₂] using (congr_fun (congr_fun hD.second_symm (τ₂ j)) j).symm
      rw [hsym]
    · intro k _ hkne
      have hk0 : P₂ j k = 0 := by
        by_contra hnz
        exact hkne ((hτ₂_eq j k).mp hnz)
      have hsym : P₂ k j = P₂ j k := (congr_fun (congr_fun hD.second_symm k) j).symm
      simp [hsym, hk0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have p2_mul_l : ∀ (A : Matrix (Fin m) (Fin m) ℤ) i j, (P₂ * A) i j = s₂ i * A (τ₂ i) j := by
    intro A i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (τ₂ i)]
    · intro k _ hkne
      have hk0 : P₂ i k = 0 := by
        by_contra hnz
        exact hkne ((hτ₂_eq i k).mp hnz)
      simp [hk0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  -- Commutation of τ₁, τ₂ and sign relation s₁(i) s₂(τ₁ i) = - s₂(i) s₁(τ₂ i)
  have hcomm_sign : ∀ i, τ₁ (τ₂ i) = τ₂ (τ₁ i) ∧ s₁ i * s₂ (τ₁ i) = -(s₂ i * s₁ (τ₂ i)) := by
    intro i
    have hanti := congr_fun (congr_fun hD.first_second_anti i) (τ₂ (τ₁ i))
    simp only [Matrix.add_apply, Matrix.zero_apply] at hanti
    rw [p1_mul_l P₂ i (τ₂ (τ₁ i)), mul_p1_r P₂ i (τ₂ (τ₁ i))] at hanti
    have h2nz : P₂ (τ₁ i) (τ₂ (τ₁ i)) = s₂ (τ₁ i) := rfl
    rw [h2nz] at hanti
    have hp2_nz : P₂ i (τ₁ (τ₂ (τ₁ i))) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, add_zero] at hanti
      rcases hs₁_pm i with ha | ha <;> rcases hs₂_pm (τ₁ i) with hb | hb <;>
        simp [ha, hb] at hanti
    have heq_idx : τ₁ (τ₂ (τ₁ i)) = τ₂ i := (hτ₂_eq i _).mp hp2_nz
    have hcomm : τ₁ (τ₂ i) = τ₂ (τ₁ i) := by
      calc τ₁ (τ₂ i) = τ₁ (τ₁ (τ₂ (τ₁ i))) := by rw [heq_idx]
        _ = τ₂ (τ₁ i) := hτ₁_inv _
    refine ⟨hcomm, ?_⟩
    have hanti2 := congr_fun (congr_fun hD.first_second_anti i) (τ₂ (τ₁ i))
    simp only [Matrix.add_apply, Matrix.zero_apply] at hanti2
    rw [p1_mul_l P₂ i (τ₂ (τ₁ i)), p2_mul_l P₁ i (τ₂ (τ₁ i))] at hanti2
    have hp1_val : P₁ (τ₂ i) (τ₂ (τ₁ i)) = s₁ (τ₂ i) := by
      rw [← hcomm]
    rw [hp1_val] at hanti2
    have hp2_val : P₂ (τ₁ i) (τ₂ (τ₁ i)) = s₂ (τ₁ i) := rfl
    rw [hp2_val] at hanti2
    linarith
  -- N(i, τ₁(τ₂ i)) = 0 for all i
  have hn_zero_comp : ∀ i, N i (τ₁ (τ₂ i)) = 0 := by
    intro i
    have h1 := congr_fun (congr_fun hD.core_first_anti i) (τ₂ i)
    simp only [Matrix.add_apply, Matrix.zero_apply] at h1
    rw [mul_p1_r N i (τ₂ i), p1_mul_l N i (τ₂ i)] at h1
    have h2 := congr_fun (congr_fun hD.core_second_anti i) (τ₁ i)
    simp only [Matrix.add_apply, Matrix.zero_apply] at h2
    rw [mul_p2_r N i (τ₁ i), p2_mul_l N i (τ₁ i)] at h2
    rw [← (hcomm_sign i).1] at h2
    have hnsym : N (τ₂ i) (τ₁ i) = N (τ₁ i) (τ₂ i) :=
      (congr_fun (congr_fun hD.core_symm (τ₂ i)) (τ₁ i)).symm
    rw [hnsym] at h2
    have hx1 : N i (τ₁ (τ₂ i)) = -(s₁ i * s₁ (τ₂ i) * N (τ₁ i) (τ₂ i)) := by
      rcases hs₁_pm (τ₂ i) with h | h <;> rw [h] at h1 ⊢ <;> linarith
    have hx2 : N i (τ₁ (τ₂ i)) = -(s₂ i * s₂ (τ₁ i) * N (τ₁ i) (τ₂ i)) := by
      rcases hs₂_pm (τ₁ i) with h | h <;> rw [h] at h2 ⊢ <;> linarith
    have hsum_sign : s₁ i * s₁ (τ₂ i) + s₂ i * s₂ (τ₁ i) = 0 := by
      have hc := (hcomm_sign i).2
      rcases hs₁_pm i with h1' | h1' <;> rcases hs₂_pm i with h2' | h2' <;>
        rw [h1', h2'] at hc ⊢ <;> linarith
    have hsumN : N i (τ₁ (τ₂ i)) + N i (τ₁ (τ₂ i)) =
        -(s₁ i * s₁ (τ₂ i) + s₂ i * s₂ (τ₁ i)) * N (τ₁ i) (τ₂ i) := by
      calc N i (τ₁ (τ₂ i)) + N i (τ₁ (τ₂ i))
          = -(s₁ i * s₁ (τ₂ i) * N (τ₁ i) (τ₂ i)) +
              -(s₂ i * s₂ (τ₁ i) * N (τ₁ i) (τ₂ i)) := congr_arg₂ (· + ·) hx1 hx2
        _ = -(s₁ i * s₁ (τ₂ i) + s₂ i * s₂ (τ₁ i)) * N (τ₁ i) (τ₂ i) := by ring
    rw [hsum_sign, neg_zero, zero_mul] at hsumN
    linarith
  -- Every i is fixed by τ₁ or τ₂
  have hfixed_or : ∀ i, τ₁ i = i ∨ τ₂ i = i := by
    intro i
    have hpart := hD.entries_partition i (τ₁ (τ₂ i))
    rw [hn_zero_comp i, zero_mul, add_zero] at hpart
    have hp1_or_hp2 : P₁ i (τ₁ (τ₂ i)) ≠ 0 ∨ P₂ i (τ₁ (τ₂ i)) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rw [hboth.1, hboth.2] at hpart
      norm_num at hpart
    rcases hp1_or_hp2 with hp1 | hp2
    · right
      have heq := (hτ₁_eq i _).mp hp1
      calc τ₂ i = τ₁ (τ₁ (τ₂ i)) := (hτ₁_inv _).symm
        _ = τ₁ (τ₁ i) := by rw [heq]
        _ = i := hτ₁_inv i
    · left
      have heq : τ₁ (τ₂ i) = τ₂ i := (hτ₂_eq i _).mp hp2
      rw [(hcomm_sign i).1] at heq
      calc τ₁ i = τ₂ (τ₂ (τ₁ i)) := (hτ₂_inv _).symm
        _ = τ₂ (τ₂ i) := by rw [heq]
        _ = i := hτ₂_inv i
  -- Bound |{i | τ₂ i = i}| ≤ 2 and |{i | τ₁ i = i}| ≤ 2
  let X₁ : Finset (Fin m) := Finset.univ.filter (fun i => τ₂ i = i)
  let X₂ : Finset (Fin m) := Finset.univ.filter (fun i => τ₁ i = i)
  have hX1_bound : ∀ i ∈ X₁, ∀ j ∈ X₁, s₂ j = s₂ i → j = i := by
    intro i hi j hj hs_eq
    have hτ2_i : τ₂ i = i := (Finset.mem_filter.mp hi).2
    have hτ2_j : τ₂ j = j := (Finset.mem_filter.mp hj).2
    have hanti := congr_fun (congr_fun hD.core_second_anti i) j
    simp only [Matrix.add_apply, Matrix.zero_apply] at hanti
    rw [mul_p2_r N i j, p2_mul_l N i j, hτ2_j, hτ2_i, hs_eq] at hanti
    have hN0 : N i j = 0 := by
      rcases hs₂_pm i with h | h <;> rw [h] at hanti <;> linarith
    have hpart := hD.entries_partition i j
    rw [hN0, zero_mul, add_zero] at hpart
    have hp12 : P₁ i j ≠ 0 ∨ P₂ i j ≠ 0 := by
      by_contra hboth; push Not at hboth; rw [hboth.1, hboth.2] at hpart; norm_num at hpart
    rcases hp12 with hp1 | hp2
    · have hj_eq : j = τ₁ i := (hτ₁_eq i j).mp hp1
      have hcontra := (hcomm_sign i).2
      rw [hτ2_i] at hcontra
      have hs1_pm_i := hs₁_pm i
      have hneg : s₂ (τ₁ i) = -(s₂ i) := by
        rcases hs1_pm_i with h | h <;> rw [h] at hcontra <;> linarith
      rw [← hj_eq] at hneg
      rcases hs₂_pm i with h | h <;> rw [h] at hneg hs_eq <;> linarith
    · rw [(hτ₂_eq i j).mp hp2, hτ2_i]
  have hX2_bound : ∀ i ∈ X₂, ∀ j ∈ X₂, s₁ j = s₁ i → j = i := by
    intro i hi j hj hs_eq
    have hτ1_i : τ₁ i = i := (Finset.mem_filter.mp hi).2
    have hτ1_j : τ₁ j = j := (Finset.mem_filter.mp hj).2
    have hanti := congr_fun (congr_fun hD.core_first_anti i) j
    simp only [Matrix.add_apply, Matrix.zero_apply] at hanti
    rw [mul_p1_r N i j, p1_mul_l N i j, hτ1_j, hτ1_i, hs_eq] at hanti
    have hN0 : N i j = 0 := by
      rcases hs₁_pm i with h | h <;> rw [h] at hanti <;> linarith
    have hpart := hD.entries_partition i j
    rw [hN0, zero_mul, add_zero] at hpart
    have hp12 : P₁ i j ≠ 0 ∨ P₂ i j ≠ 0 := by
      by_contra hboth; push Not at hboth; rw [hboth.1, hboth.2] at hpart; norm_num at hpart
    rcases hp12 with hp1 | hp2
    · rw [(hτ₁_eq i j).mp hp1, hτ1_i]
    · have hj_eq : j = τ₂ i := (hτ₂_eq i j).mp hp2
      have hcontra := (hcomm_sign i).2
      rw [hτ1_i] at hcontra
      have hneg : s₁ (τ₂ i) = -(s₁ i) := by
        rcases hs₂_pm i with h | h <;> rw [h] at hcontra <;> linarith
      rw [← hj_eq] at hneg
      rcases hs₁_pm i with h | h <;> rw [h] at hneg hs_eq <;> linarith
  have hcard1 : X₁.card ≤ 2 := by
    have hsub : X₁ ⊆ (X₁.filter (fun i => s₂ i = 1)) ∪ (X₁.filter (fun i => s₂ i = -1)) := by
      intro i hi
      rcases hs₂_pm i with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    have hle1 : (X₁.filter (fun i => s₂ i = 1)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb =>
        hX1_bound b (Finset.mem_filter.mp hb).1 a (Finset.mem_filter.mp ha).1
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hle2 : (X₁.filter (fun i => s₂ i = -1)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb =>
        hX1_bound b (Finset.mem_filter.mp hb).1 a (Finset.mem_filter.mp ha).1
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    calc X₁.card ≤ ((X₁.filter (fun i => s₂ i = 1)) ∪ (X₁.filter (fun i => s₂ i = -1))).card :=
        Finset.card_le_card hsub
      _ ≤ (X₁.filter (fun i => s₂ i = 1)).card + (X₁.filter (fun i => s₂ i = -1)).card :=
        Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add hle1 hle2
  have hcard2 : X₂.card ≤ 2 := by
    have hsub : X₂ ⊆ (X₂.filter (fun i => s₁ i = 1)) ∪ (X₂.filter (fun i => s₁ i = -1)) := by
      intro i hi
      rcases hs₁_pm i with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    have hle1 : (X₂.filter (fun i => s₁ i = 1)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb =>
        hX2_bound b (Finset.mem_filter.mp hb).1 a (Finset.mem_filter.mp ha).1
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hle2 : (X₂.filter (fun i => s₁ i = -1)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb =>
        hX2_bound b (Finset.mem_filter.mp hb).1 a (Finset.mem_filter.mp ha).1
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    calc X₂.card ≤ ((X₂.filter (fun i => s₁ i = 1)) ∪ (X₂.filter (fun i => s₁ i = -1))).card :=
        Finset.card_le_card hsub
      _ ≤ (X₂.filter (fun i => s₁ i = 1)).card + (X₂.filter (fun i => s₁ i = -1)).card :=
        Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add hle1 hle2
  have huniv : (Finset.univ : Finset (Fin m)) ⊆ X₁ ∪ X₂ := by
    intro i _
    rcases hfixed_or i with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ ≤ (X₁ ∪ X₂).card := Finset.card_le_card huniv
    _ ≤ X₁.card + X₂.card := Finset.card_union_le _ _
    _ ≤ 2 + 2 := add_le_add hcard1 hcard2

/-- Corollary: no symmetric orthogonal design `OD(4n; 1, 1, 4n - 2)` exists for any `n > 1`. -/
theorem no_symmetric_one_one_design_of_one_lt {n : ℕ} (hn : 1 < n)
    {P₁ P₂ N : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ} :
    ¬ IsSymmetricOneOneDesign (4 * n) P₁ P₂ N := by
  intro hD
  have hle := symmetric_one_one_design_order_le_four hD
  omega

/-- No symmetric orthogonal design `OD(1; 1, 1, -1)` exists (`P₁² = 1` and `P₂² = 1` violate
support disjointness at `(0, 0)`). -/
theorem not_isSymmetricOneOneDesign_one
    {P₁ P₂ N : Matrix (Fin 1) (Fin 1) ℤ} :
    ¬ IsSymmetricOneOneDesign 1 P₁ P₂ N := by
  intro hD
  have h1 : P₁ 0 0 * P₁ 0 0 = 1 := by
    have h := congr_fun (congr_fun hD.first_sq 0) 0
    simpa [Matrix.mul_apply] using h
  have h2 : P₂ 0 0 * P₂ 0 0 = 1 := by
    have h := congr_fun (congr_fun hD.second_sq 0) 0
    simpa [Matrix.mul_apply] using h
  have hp := hD.entries_partition 0 0
  have hnn : 0 ≤ N 0 0 * N 0 0 := mul_self_nonneg (N 0 0)
  linarith

/-- No symmetric orthogonal design `OD(3; 1, 1, 1)` exists: anticommutation `P₁ P₂ + P₂ P₁ = 0`
with `P₂² = I₃` forces `tr(P₁) = 0`, whose square is even, whereas `P₁² = I₃` and `P₁ᵀ = P₁`
force `∑ᵢ (P₁ i i)² = 3 - 2((P₁ 0 1)² + (P₁ 0 2)² + (P₁ 1 2)²)` to be odd. -/
theorem not_isSymmetricOneOneDesign_three
    {P₁ P₂ N : Matrix (Fin 3) (Fin 3) ℤ} :
    ¬ IsSymmetricOneOneDesign 3 P₁ P₂ N := by
  intro hD
  have hconj : P₁ + P₂ * P₁ * P₂ = 0 := by
    calc
      P₁ + P₂ * P₁ * P₂ = P₁ * (P₂ * P₂) + (P₂ * P₁) * P₂ := by
        rw [hD.second_sq, Matrix.mul_one]
      _ = (P₁ * P₂ + P₂ * P₁) * P₂ := by rw [add_mul, ← Matrix.mul_assoc]
      _ = 0 := by rw [hD.first_second_anti, zero_mul]
  have ha0 : (P₁ + P₂ * P₁ * P₂) 0 0 = 0 := congr_fun (congr_fun hconj 0) 0
  have ha1 : (P₁ + P₂ * P₁ * P₂) 1 1 = 0 := congr_fun (congr_fun hconj 1) 1
  have ha2 : (P₁ + P₂ * P₁ * P₂) 2 2 = 0 := congr_fun (congr_fun hconj 2) 2
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three] at ha0 ha1 ha2
  have hb00 := congr_fun (congr_fun hD.second_sq 0) 0
  have hb11 := congr_fun (congr_fun hD.second_sq 1) 1
  have hb22 := congr_fun (congr_fun hD.second_sq 2) 2
  have hb01 := congr_fun (congr_fun hD.second_sq 0) 1
  have hb02 := congr_fun (congr_fun hD.second_sq 0) 2
  have hb12 := congr_fun (congr_fun hD.second_sq 1) 2
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] at hb00 hb11 hb22 hb01 hb02 hb12
  have hs2_10 : P₂ 1 0 = P₂ 0 1 := by
    have := congr_fun (congr_fun hD.second_symm 0) 1; simpa using this
  have hs2_20 : P₂ 2 0 = P₂ 0 2 := by
    have := congr_fun (congr_fun hD.second_symm 0) 2; simpa using this
  have hs2_21 : P₂ 2 1 = P₂ 1 2 := by
    have := congr_fun (congr_fun hD.second_symm 1) 2; simpa using this
  have hs1_10 : P₁ 1 0 = P₁ 0 1 := by
    have := congr_fun (congr_fun hD.first_symm 0) 1; simpa using this
  have hs1_20 : P₁ 2 0 = P₁ 0 2 := by
    have := congr_fun (congr_fun hD.first_symm 0) 2; simpa using this
  have hs1_21 : P₁ 2 1 = P₁ 1 2 := by
    have := congr_fun (congr_fun hD.first_symm 1) 2; simpa using this
  have h01_ne : (0 : Fin 3) ≠ 1 := by decide
  have h02_ne : (0 : Fin 3) ≠ 2 := by decide
  have h12_ne : (1 : Fin 3) ≠ 2 := by decide
  simp only [hs2_10, hs2_20, hs2_21, hs1_10, hs1_20, hs1_21, h01_ne, h02_ne, h12_ne, ↓reduceIte]
    at ha0 ha1 ha2 hb00 hb11 hb22 hb01 hb02 hb12
  have htr_twice : 2 * (P₁ 0 0 + P₁ 1 1 + P₁ 2 2) = 0 := by
    have hident :
        2 * (P₁ 0 0 + P₁ 1 1 + P₁ 2 2) =
          ((P₁ 0 0 +
              ((P₂ 0 0 * P₁ 0 0 + P₂ 0 1 * P₁ 0 1 + P₂ 0 2 * P₁ 0 2) * P₂ 0 0 +
               (P₂ 0 0 * P₁ 0 1 + P₂ 0 1 * P₁ 1 1 + P₂ 0 2 * P₁ 1 2) * P₂ 0 1 +
               (P₂ 0 0 * P₁ 0 2 + P₂ 0 1 * P₁ 1 2 + P₂ 0 2 * P₁ 2 2) * P₂ 0 2)) +
           (P₁ 1 1 +
              ((P₂ 0 1 * P₁ 0 0 + P₂ 1 1 * P₁ 0 1 + P₂ 1 2 * P₁ 0 2) * P₂ 0 1 +
               (P₂ 0 1 * P₁ 0 1 + P₂ 1 1 * P₁ 1 1 + P₂ 1 2 * P₁ 1 2) * P₂ 1 1 +
               (P₂ 0 1 * P₁ 0 2 + P₂ 1 1 * P₁ 1 2 + P₂ 1 2 * P₁ 2 2) * P₂ 1 2)) +
           (P₁ 2 2 +
              ((P₂ 0 2 * P₁ 0 0 + P₂ 1 2 * P₁ 0 1 + P₂ 2 2 * P₁ 0 2) * P₂ 0 2 +
               (P₂ 0 2 * P₁ 0 1 + P₂ 1 2 * P₁ 1 1 + P₂ 2 2 * P₁ 1 2) * P₂ 1 2 +
               (P₂ 0 2 * P₁ 0 2 + P₂ 1 2 * P₁ 1 2 + P₂ 2 2 * P₁ 2 2) * P₂ 2 2))) -
          (P₁ 0 0 * ((P₂ 0 0 * P₂ 0 0 + P₂ 0 1 * P₂ 0 1 + P₂ 0 2 * P₂ 0 2) - 1) +
           P₁ 1 1 * ((P₂ 0 1 * P₂ 0 1 + P₂ 1 1 * P₂ 1 1 + P₂ 1 2 * P₂ 1 2) - 1) +
           P₁ 2 2 * ((P₂ 0 2 * P₂ 0 2 + P₂ 1 2 * P₂ 1 2 + P₂ 2 2 * P₂ 2 2) - 1) +
           2 * P₁ 0 1 * (P₂ 0 0 * P₂ 0 1 + P₂ 0 1 * P₂ 1 1 + P₂ 0 2 * P₂ 1 2) +
           2 * P₁ 0 2 * (P₂ 0 0 * P₂ 0 2 + P₂ 0 1 * P₂ 1 2 + P₂ 0 2 * P₂ 2 2) +
           2 * P₁ 1 2 * (P₂ 0 1 * P₂ 0 2 + P₂ 1 1 * P₂ 1 2 + P₂ 1 2 * P₂ 2 2)) := by
      ring
    rw [ha0, ha1, ha2, hb00, hb11, hb22, hb01, hb02, hb12] at hident
    linarith
  have htr : P₁ 0 0 + P₁ 1 1 + P₁ 2 2 = 0 := by omega
  have hf00 := congr_fun (congr_fun hD.first_sq 0) 0
  have hf11 := congr_fun (congr_fun hD.first_sq 1) 1
  have hf22 := congr_fun (congr_fun hD.first_sq 2) 2
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
    hs1_10, hs1_20, hs1_21, ↓reduceIte] at hf00 hf11 hf22
  have hparity :
      2 * (P₁ 0 0 * P₁ 1 1 + P₁ 0 0 * P₁ 2 2 + P₁ 1 1 * P₁ 2 2 -
        P₁ 0 1 * P₁ 0 1 - P₁ 0 2 * P₁ 0 2 - P₁ 1 2 * P₁ 1 2) = -3 := by
    have hsq0 : (P₁ 0 0 + P₁ 1 1 + P₁ 2 2) * (P₁ 0 0 + P₁ 1 1 + P₁ 2 2) = 0 := by
      rw [htr]; ring
    linarith
  omega

/-- Explicit symmetric `OD(2; 1, 1, 0)` realization (`P₁ = [[0, 1], [1, 0]]`,
`P₂ = [[1, 0], [0, -1]]`, `N = 0`). -/
theorem symmetricOneOneDesign_two_exists :
    ∃ P₁ P₂ N : Matrix (Fin 2) (Fin 2) ℤ, IsSymmetricOneOneDesign 2 P₁ P₂ N := by
  let P₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
  let P₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]
  let N : Matrix (Fin 2) (Fin 2) ℤ := 0
  refine ⟨P₁, P₂, N, by decide, by decide, by decide, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit symmetric `OD(4; 1, 1, 2)` realization. -/
theorem symmetricOneOneDesign_four_exists :
    ∃ P₁ P₂ N : Matrix (Fin 4) (Fin 4) ℤ, IsSymmetricOneOneDesign 4 P₁ P₂ N := by
  let P₁ : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]
  let P₂ : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]
  let N : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![0, 0, 1, -1], ![0, 0, 1, 1], ![1, 1, 0, 0], ![-1, 1, 0, 0]]
  refine ⟨P₁, P₂, N, by decide, by decide, by decide, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Complete Classification of Symmetric Orthogonal Designs `OD(m; 1, 1, m - 2)`**:
for every positive integer `m ≥ 1`, a symmetric orthogonal design `OD(m; 1, 1, m - 2)` over
`{0, 1, -1}` exists if and only if `m = 2` or `m = 4`. -/
theorem symmetric_one_one_design_exists_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ P₁ P₂ N : Matrix (Fin m) (Fin m) ℤ, IsSymmetricOneOneDesign m P₁ P₂ N) ↔
      (m = 2 ∨ m = 4) := by
  constructor
  · rintro ⟨P₁, P₂, N, hD⟩
    have hle : m ≤ 4 := symmetric_one_one_design_order_le_four hD
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact False.elim (not_isSymmetricOneOneDesign_one hD)
    · exact Or.inl rfl
    · exact False.elim (not_isSymmetricOneOneDesign_three hD)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact symmetricOneOneDesign_two_exists
    · exact symmetricOneOneDesign_four_exists

end TruthMines.SkewAndSymmetricHadamardOpenOrders

module

public import TruthMines.Results.SymplecticSpinor.Envelope
public import TruthMines.Results.SymmetricTensor.Weights

/-! # Six-character window and sixth-moment character expansions -/

noncomputable section

namespace TruthMines.Results.SymplecticSpinor

open Finset SymmetricTensor

public lemma sixth_weight {ι : Type} (a : ι → ℝ) :
    a ^ 6 = 5 + 9 * U a 1 + 5 * U a 2 + U a 3 := by
  funext j
  simp [U, V]
  ring

public lemma twelfth_weight {ι : Type} (a : ι → ℝ) :
    a ^ 12 = 132 + 297 * U a 1 + 275 * U a 2 + 154 * U a 3 +
      54 * U a 4 + 11 * U a 5 + U a 6 := by
  funext j
  simp [U, V]
  ring

public lemma sixth_expansion_one {ι : Type} (a : ι → ℝ) :
    4 * (a ^ 6 * P 1 a) - 9 * a ^ 6 =
      11 + 31 * U a 1 + 35 * U a 2 + 19 * U a 3 + 4 * U a 4 := by
  funext j
  simp [P, U, V]
  ring

public lemma sixth_expansion_ge_two {ι : Type} (a : ι → ℝ) {m : ℕ} (hm : 2 ≤ m) :
    4 * (a ^ 6 * P m a) - 9 * a ^ 6 =
      256 * P m a - 221 - 137 * U a 1 - 53 * U a 2 - 9 * U a 3 -
      4 * U a (m - 2) - 28 * U a (m - 1) - 88 * U a m +
      88 * U a (m + 1) + 28 * U a (m + 2) + 4 * U a (m + 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have h2 : a ^ 2 = 1 + U a 1 := by
    funext j; simp [U, V, sq]
  have h6 := sixth_weight a
  have hs1 : a ^ 2 * P (n + 2) a =
      4 * P (n + 2) a - 2 - U a (n + 2) + U a (n + 3) := times_square a (n + 2)
  have hs2 : a ^ 4 * P (n + 2) a =
      16 * P (n + 2) a - 10 - 2 * U a 1 - U a (n + 1) - 5 * U a (n + 2) +
      5 * U a (n + 3) + U a (n + 4) := by
    calc a ^ 4 * P (n + 2) a
        = a ^ 2 * (a ^ 2 * P (n + 2) a) := by ring
      _ = a ^ 2 * (4 * P (n + 2) a - 2 - U a (n + 2) + U a (n + 3)) := by rw [hs1]
      _ = 4 * (a ^ 2 * P (n + 2) a) - 2 * a ^ 2 -
          a ^ 2 * U a ((n + 1) + 1) + a ^ 2 * U a ((n + 2) + 1) := by ring
      _ = 16 * P (n + 2) a - 10 - 2 * U a 1 - U a (n + 1) - 5 * U a (n + 2) +
          5 * U a (n + 3) + U a (n + 4) := by
        rw [hs1, next a (n + 1), next a (n + 2), h2]
        ring
  have hs3 : a ^ 6 * P (n + 2) a =
      64 * P (n + 2) a - 44 - 14 * U a 1 - 2 * U a 2 - U a n -
      7 * U a (n + 1) - 22 * U a (n + 2) + 22 * U a (n + 3) +
      7 * U a (n + 4) + U a (n + 5) := by
    calc a ^ 6 * P (n + 2) a
        = a ^ 2 * (a ^ 4 * P (n + 2) a) := by ring
      _ = a ^ 2 * (16 * P (n + 2) a - 10 - 2 * U a 1 - U a (n + 1) -
          5 * U a (n + 2) + 5 * U a (n + 3) + U a (n + 4)) := by rw [hs2]
      _ = 16 * (a ^ 2 * P (n + 2) a) - 10 * a ^ 2 - 2 * (a ^ 2 * U a (0 + 1)) -
          a ^ 2 * U a (n + 1) - 5 * (a ^ 2 * U a ((n + 1) + 1)) +
          5 * (a ^ 2 * U a ((n + 2) + 1)) + a ^ 2 * U a ((n + 3) + 1) := by ring
      _ = 64 * P (n + 2) a - 44 - 14 * U a 1 - 2 * U a 2 - U a n -
          7 * U a (n + 1) - 22 * U a (n + 2) + 22 * U a (n + 3) +
          7 * U a (n + 4) + U a (n + 5) := by
        rw [hs1, next a 0, next a n, next a (n + 1), next a (n + 2), next a (n + 3),
          U_zero, h2]
        ring
  have hsub2 : n + 2 - 2 = n := by omega
  have hsub1 : n + 2 - 1 = n + 1 := by omega
  rw [hsub2, hsub1, hs3, h6]
  ring

section Window

variable {ι : Type} {a : ι → ℝ} {m : ℕ} {ε : ℝ} {E : (ι → ℝ) →ₗ[ℝ] ℝ}

@[expose] public def Upper14 (E : (ι → ℝ) →ₗ[ℝ] ℝ) (m : ℕ) (a : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ k ≤ 2 * m + 14, E (U a k) ≤ (if k = 0 then 1 else 0) + ε

public lemma Upper14.toUpper (h : Upper14 E m a ε) : Upper E m a ε :=
  fun k hk => h k (by omega)

private lemma interval_cap14 {k d : ℕ} :
    ∑ j ∈ range (k + 1), ((if d + j = 0 then (1 : ℝ) else 0) + ε) =
      (if d = 0 then 1 else 0) + (k + 1 : ℝ) * ε := by
  rw [sum_add_distrib, sum_range_succ', sum_const, card_range, nsmul_eq_mul]
  simp

private lemma at_gap14 (h : Upper14 E m a ε) (i d : ℕ) (hmax : 2 * i + d ≤ 2 * m + 14) :
    E (U a i * U a (i + d)) ≤ (if d = 0 then 1 else 0) + (2 * i + 1 : ℝ) * ε := by
  rw [even_product, map_sum]
  have hh := interval_cap14 (ε := ε) (k := 2 * i) (d := d)
  push_cast at hh
  refine le_trans ?_ hh.le
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  exact h _ (by omega)

public lemma product_bound14 (h : Upper14 E m a ε) (hε : 0 ≤ ε)
    (i j : ℕ) (hmax : i + j ≤ 2 * m + 14) :
    E (U a i * U a j) ≤ (if j = i then 1 else 0) + (2 * i + 1 : ℝ) * ε := by
  rcases le_total i j with hij | hji
  · have h' := at_gap14 h i (j - i) (by omega)
    rw [Nat.add_sub_of_le hij, if_congr (show (j - i = 0) ↔ j = i by omega) rfl rfl] at h'
    exact h'
  have h' := at_gap14 h j (i - j) (by omega)
  have he : (i - j = 0) ↔ j = i := by omega
  rw [Nat.add_sub_of_le hji, mul_comm, if_congr he rfl rfl] at h'
  refine h'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hε))
  gcongr

public lemma covered_triple (h : Upper14 E m a ε) {i d : ℕ} (hd : d ≤ m + 1)
    (hlo : m + 3 ≤ 2 * i + d) (hmax : 2 * i + d ≤ 2 * m + 14) (hε : 0 ≤ ε) :
    E (U a i * U a (i + d)) ≤ (if d = 0 then 1 else 0) + (2 * i + 1 : ℝ) * ε +
      (E (U a (m + 1)) + E (U a (m + 2)) + E (U a (m + 3))) := by
  let cost := fun j : ℕ => (if d + j = 0 then (1 : ℝ) else 0) + ε - E (U a (d + j))
  let k := m + 1 - d
  have hk1 : d + k = m + 1 := by unfold k; omega
  have hk2 : d + (k + 1) = m + 2 := by omega
  have hk3 : d + (k + 2) = m + 3 := by omega
  have sub : ({k, k + 1, k + 2} : Finset ℕ) ⊆ range (2 * i + 1) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rw [mem_range]
    omega
  have hp : ∑ j ∈ ({k, k + 1, k + 2} : Finset ℕ), cost j ≤
      ∑ j ∈ range (2 * i + 1), cost j := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro j hj _
    rw [mem_range] at hj
    exact sub_nonneg.mpr (h _ (by omega))
  have hmem1 : k ∉ ({k + 1, k + 2} : Finset ℕ) := by simp
  have hmem2 : k + 1 ∉ ({k + 2} : Finset ℕ) := by simp
  rw [sum_insert hmem1, sum_insert hmem2, sum_singleton] at hp
  unfold cost at hp
  rw [sum_sub_distrib, interval_cap14, hk1, hk2, hk3,
    ite_eq_right (by omega : m + 1 ≠ 0), ite_eq_right (by omega : m + 2 ≠ 0),
    ite_eq_right (by omega : m + 3 ≠ 0)] at hp
  push_cast at hp
  rw [even_product, map_sum]
  linarith only [hp, hε]

private lemma small_triple (h : Upper14 E m a ε) (hε : 0 ≤ ε) (p d : ℕ)
    (hp : 2 ≤ p) (hd : d ≤ 2) (hk : p + d ≤ 7) (hm : 1 ≤ m) :
    E (U a (m + p) * U a (m + (p + d))) ≤ (if d = 0 then 1 else 0) +
      15 * ((m + 1 : ℝ) * ε) +
      (E (U a (m + 1)) + E (U a (m + 2)) + E (U a (m + 3))) := by
  rw [← Nat.add_assoc]
  have hx := covered_triple h (d := d) (i := m + p) (by omega) (by omega) (by omega) hε
  have he : (2 * ((m + p : ℕ) : ℝ) + 1) ≤ 15 * (m + 1 : ℝ) := by
    have hl : (p : ℝ) ≤ 7 := by exact_mod_cast le_trans (Nat.le_add_right _ _) hk
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← mul_assoc]
  exact hx.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hε)) le_rfl)

private lemma corner_triple (h : Upper14 E m a ε) (hε : 0 ≤ ε) (p d : ℕ)
    (hd : 1 ≤ d) (hk : p + (p + d) ≤ 14) :
    E (U a (m + p) * U a (m + (p + d))) ≤ 15 * ((m + 1 : ℝ) * ε) := by
  have hx := product_bound14 h hε (m + p) (m + (p + d)) (by omega)
  rw [ite_eq_right (by omega : m + (p + d) ≠ m + p), zero_add] at hx
  have he : (2 * ((m + p : ℕ) : ℝ) + 1) ≤ 15 * (m + 1 : ℝ) := by
    have hl : (p : ℝ) ≤ 7 := by
      have : p ≤ 7 := by omega
      exact_mod_cast this
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_right he hε)

/-- Of 36 ordered pairs in the square of six consecutive characters, 24 cover
all three high endpoint characters `m+1, m+2, m+3` simultaneously. -/
public lemma high_triple (h : Upper14 E m a ε) (hε : 0 ≤ ε)
    (hp : Positive E) (hm : 1 ≤ m) :
    0 ≤ 6 + 540 * ((m + 1 : ℝ) * ε) +
      24 * (E (U a (m + 1)) + E (U a (m + 2)) + E (U a (m + 3))) := by
  let u₂ := U a (m + 2)
  let u₃ := U a (m + 3)
  let u₄ := U a (m + 4)
  let u₅ := U a (m + 5)
  let u₆ := U a (m + 6)
  let u₇ := U a (m + 7)
  have hn := hp ((u₂ + u₃ + u₄ + u₅ + u₆ + u₇) * (u₂ + u₃ + u₄ + u₅ + u₆ + u₇))
    (fun j => mul_self_nonneg _)
  have he : (u₂ + u₃ + u₄ + u₅ + u₆ + u₇) * (u₂ + u₃ + u₄ + u₅ + u₆ + u₇) =
      (u₂ * u₂ + u₃ * u₃ + u₄ * u₄ + u₅ * u₅ + u₆ * u₆ + u₇ * u₇) +
      2 * (u₂ * u₃ + u₃ * u₄ + u₄ * u₅ + u₅ * u₆ + u₆ * u₇) +
      2 * (u₂ * u₄ + u₃ * u₅ + u₄ * u₆ + u₅ * u₇) +
      2 * (u₂ * u₅ + u₃ * u₆ + u₄ * u₇ + u₂ * u₆ + u₃ * u₇ + u₂ * u₇) := by ring
  rw [he] at hn
  simp only [map_add, map_num, u₂, u₃, u₄, u₅, u₆, u₇] at hn
  have d2 := small_triple h hε 2 0 (by decide) (by decide) (by decide) hm
  have d3 := small_triple h hε 3 0 (by decide) (by decide) (by decide) hm
  have d4 := small_triple h hε 4 0 (by decide) (by decide) (by decide) hm
  have d5 := small_triple h hε 5 0 (by decide) (by decide) (by decide) hm
  have d6 := small_triple h hε 6 0 (by decide) (by decide) (by decide) hm
  have d7 := small_triple h hε 7 0 (by decide) (by decide) (by decide) hm
  have s23 := small_triple h hε 2 1 (by decide) (by decide) (by decide) hm
  have s34 := small_triple h hε 3 1 (by decide) (by decide) (by decide) hm
  have s45 := small_triple h hε 4 1 (by decide) (by decide) (by decide) hm
  have s56 := small_triple h hε 5 1 (by decide) (by decide) (by decide) hm
  have s67 := small_triple h hε 6 1 (by decide) (by decide) (by decide) hm
  have s24 := small_triple h hε 2 2 (by decide) (by decide) (by decide) hm
  have s35 := small_triple h hε 3 2 (by decide) (by decide) (by decide) hm
  have s46 := small_triple h hε 4 2 (by decide) (by decide) (by decide) hm
  have s57 := small_triple h hε 5 2 (by decide) (by decide) (by decide) hm
  have c25 := corner_triple h hε 2 3 (by decide) (by decide)
  have c36 := corner_triple h hε 3 3 (by decide) (by decide)
  have c47 := corner_triple h hε 4 3 (by decide) (by decide)
  have c26 := corner_triple h hε 2 4 (by decide) (by decide)
  have c37 := corner_triple h hε 3 4 (by decide) (by decide)
  have c27 := corner_triple h hε 2 5 (by decide) (by decide)
  norm_num at d2 d3 d4 d5 d6 d7 s23 s34 s45 s56 s67 s24 s35 s46 s57
  linarith only [hn, d2, d3, d4, d5, d6, d7, s23, s34, s45, s56, s67,
    s24, s35, s46, s57, c25, c36, c47, c26, c37, c27]

end Window

end TruthMines.Results.SymplecticSpinor

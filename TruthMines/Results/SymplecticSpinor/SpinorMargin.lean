module

public import TruthMines.Results.SymplecticSpinor.SpinorWindow

/-! # Weighted sixth-moment and twelfth-moment bounds and strict pole margin -/

noncomputable section

namespace TruthMines.Results.SymplecticSpinor

open Finset SymmetricTensor

variable {ι : Type} {a s₁ s₂ z : ι → ℝ} {m : ℕ} {ε : ℝ}
  {E : (ι → ℝ) →ₗ[ℝ] ℝ}

@[expose] public def MixedSpinor (E : (ι → ℝ) →ₗ[ℝ] ℝ) (m : ℕ)
    (a s₁ s₂ : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ k ≤ m + 3, E (exterior s₁ s₂ * U a k) ≤ ε

private lemma mixed_spinor_gap (h : MixedSpinor E m a s₁ s₂ ε) (i d : ℕ)
    (hh : 2 * i + d ≤ m + 3) :
    E (exterior s₁ s₂ * (U a i * U a (i + d))) ≤ (2 * i + 1 : ℝ) * ε := by
  rw [even_product, mul_sum, map_sum]
  have he := sum_le_card_nsmul (range (2 * i + 1))
    (fun j => E (exterior s₁ s₂ * U a (d + j))) ε
    (fun j hj => h _ (by rw [mem_range] at hj; omega))
  rw [nsmul_eq_mul, card_range] at he
  push_cast at he
  exact he

private lemma mixed_spinor_pair (h : MixedSpinor E m a s₁ s₂ ε) (hε : 0 ≤ ε)
    (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ m) :
    E (exterior s₁ s₂ * (U a i * U a j)) ≤ 7 * ε := by
  rcases le_total i j with h' | h'
  · have hh := mixed_spinor_gap h i (j - i) (by omega)
    rw [Nat.add_sub_of_le h'] at hh
    have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hε)
  have hh := mixed_spinor_gap h j (i - j) (by omega)
  rw [Nat.add_sub_of_le h', mul_comm (U a j)] at hh
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast (h'.trans hi)
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hε)

private lemma mixed_spinor_mean (h : MixedSpinor E m a s₁ s₂ ε) (hε : 0 ≤ ε)
    (i : ℕ) (hi : i ≤ 3) :
    E (exterior s₁ s₂ * (U a i * P m a)) ≤ 7 * ((m + 1 : ℝ) * ε) := by
  rw [square_trace, mul_sum, mul_sum, map_sum]
  have he := sum_le_card_nsmul (range (m + 1))
    (fun j => E (exterior s₁ s₂ * (U a i * U a j))) (7 * ε)
    (fun j hj => mixed_spinor_pair h hε i j hi (by rw [mem_range] at hj; omega))
  rw [nsmul_eq_mul, card_range] at he
  push_cast at he
  linarith only [he]

public lemma mixed_spinor_weight (h : MixedSpinor E m a s₁ s₂ ε) (hε : 0 ≤ ε) :
    E (a ^ 6 * P m a * exterior s₁ s₂) ≤ 140 * ((m + 1 : ℝ) * ε) := by
  have he : a ^ 6 * P m a * exterior s₁ s₂ =
      5 * (exterior s₁ s₂ * (U a 0 * P m a)) +
      9 * (exterior s₁ s₂ * (U a 1 * P m a)) +
      5 * (exterior s₁ s₂ * (U a 2 * P m a)) +
      exterior s₁ s₂ * (U a 3 * P m a) := by
    rw [sixth_weight, U_zero]
    ring
  rw [he]
  simp only [map_add, map_num]
  linarith only [mixed_spinor_mean h hε 0 (by decide),
    mixed_spinor_mean h hε 1 (by decide),
    mixed_spinor_mean h hε 2 (by decide),
    mixed_spinor_mean h hε 3 (by decide)]

private lemma pair_mean14 (h : Upper14 E m a ε) (hε : 0 ≤ ε)
    (i : ℕ) (hi : i ≤ 6) :
    E (P m a * U a i) ≤ 1 + 13 * ((m + 1 : ℝ) * ε) := by
  rw [mul_comm, square_trace, mul_sum, map_sum]
  have hu : (∑ j ∈ range (m + 1), E (U a i * U a j)) ≤
      ∑ j ∈ range (m + 1), ((if j = i then 1 else 0) + (2 * i + 1 : ℝ) * ε) := by
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    exact product_bound14 h hε _ _ (by omega)
  refine hu.trans ?_
  rw [sum_add_distrib, sum_ite_eq' _ _ (fun _ => (1 : ℝ)), sum_const,
    card_range, nsmul_eq_mul]
  push_cast
  have hi' : (i : ℝ) ≤ 6 := by exact_mod_cast hi
  have hp := mul_le_mul_of_nonneg_right (show (2 * i + 1 : ℝ) ≤ 13 by linarith)
    (show 0 ≤ (m + 1 : ℝ) * ε by positivity)
  split <;> linarith only [hp]

public lemma twelfth_mean (h : Upper14 E m a ε) (hε : 0 ≤ ε) :
    E (a ^ 12 * P m a) ≤ 924 + 12012 * ((m + 1 : ℝ) * ε) := by
  have he : a ^ 12 * P m a =
      132 * (P m a * U a 0) + 297 * (P m a * U a 1) +
      275 * (P m a * U a 2) + 154 * (P m a * U a 3) +
      54 * (P m a * U a 4) + 11 * (P m a * U a 5) + P m a * U a 6 := by
    rw [twelfth_weight, U_zero]
    ring
  rw [he]
  simp only [map_add, map_num]
  linarith only [pair_mean14 h hε 0 (by decide), pair_mean14 h hε 1 (by decide),
    pair_mean14 h hε 2 (by decide), pair_mean14 h hε 3 (by decide),
    pair_mean14 h hε 4 (by decide), pair_mean14 h hε 5 (by decide),
    pair_mean14 h hε 6 (by decide)]

public lemma corrected_six (h : Upper14 E m a ε) (hε : 0 ≤ ε)
    (hp : Positive E) (hm : 1 ≤ m) :
    2097152 * E (P m a) - 3 * E (4 * (a ^ 6 * P m a) - 9 * a ^ 6) ≤
      2097152 - 27 / 4 + 2110000 * ((m + 1 : ℝ) * ε) := by
  have hh := high_triple h hε hp hm
  have hmean := P_bound h.toUpper
  have ht : ε ≤ ((m : ℝ) + 1) * ε := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hu₀ := h 0 (by omega)
  have hu₁ := h 1 (by omega)
  have hu₂ := h 2 (by omega)
  have hu₃ := h 3 (by omega)
  have hu₄ := h 4 (by omega)
  norm_num at hu₀ hu₁ hu₂ hu₃ hu₄
  by_cases hm1 : m = 1
  · subst hm1
    have hp1 : P 1 a = U a 0 + U a 1 := by
      rw [square_trace]
      simp [Finset.sum_range_succ]
    have hexp : 4 * (a ^ 6 * P 1 a) - 9 * a ^ 6 =
        31 * P 1 a - 20 * U a 0 + 35 * U a 2 + 19 * U a 3 + 4 * U a 4 := by
      rw [sixth_expansion_one, hp1, U_zero]
      ring
    rw [hexp]
    simp only [map_sub, map_add, map_num]
    norm_num at hh hmean ht ⊢
    linarith only [hh, hmean, hu₀, hu₃, hu₄, hε]
  have hm2 : 2 ≤ m := by omega
  have hid221 : (221 : ι → ℝ) = 221 * U a 0 := by rw [U_zero, mul_one]
  rw [sixth_expansion_ge_two a hm2, hid221]
  have htop2 := h (m + 2) (by omega)
  have htop3 := h (m + 3) (by omega)
  have hm0 := h m (by omega)
  have hm_1 := h (m - 1) (by omega)
  rw [ite_eq_right (by omega : m + 2 ≠ 0)] at htop2
  rw [ite_eq_right (by omega : m + 3 ≠ 0)] at htop3
  rw [ite_eq_right (by omega : m ≠ 0)] at hm0
  rw [ite_eq_right (by omega : m - 1 ≠ 0)] at hm_1
  have hm_2 : E (U a (m - 2)) ≤ 1 + ε := by
    have hraw := h (m - 2) (by omega)
    by_cases hz : m - 2 = 0
    · simpa [hz] using hraw
    · rw [ite_eq_right hz] at hraw
      linarith
  simp only [map_sub, map_add, map_num]
  linarith only [hh, hmean, hu₀, hu₁, hu₂, hu₃, hm_2, hm_1, hm0, htop2, htop3, ht, hε]

public lemma incompatible_spinor (h : Upper14 E m a ε) (hε : 0 ≤ ε)
    (hsize : ((m : ℝ) + 1) * ε = 1 / 1000000000)
    (hp : Positive E) (hm : 1 ≤ m) (hmix : MixedSpinor E m a s₁ s₂ ε)
    (hs : ∀ j, |s₁ j| ≤ 2 ∧ |s₂ j| ≤ 2)
    (hint : ∀ j, z j ^ 2 ≤ P m a j * spinorSq s₁ s₂ j)
    (hQ : E (spinorSq s₁ s₂) ≤ 1 + 1 / 1000000000)
    (hz : E z ≤ -(999999 / 1000000)) : False := by
  have hpos : 0 ≤ E ((2097152 : ℝ) • (P m a + spinorSq s₁ s₂ + (2 : ℝ) • z) +
      (8 : ℝ) • (a ^ 6 * P m a * exterior s₁ s₂) -
      (3 : ℝ) • (4 * (a ^ 6 * P m a) - 9 * a ^ 6) +
      (81 / 32768 : ℝ) • (a ^ 12 * P m a)) := by
    apply hp
    intro j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.ofNat_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [local_spinor_six hs hint j]
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hpos
  have hcs := corrected_six h hε hp hm
  rw [map_sub] at hcs
  linarith only [hpos, mixed_spinor_weight hmix hε, twelfth_mean h hε,
    hcs, hsize, hQ, hz]

end TruthMines.Results.SymplecticSpinor

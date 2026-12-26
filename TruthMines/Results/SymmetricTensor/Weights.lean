module

public import TruthMines.Results.SymmetricTensor.Window

/-! # Bounding the weighted moments with their full degree dependence -/

noncomputable section

namespace TruthMines.Results.SymmetricTensor

open Finset

variable {ι : Type} {a b c : ι → ℝ} {m : ℕ} {ε : ℝ} {E : (ι → ℝ) →ₗ[ℝ] ℝ}

public lemma map_num (n : ℕ) [n.AtLeastTwo] (X : ι → ℝ) :
    E (ofNat(n)*X) = ofNat(n)*E X := by
  rw [← Nat.cast_ofNat (n := n) (R := ι → ℝ), ← Nat.cast_ofNat (n := n) (R := ℝ)]
  simpa only [nsmul_eq_mul] using map_nsmul E (ofNat(n) : ℕ) X

@[expose] public def Mixed (E : (ι → ℝ) →ₗ[ℝ] ℝ) (m : ℕ)
    (a b c : ι → ℝ) (ε : ℝ) :=
  ∀ k ≤ m+2, E (A b c * U a k) ≤ ε

private lemma mixed_gap (h : Mixed E m a b c ε) (i d : ℕ) (hh : 2*i+d ≤ m+2) :
    E (A b c * (U a i * U a (i+d))) ≤ (2*i+1:ℝ)*ε := by
  rw [even_product,mul_sum,map_sum]
  have he := sum_le_card_nsmul (range (2*i+1)) (fun j => E (A b c * U a (d+j))) ε
    (fun j hj => h _ (by rw [mem_range] at hj; omega))
  rw [nsmul_eq_mul,card_range] at he
  push_cast at he
  exact he

private lemma mixed_pair (h : Mixed E m a b c ε) (hε : 0 ≤ ε) (i j : ℕ)
    (hi : i ≤ 2) (hj : j ≤ m) :
    E (A b c * (U a i * U a j)) ≤ 5*ε := by
  rcases le_total i j with h'|h'
  · have hh := mixed_gap h i (j-i) (by omega)
    rw [Nat.add_sub_of_le h'] at hh
    have hi' : (i : ℝ) ≤ 2 := by exact_mod_cast hi
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hε)
  have hh := mixed_gap h j (i-j) (by omega)
  rw [Nat.add_sub_of_le h',mul_comm (U a j)] at hh
  have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast (h'.trans hi)
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hε)

private lemma mixed_mean (h : Mixed E m a b c ε) (hε : 0 ≤ ε) (i : ℕ) (hi : i ≤ 2) :
    E (A b c * (U a i * P m a)) ≤ 5*((m+1:ℝ)*ε) := by
  rw [square_trace,mul_sum,mul_sum,map_sum]
  have he := sum_le_card_nsmul (range (m+1)) (fun j => E (A b c * (U a i * U a j))) (5*ε)
    (fun j hj => mixed_pair h hε i j hi (by rw [mem_range] at hj; omega))
  rw [nsmul_eq_mul,card_range] at he
  push_cast at he
  linarith only [he]

public lemma mixed_weight (h : Mixed E m a b c ε) (hε : 0 ≤ ε) :
    E (a^4 * P m a * A b c) ≤ 30*((m+1:ℝ)*ε) := by
  have he : a^4 * P m a * A b c =
      2*(A b c*(U a 0*P m a)) + 3*(A b c*(U a 1*P m a)) + A b c*(U a 2*P m a) := by
    rw [fourth_weight,U_zero]
    ring
  rw [he]
  simp only [map_add,map_num]
  linarith only [mixed_mean h hε 0 (by decide),mixed_mean h hε 1 (by decide),
    mixed_mean h hε 2 (by decide)]

public lemma eighth_mean (h : Upper E m a ε) (hε : 0 ≤ ε) :
    E (a^8 * P m a) ≤ 70 + 630*((m+1:ℝ)*ε) := by
  have he : a^8 * P m a =
      14*(P m a*U a 0) + 28*(P m a*U a 1) + 20*(P m a*U a 2) +
      7*(P m a*U a 3) + P m a*U a 4 := by
    rw [eighth_weight,U_zero]
    ring
  rw [he]
  simp only [map_add,map_num]
  linarith only [pair_mean h hε 0 (by decide),pair_mean h hε 1 (by decide),
    pair_mean h hε 2 (by decide),pair_mean h hε 3 (by decide),pair_mean h hε 4 (by decide)]

end TruthMines.Results.SymmetricTensor

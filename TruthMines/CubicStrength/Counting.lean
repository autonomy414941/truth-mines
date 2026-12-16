import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform lower-tail bound for words of digits. Use the
product of the affine weights interpolating between 2 and 1 on each digit. -/

open Finset

namespace TruthMines.CubicStrength

abbrev Digits (n p : ℕ) := Fin n → Fin p

def total {n p : ℕ} (a : Digits n p) : ℕ := ∑ i, (a i).val

def short (m p : ℕ) : Finset (Digits (3*m) p) :=
  univ.filter (fun a => total a ≤ m * (p-1))

/-- The arithmetic-geometric mean inequality for two integer weights.
Use decreasing successive ratios, clearing all denominators. -/
theorem chord (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) :
    2^k * d^d ≤ (d+k)^d := by
  by_cases h : ∀ i < k, 2 * (d+i)^d ≤ (d+(i+1))^d
  · have aux (i : ℕ) (hi : i ≤ k) : 2^i * d^d ≤ (d+i)^d := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', mul_assoc]
        exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (h i hi)
    exact aux k le_rfl
  push Not at h
  obtain ⟨i,hi,h⟩ := h
  have step (j : ℕ) (hj : k ≤ j) : (d+(j+1))^d < 2 * (d+j)^d := by
    have hh : (d+(j+1)) * (d+i) ≤ (d+(i+1)) * (d+j) := by nlinarith
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((d+i)^d))
    calc
      _ ≤ (d+(i+1))^d * (d+j)^d := by rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hh _
      _ < 2 * (d+i)^d * (d+j)^d := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = _ := by ac_rfl
  by_contra! hbad
  have aux (j : ℕ) (hj : k ≤ j) : (d+j)^d < 2^j * d^d := by
    induction j, hj using Nat.le_induction with
    | base => exact hbad
    | succ j hj ih =>
      rw [pow_succ', mul_assoc]
      exact (step j hj).trans_le (Nat.mul_le_mul_left 2 ih.le)
  have he := aux d hk
  rw [← two_mul, mul_pow] at he
  exact (lt_irrefl _ he)

def price {p : ℕ} (a : Fin p) : ℕ := 2 * ((p-1) + a.rev.val)

theorem sum_price (p : ℕ) : ∑ a : Fin p, price a = 3 * p * (p-1) := by
  have hh (a : Fin p) : price a + price a.rev = 6 * (p-1) := by
    simp [price, Fin.val_rev]
    omega
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun a _ => hh a)
  rw [sum_add_distrib, show ∑ a : Fin p, price a.rev = ∑ a, price a from
    Equiv.sum_comp Fin.revPerm price, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at he
  nlinarith

theorem word_price {m p : ℕ} (hp : 1 < p) (a : Digits (3*m) p) (ha : a ∈ short m p) :
    4^m * (2*(p-1))^(3*m) ≤ ∏ i, price (a i) := by
  let d := p - 1
  have hd : 0 < d := by omega
  have he : (∑ i, (a i).rev.val) + total a = 3*m*d := by
    unfold total
    rw [← sum_add_distrib]
    have hh (i : Fin (3*m)) : (a i).rev.val + (a i).val = d := by
      rw [Fin.val_rev]
      omega
    simp only [hh, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
  have hs : 2*m*d ≤ ∑ i, (a i).rev.val := by
    have hb : total a ≤ m*d := (mem_filter.mp ha).2
    nlinarith
  have hv : 4^m * d^(3*m) ≤ ∏ i, (d + (a i).rev.val) := by
    apply le_of_pow_le_pow_left₀ hd.ne' (Nat.zero_le _)
    calc
      _ = 2^(2*m*d) * (d^d)^(3*m) := by
        rw [mul_pow, show 4 = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_mul d,
          mul_comm (3*m), pow_mul d d, mul_assoc 2 m d]
      _ ≤ 2^(∑ i, (a i).rev.val) * (d^d)^(3*m) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs)
      _ = ∏ i, 2^(a i).rev.val * d^d := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := by
        rw [← prod_pow]
        exact prod_le_prod fun i _ => chord _ _ hd (by have := (a i).rev.isLt; omega)
  unfold price
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow, mul_left_comm]
  exact Nat.mul_le_mul_left _ hv

theorem tail_bound (m p : ℕ) (hp : 1 < p) :
    (short m p).card * 32^m ≤ p^(3*m) * 27^m := by
  have hu : ∑ a : Digits (3*m) p, ∏ i, price (a i) = (3*p*(p-1))^(3*m) := by
    rw [← Fintype.prod_sum (fun (_ : Fin (3*m)) (j : Fin p) => price j), sum_price,
      prod_const, card_univ, Fintype.card_fin]
  apply le_of_mul_le_mul_right _ (show 0 < (p-1)^(3*m) from pow_pos (by omega) _)
  calc
    _ = (short m p).card * (4^m * (2*(p-1))^(3*m)) := by
      rw [show 32 = 4*2^3 by decide, mul_pow 4, ← pow_mul, mul_pow 2]
      simp only [mul_assoc]
    _ = ∑ _a ∈ short m p, 4^m * (2*(p-1))^(3*m) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ short m p, ∏ i, price (a i) := sum_le_sum (word_price hp)
    _ ≤ ∑ a : Digits (3*m) p, ∏ i, price (a i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [hu, mul_pow, mul_pow, pow_mul 3, show 3^3 = 27 by decide, mul_comm (27^m)]

end TruthMines.CubicStrength

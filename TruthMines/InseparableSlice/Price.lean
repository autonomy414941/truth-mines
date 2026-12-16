import TruthMines.InseparableSlice.Factors

/-! Binary degree filtration and the product estimate for the exceptional
positions. The three leg degrees of a supported triple sum to n. -/

open Finset

namespace TruthMines.InseparableSlice

noncomputable section

variable {n : ℕ} {K : Type} [Field K]

def bitWeight (a : Bool) : ℕ := if a then 1 else 0

def degree (a : Word n) : ℕ := ∑ i, bitWeight (a i)

def low (m : ℕ) : Finset (Word (3*m)) := univ.filter (fun a => degree a ≤ m)

theorem supported (a b c : Word n) (h : tensor (0 : Fin n → K) a b c ≠ 0) :
    degree a + degree b + degree c = n := by
  have hh (i : Fin n) : bitWeight (a i) + bitWeight (b i) + bitWeight (c i) = 1 := by
    have hn := (prod_ne_zero_iff.mp h) i (mem_univ i)
    simp only [Pi.zero_apply] at hn
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;>
      simp [ha, hb, hc, localTable, bitWeight] at hn ⊢
  unfold degree
  rw [← sum_add_distrib, ← sum_add_distrib]
  simp [hh]

theorem low_cost (m : ℕ) : (low m).card * 4 ^ m ≤ 27 ^ m := by
  let w (a : Bool) := 2 ^ (1 - bitWeight a)
  have moments : ∑ a : Word (3*m), ∏ i, w (a i) = 27 ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin (3*m)) (j : Bool) => w j)]
    have hs : ∑ j : Bool, w j = 3 := by decide
    rw [hs, prod_const, card_univ, Fintype.card_fin, pow_mul, show 3 ^ 3 = 27 by decide]
  have hw (a : Word (3*m)) (ha : a ∈ low m) : 4 ^ m ≤ ∏ i, w (a i) := by
    have he : (∑ i, (1 - bitWeight (a i))) + degree a = 3*m := by
      have hh (i : Fin (3*m)) : 1 - bitWeight (a i) + bitWeight (a i) = 1 := by
        cases a i <;> decide
      unfold degree
      rw [← sum_add_distrib]
      simp [hh]
    have hd := (mem_filter.mp ha).2
    unfold w
    rw [prod_pow_eq_pow_sum, show 4 = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = ∑ _a ∈ low m, 4 ^ m := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ low m, ∏ i, w (a i) := sum_le_sum hw
    _ ≤ ∑ a : Word (3*m), ∏ i, w (a i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := moments

end

end TruthMines.InseparableSlice

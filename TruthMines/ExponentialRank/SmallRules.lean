import TruthMines.ExponentialRank.Recovery

/-! The two small-field rules. For the cubic extension of the binary field,
give two slots each to two characters of order seven, and couple the fifth
slot to both. The possible exponents in each pair omit 5 modulo 7. -/

namespace TruthMines.ExponentialRank
open Finset Module
noncomputable section

def columns (i : Fin 5) (b : Bool) : ℕ :=
  if b then (if i < 2 then 1 else if i = 4 then 3 else 0)
  else if i < 2 then 0 else if i = 4 then 2 else 1

private theorem miss_five (a b : Fin 3) :
    ¬7 ∣ (2 ^ a.val - 1) + (2 ^ b.val - 1) + 2 := by
  revert a b
  decide

theorem seven : Separates 7 2 3 columns := by
  intro j hj
  have ha := hj true
  have hb := hj false
  norm_num [Fin.sum_univ_five, columns] at ha hb
  have he : (j 4).val = 0 := by
    have hc : 2 ^ (j 4).val = 1 ∨ 2 ^ (j 4).val = 2 ∨ 2 ^ (j 4).val = 4 :=
      (by decide : ∀ i : Fin 3, 2 ^ i.val = 1 ∨ 2 ^ i.val = 2 ∨ 2 ^ i.val = 4) _
    rcases hc with h | h | h
    · exact (by decide : ∀ i : Fin 3, 2^i.val = 1 → i.val = 0) _ h
    · exact False.elim (miss_five (j 2) (j 3) (by omega))
    · exact False.elim (miss_five (j 0) (j 1) (by omega))
  rw [he] at ha hb
  norm_num at ha hb
  have hp : ∀ i k : Fin 3, 7 ∣ (2^i.val-1) + (2^k.val-1) → i.val = 0 ∧ k.val = 0 := by
    decide
  have h₁ := hp _ _ ha
  have h₂ := hp _ _ hb
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> tauto

theorem quadratic_rows (q : ℕ) (h : (q+1).Coprime (q-1)) :
    Separates (q+1) q 2 (fun (_ : Fin q) (_ : Unit) => 1) := by
  intro j hj
  have he : ∀ i : Fin 2, q^i.val-1 = (q-1)*i.val := by
    intro i
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h|h <;> simp [h]
  have hh := hj ()
  simp only [one_mul, he, ← Finset.mul_sum] at hh
  have h₁ : ∑ i, (j i).val ≤ q := by
    simpa using sum_le_sum (s := univ) (fun i _ => show (j i).val ≤ 1 by omega)
  have hz := Nat.eq_zero_of_dvd_of_lt (h.dvd_of_dvd_mul_left hh) (Nat.lt_succ_of_le h₁)
  exact fun i => sum_eq_zero_iff.mp hz i (mem_univ i)

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

theorem cubic_rule (hq : Fintype.card F = 2) (hn : finrank F K = 3) :
    ProductRule F K (Bool → Fin 7) 5 := by
  have hk : Fintype.card K = 8 := by rw [Module.card_eq_pow_finrank (K := F), hq, hn]; decide
  obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, hk] at hz
  refine product_rule z (show orderOf z = 7 from hz) hq hn seven ?_
  have hc := Nat.cast_card_eq_zero K
  rw [hk] at hc
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    show (7:ℕ)^2 = 6*8+1 from rfl, Nat.cast_add, Nat.cast_mul, hc]
  simp

theorem quadratic_rule {q : ℕ} (hq : Fintype.card F = q) (hn : finrank F K = 2)
    (h : (q+1).Coprime (q-1)) : ProductRule F K (Unit → Fin (q+1)) q := by
  have hp : 1 < q := hq ▸ Fintype.one_lt_card
  have hk : Fintype.card K = q^2 := by rw [Module.card_eq_pow_finrank (K := F), hq, hn]
  have hm : q^2-1 = (q-1)*(q+1) := by
    rw [Nat.sub_one_mul, Nat.mul_succ, sq]
    omega
  obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, hk, hm] at hz
  have he : orderOf (z^(q-1)) = q+1 := by
    rw [orderOf_pow_of_dvd (by omega : q-1 ≠ 0) (by rw [hz]; exact dvd_mul_right _ _),
      hz, Nat.mul_div_cancel_left _ (by omega)]
  refine product_rule _ he hq hn (quadratic_rows q h) ?_
  have hc := Nat.cast_card_eq_zero K
  rw [hk, show q^2 = (q-1)*(q+1)+1 by rw [← hm, Nat.sub_add_cancel (by positivity : 0 < q^2)], Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hc
  rw [Fintype.card_fun, Fintype.card_unit, Fintype.card_fin, pow_one]
  intro hz'
  rw [hz'] at hc
  simp at hc

end
end TruthMines.ExponentialRank

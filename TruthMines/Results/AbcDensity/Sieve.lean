module

public import TruthMines.Results.AbcDensity.Forms

/-!
# Counting excluded parameters

The positive coefficient rectangle supports two elementary sieves.
A common divisor of the coefficients costs at most its inverse square.
An extra congruence on a primitive form costs at most the reciprocal of
its prime power modulus, plus one boundary row or column.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.AbcDensity

def rect (Q S : ℕ) : Finset Pair := Icc 1 Q ×ˢ Icc 1 S

lemma card_rect (Q S : ℕ) : #(rect Q S) = Q * S := by
  simp [rect, card_product, Nat.card_Icc]

lemma mem_rect {Q S : ℕ} {i : Pair} :
    i ∈ rect Q S ↔ (1 ≤ i.1 ∧ i.1 ≤ Q) ∧ (1 ≤ i.2 ∧ i.2 ≤ S) := by
  simp [rect]

lemma union_bound {α : Type} {s : Finset Pair} {t : Finset α}
    (b : α → Finset Pair) (g : α → ℝ)
    (h : ∀ i ∈ s, ∃ a ∈ t, i ∈ b a) (hg : ∀ a ∈ t, (#(b a) : ℝ) ≤ g a) :
    (#s : ℝ) ≤ ∑ a ∈ t, g a := by
  have hs : s ⊆ t.biUnion b := fun i hi => mem_biUnion.mpr (h i hi)
  apply le_trans _ (sum_le_sum hg)
  exact_mod_cast (card_le_card hs).trans card_biUnion_le

lemma inv_sq_tail {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    ∑ d ∈ Ico m n, (1:ℝ) / d^2 ≤ 1 / ((m:ℝ) - 1) := by
  let f (k : ℕ) : ℝ := -(1 / ((k:ℝ) - 1))
  have h (d : ℕ) (hd : d ∈ Ico m n) : (1:ℝ) / d^2 ≤ f (d+1) - f d := by
    have hh : (2:ℝ) ≤ d := by exact_mod_cast hm.trans (mem_Ico.mp hd).1
    have h₁ : 0 < (d:ℝ) - 1 := by linarith
    have h₂ : 0 < (d:ℝ) := by linarith
    dsimp [f]
    rw [Nat.cast_add_one, add_sub_cancel_right]
    field_simp
    linarith
  apply (sum_le_sum h).trans
  rw [sum_Ico_sub f hn]
  exact sub_le_iff_le_add.mpr (by
    simp only [f, add_neg_cancel]
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hm.trans hn
    exact neg_nonpos.mpr (one_div_nonneg.mpr (by linarith)))

lemma inv_sq_small (Q : ℕ) :
    ∑ d ∈ Ico 2 (Q+3), (1:ℝ) / d^2 ≤ 3/4 := by
  have he : Ico 2 (Q+3) = insert 2 (Ico 3 (Q+3)) := by ext i; simp; omega
  rw [he, sum_insert (by simp)]
  have h := inv_sq_tail (by decide : 2 ≤ 3) (by omega : 3 ≤ Q+3)
  norm_num at h ⊢
  linarith

private lemma multiple_cost {Q S d : ℕ} (hd : 0 < d) :
    (#((rect Q S).filter fun i => d ∣ i.1 ∧ d ∣ i.2) : ℝ) ≤
      Q * (S:ℝ) * (1 / (d:ℝ)^2) := by
  have h : #((rect Q S).filter fun i => d ∣ i.1 ∧ d ∣ i.2) ≤ #(rect (Q/d) (S/d)) := by
    apply card_le_card_of_injOn (fun i => (i.1/d, i.2/d))
    · intro i hi
      obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
      obtain ⟨⟨h₃,h₄⟩,h₅,h₆⟩ := mem_rect.mp hi
      exact mem_rect.mpr ⟨⟨Nat.div_pos (Nat.le_of_dvd h₃ h₁) hd, Nat.div_le_div_right h₄⟩,
        Nat.div_pos (Nat.le_of_dvd h₅ h₂) hd, Nat.div_le_div_right h₆⟩
    · intro i hi j hj h
      obtain ⟨_,hi₁,hi₂⟩ := mem_filter.mp hi
      obtain ⟨_,hj₁,hj₂⟩ := mem_filter.mp hj
      have hh := congrArg (fun z : Pair => (d*z.1,d*z.2)) h
      simpa only [Nat.mul_div_cancel' hi₁, Nat.mul_div_cancel' hi₂,
        Nat.mul_div_cancel' hj₁, Nat.mul_div_cancel' hj₂, Prod.mk.eta] using hh
  rw [card_rect] at h
  calc
    _ ≤ (↑(Q/d) : ℝ) * ↑(S/d) := by exact_mod_cast h
    _ ≤ ((Q:ℝ) / d) * (S / (d:ℝ)) := by gcongr <;> exact Nat.cast_div_le
    _ = _ := by ring

lemma coprime_cost (Q S : ℕ) :
    (#((rect Q S).filter fun i => ¬ Nat.Coprime i.1 i.2) : ℝ) ≤ (Q:ℝ)*S*(3/4) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (inv_sq_small Q) (by positivity : 0 ≤ (Q:ℝ)*S))
  rw [mul_sum]
  apply union_bound (fun d => (rect Q S).filter fun i => d ∣ i.1 ∧ d ∣ i.2)
  · intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    have h₁ := (mem_rect.mp hi).1
    have h₂ := Nat.gcd_dvd_left i.1 i.2
    have h₃ := Nat.gcd_pos_of_pos_left i.2 h₁.1
    have h₄ := (Nat.le_of_dvd h₁.1 h₂).trans h₁.2
    rw [Nat.coprime_iff_gcd_eq_one] at hn
    exact ⟨_,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨hi,h₂,Nat.gcd_dvd_right ..⟩⟩
  · intro d hd
    exact multiple_cost ((by decide : 0 < 2).trans_le (mem_Ico.mp hd).1)

def bad (Q S : ℕ) (x : Point) (m : ℕ) := (rect Q S).filter fun i => (m:ℤ) ∣ value x i

private lemma column_bound {x : Point} {m : ℕ} (hc : Nat.Coprime m x.1.natAbs) (Q S : ℕ) :
    #(bad Q S x m) ≤ (Q/m+1)*S := by
  rw [← show #(range (Q/m+1) ×ˢ Icc 1 S) = (Q/m+1)*S by simp [Nat.card_Icc]]
  apply card_le_card_of_injOn (fun i => (i.1/m, i.2))
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_rect.mp (mem_filter.mp hi).1
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right ha.2)),
      mem_Icc.mpr hb⟩
  · intro i hi j hj h
    have ht := congrArg Prod.snd h
    change i.2 = j.2 at ht
    have hq := congrArg Prod.fst h
    change i.1 / m = j.1 / m at hq
    have hd := dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2
    change (m:ℤ) ∣ value x j - value x i at hd
    unfold value at hd
    rw [ht, add_sub_add_right_eq_sub, ← mul_sub] at hd
    have ha : IsCoprime (m:ℤ) x.1 := Int.isCoprime_iff_nat_coprime.mpr
      (by rw [Int.natAbs_natCast]; exact hc)
    have hr : i.1 % m = j.1 % m := Nat.modEq_iff_dvd.mpr (ha.dvd_of_dvd_mul_left hd)
    apply Prod.ext _ ht
    calc
      _ = m * (i.1/m) + i.1%m := (Nat.div_add_mod ..).symm
      _ = _ := by rw [hq, hr, Nat.div_add_mod]

private lemma column_cost {Q S m : ℕ} {Z : ℝ} (hZ : 0 < Z) (hQ : Z ≤ Q)
    (h : ℕ) (hh : h ≤ (Q/m+1)*S) :
    (h:ℝ) ≤ (Q:ℝ)*S*(1/(m:ℝ)+1/Z) := by
  have hz : (1:ℝ) ≤ Q * (1/Z) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hZ, one_mul]
    exact hQ
  calc
    _ ≤ (↑(Q/m) + (1:ℝ)) * S := by exact_mod_cast hh
    _ ≤ ((Q:ℝ)/m + Q*(1/Z)) * S :=
      mul_le_mul_of_nonneg_right (add_le_add Nat.cast_div_le hz) (by positivity)
    _ = _ := by ring

theorem bad_cost {Q S p : ℕ} {Z : ℝ} (hZ : 0 < Z) (hQ : Z ≤ Q) (hS : Z ≤ S)
    {x : Point} (hx : Free x) (hp : p.Prime) (e : ℕ) :
    (#(bad Q S x (p^e)) : ℝ) ≤ (Q:ℝ)*S*(1/(p:ℝ)^e+1/Z) := by
  rw [← Nat.cast_pow]
  by_cases h : p ∣ x.1.natAbs
  · have hn : ¬ p ∣ x.2.natAbs := by
      intro h'
      have hi := Nat.dvd_gcd h h'
      rw [show Nat.gcd _ _ = 1 from hx] at hi
      exact hp.not_dvd_one hi
    have hl := column_bound (x := x.swap) ((hp.coprime_iff_not_dvd.mpr hn).pow_left e) S Q
    have ht : #(bad Q S x (p^e)) ≤ #(bad S Q x.swap (p^e)) := by
      apply card_le_card_of_injOn Prod.swap _ (Prod.swap_injective.injOn)
      intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_rect.mpr (mem_rect.mp hi).symm, by
        simpa [value, add_comm] using hv⟩
    rw [mul_comm (Q:ℝ) (S:ℝ)]
    exact column_cost hZ hS _ (ht.trans hl)
  · exact column_cost hZ hQ _ (column_bound ((hp.coprime_iff_not_dvd.mpr h).pow_left e) Q S)

end TruthMines.Results.AbcDensity

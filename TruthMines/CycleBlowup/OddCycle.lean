module

public import TruthMines.CycleBlowup.Exponential

/-! A uniform exclusion range for Tardif's odd-cycle question. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.CycleBlowup


open Finset

def oddCycle (d : ℕ) : SimpleGraph (Fin (2*d+1)) where
  Adj x y := x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
    (x.val = 0 ∧ y.val = 2*d ∧ 0 < d) ∨ (y.val = 0 ∧ x.val = 2*d ∧ 0 < d)
  loopless.irrefl x h := by omega
  symm.symm x y h := by omega

variable {m d k : ℕ}

private theorem budget (a b c : Finset (Fin (2*m+k)))
    (hb : #b = m) (hc : #c = m) (hab : Disjoint a b) (hbc : Disjoint b c) :
    #(a \ c) ≤ k := by
  have hh := card_le_univ ((a ∪ c) ∪ b)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hab,hbc.symm⟩),
    Fintype.card_fin, ← card_sdiff_add_card] at hh
  omega

theorem obstruction (hd : 2 ≤ d) (hk : d*k < m) :
    ¬(blowup (oddCycle d) m).Colorable (2*m+k) := by
  rintro ⟨c⟩
  let S (i : ℕ) := if hi : i < 2*d+1 then
    univ.image (fun j : Fin m => c (⟨i,hi⟩,j)) else ∅
  have size {i} (hi : i < 2*d+1) : #(S i) = m := by
    simp only [S, dite_eq_left hi]
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro a b e
    by_contra hn
    exact c.valid (v := (⟨i,hi⟩,a)) (w := (⟨i,hi⟩,b)) (.inr ⟨rfl,hn⟩) e
  have sep {i l} (hi : i < 2*d+1) (hl : l < 2*d+1)
      (he : (oddCycle d).Adj ⟨i,hi⟩ ⟨l,hl⟩) : Disjoint (S i) (S l) := by
    simp only [S, dite_eq_left hi, dite_eq_left hl]
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨a,_,ea⟩ := mem_image.mp ht
    obtain ⟨b,_,eb⟩ := mem_image.mp ht'
    exact c.valid (v := (⟨i,hi⟩,a)) (w := (⟨l,hl⟩,b)) (.inl he) (ea.trans eb.symm)
  have go (i : ℕ) (hi : i ≤ d) : #(S 0 \ S (2*i)) ≤ i*k := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := budget (m := m) (k := k) (S (2*i)) (S (2*i+1)) (S (2*(i+1)))
        (size (by omega)) (size (by omega)) (sep (by omega) (by omega) (.inl rfl))
        (sep (by omega) (by omega) (.inl (show 2*i+1+1 = 2*(i+1) by omega)))
      have sub : S 0 \ S (2*(i+1)) ⊆ (S 0 \ S (2*i)) ∪ (S (2*i) \ S (2*(i+1))) := by
        intro t ht
        obtain ⟨hx,hy⟩ := mem_sdiff.mp ht
        by_cases ht' : t ∈ S (2*i)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨ht',hy⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ht'⟩)
      rw [Nat.succ_mul i k]
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (ih (by omega)) h))
  have h := go d le_rfl
  have dis : Disjoint (S 0) (S (2*d)) :=
    sep (by omega) (by omega) (.inr (.inr (.inl ⟨rfl,rfl,by omega⟩)))
  rw [sdiff_eq_self_of_disjoint dis, size (by omega)] at h
  exact hk.not_ge h

/-- For 0 < k ≤ m/(2d−1), the odd-cycle blowup needs more than
2m+k colors but its exponential graph is (2m+k)-colorable. -/
theorem tardif (hd : 2 ≤ d) (hk : 0 < k) (h : (2*d-1)*k ≤ m) :
    ∃ hn : ¬(blowup (oddCycle d) m).Colorable (2*m+k),
      (exponential (blowup (oddCycle d) m) (2*m+k) hn).Colorable (2*m+k) := by
  have e : d*k < m := (Nat.mul_lt_mul_of_pos_right (show d < 2*d-1 by omega) hk).trans_le h
  have ho : Ordered (oddCycle d) := fun i _ => ⟨i,le_rfl,.inl rfl⟩
  exact ⟨obstruction hd e, blowup_bound _ ho (by omega) h (obstruction hd e)⟩

end TruthMines.CycleBlowup

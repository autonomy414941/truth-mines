module

public import TruthMines.Results.EulerianRotation.Paths

/-!
# Cost at a fixed length

The price is one plus the distance from the entry position to the
nearer end. For d = 2 either landing site may be the starting point.
The entry chosen there realizes the minimum over both.
-/

@[expose] public section

open TruthMines.Results.EulerianBinary (move unit_step)

namespace TruthMines.Results.EulerianRotation

variable {n u D : ℕ} {k : ℤ}

def price (u D : ℕ) : ℤ :=
  if D < u then 2*((u:ℤ)-D)+2
  else if D = u then 1
  else if D < 2*u then 2*((D:ℤ)-u)
  else if D = 2*u then 2*(u:ℤ)-1
  else if D = 2*u+1 then 2*(u:ℤ)+1
  else 2*(u:ℤ)+2

def spent (u D : ℕ) (k : ℤ) :=
  max 0 (max (entry u D-k-(if D = 2*u then 1 else 0)) (k-entry u D))

lemma price_pos (hu : 1 ≤ u) (D : ℕ) : 1 ≤ price u D := by
  unfold price
  split_ifs <;> omega

lemma spent_nonneg (u D : ℕ) (k : ℤ) : 0 ≤ spent u D k := le_max_left ..

lemma spent_entry (u D : ℕ) : spent u D (entry u D) = 0 := by
  unfold spent
  split <;> omega

lemma spent_two (hk : lands u k) : spent u (2*u) k = 0 := by
  unfold lands at hk
  simp only [spent,entry,le_refl,or_true,ite_true]
  omega

lemma spent_lands (hk : lands u k) (D : ℕ) : spent u D k ≤ 1 := by
  unfold lands at hk
  unfold spent entry
  split_ifs <;> omega

lemma spent_step (u D : ℕ) (k : ℤ) (b : Bool) : spent u D (move k b) ≤ spent u D k + 1 := by
  have := unit_step k b
  unfold spent
  omega

lemma spent_end (hu : 1 ≤ u) (hn : 2*u+2 ≤ n) (hd : 1 ≤ D) (hne : D ≠ u)
    (he : atEnd n u D k) : price u D ≤ spent u D k + 1 := by
  unfold atEnd lo hi at he
  unfold price spent entry
  split_ifs at he ⊢ <;> omega

lemma seek_end (hu : 1 ≤ u) (hn : 2*u+2 ≤ n) (hd : 1 ≤ D) (hne : D ≠ u)
    {r : ℕ} (hr : (r:ℤ) = price u D-1) :
    (entry u D < hi n u D ∧ entry u D-r = lo u D) ∨
    (lo u D < entry u D ∧ entry u D+r = hi n u D) := by
  unfold price at hr
  unfold entry lo hi
  split_ifs at hr ⊢ <;> omega

end TruthMines.Results.EulerianRotation

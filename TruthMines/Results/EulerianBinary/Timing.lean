module

public import TruthMines.Results.EulerianBinary.LengthChange

/-!
# Accounting for the path lengths

We measure arrival times in half-steps to keep all expressions
integral. From length 3 on, the prices of two consecutive growths
sum to n+1 letters when starting at odd length. At length 2 one
can save a letter by starting at position 2 and walking right.
-/

@[expose] public section

namespace TruthMines.Results.EulerianBinary

def price (n : ℕ) (d : ℤ) := if d=2 then (n:ℤ)-2 else 1-lo n d

def arrival (n : ℕ) (d : ℤ) : ℤ :=
  if d=2 then 2 else
    2*((n:ℤ)-1) + if d%2 = 0 then (d-4)*(n+1)+2*d else (d-3)*(n+1)

def travelTime (d k : ℤ) := max 0 (max (-k) (if d=2 then k-2 else k))

variable {n : ℕ} {d k : ℤ}

lemma price_pos (h : Order n) (hd : 2 ≤ d) (hn : d < n) :
    0 < price n d := by
  have := h.size
  unfold price lo
  split_ifs <;> omega

lemma arrival_step (n : ℕ) (hd : 2 ≤ d) :
    arrival n (d+1) = arrival n d + 2*price n d := by
  by_cases he : d=2
  · subst d
    unfold arrival price lo
    norm_num
    ring
  unfold arrival price lo
  split_ifs <;> first | omega | ring

lemma arrival_full (h : Order n) : arrival n n = (n:ℤ)^2-5 := by
  have := h.size
  have := h.parity
  rw [arrival,ite_eq_right (by omega : (n:ℤ) ≠ 2),
    ite_eq_right (by omega : (n:ℤ)%2 ≠ 0)]
  ring

lemma time_end (h : Order n) (hd : 2 ≤ d) (hn : d < n)
    (he : atEnd n d k) : price n d ≤ travelTime d k + 1 := by
  have := h.size
  unfold atEnd lo at he
  unfold price lo travelTime
  split_ifs at he ⊢ <;> omega

lemma time_step (d k : ℤ) (b : Bool) :
    travelTime d (move k b) ≤ travelTime d k + 1 := by
  have := unit_step k b
  unfold travelTime
  split_ifs <;> omega

lemma time_nonneg (d k : ℤ) : 0 ≤ travelTime d k := le_max_left ..

lemma zero_path {n : ℕ} (hd : 2 ≤ d) (hn : d < n) : onPath n d 0 := by
  unfold onPath lo
  split_ifs <;> omega

end TruthMines.Results.EulerianBinary

module

public import TruthMines.Results.ZarankiewiczExtremalBounds.Defs

/-!
# Incidences with rows above a degree threshold

Write `h` for the number of rows with degree greater than `k` and `P` for their
total excess over `k`. In each column record both its degree `d` and the number
`x` of these rows that it meets. In addition to the pair budget for `x`, we
will need the mixed moment of `x` and `d`.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open Finset

variable {n : ℕ} (M : BinaryMatrix n) (k : ℕ)

def highRows : Finset (Fin n) := univ.filter (fun r => k < rowDeg M r)

def highCount : ℕ := (highRows M k).card

def excess : ℕ := ∑ r, (rowDeg M r - k)

def deficit : ℕ := ∑ r, (k - rowDeg M r)

def highInc (c : Fin n) : ℕ := restrictedColDeg M (highRows M k) c

theorem highCount_le : highCount M k ≤ n := by
  simpa [highCount, highRows] using card_filter_le univ (fun r : Fin n => k < rowDeg M r)

theorem highInc_le (c : Fin n) : highInc M k c ≤ colDeg M c := by
  unfold highInc restrictedColDeg colDeg
  apply card_le_card
  intro r hr
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩

theorem sum_high_columns :
    (∑ c, if k < colDeg M c then 1 else 0) = highCount (transposeMatrix M) k := by
  simp [highCount, highRows, rowDeg_transposeMatrix]
  rfl

theorem highCount_le_excess : highCount M k ≤ excess M k := by
  unfold highCount highRows excess
  rw [card_eq_sum_ones, sum_filter]
  exact sum_le_sum fun r _ => by split <;> omega

theorem excess_balance :
    k * n + excess M k = totalOnes M + deficit M k := by
  have he : ∑ _r : Fin n, k = k * n := by simp [mul_comm]
  rw [← he, ← sum_rowDeg_eq_totalOnes, excess, deficit, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by omega

theorem highCount_eq_zero_iff :
    highCount M k = 0 ↔ ∀ r, rowDeg M r ≤ k := by
  simp [highCount, highRows, card_eq_zero, filter_eq_empty_iff]

theorem highCount_pos_of_excess_pos (hp : 0 < excess M k) : 0 < highCount M k := by
  by_contra! hz
  have h := (highCount_eq_zero_iff M k).mp (Nat.eq_zero_of_le_zero hz)
  exact (ne_of_gt hp) (sum_eq_zero fun r _ => Nat.sub_eq_zero_of_le (h r))

theorem sum_high_degrees :
    ∑ r ∈ highRows M k, rowDeg M r = k * highCount M k + excess M k := by
  have he : excess M k = ∑ r ∈ highRows M k, (rowDeg M r - k) := by
    unfold excess highRows
    rw [sum_filter]
    exact sum_congr rfl fun r _ => by split <;> omega
  have hk : ∑ _r ∈ highRows M k, k = k * highCount M k := by simp [highCount, mul_comm]
  rw [he, ← hk, ← sum_add_distrib]
  exact sum_congr rfl fun r hr => (Nat.add_sub_of_le (mem_filter.mp hr).2.le).symm

theorem sum_highInc_mul (f : Fin n → ℕ) :
    ∑ c, highInc M k c * f c =
      ∑ r ∈ highRows M k, ∑ c ∈ rowSupport M r, f c := by
  have he (c : Fin n) : highInc M k c * f c =
      ∑ r ∈ highRows M k, if M r c = true then f c else 0 := by
    rw [← sum_filter]
    simp [highInc, restrictedColDeg, restrictedColSupport]
  simp only [he, rowSupport, sum_filter]
  exact sum_comm

theorem sum_highInc : ∑ c, highInc M k c = k * highCount M k + excess M k := by
  rw [← sum_high_degrees]
  simpa [rowDeg] using sum_highInc_mul M k (fun _ => 1)

variable {M}

theorem highInc_load (hM : RectangleFree M) :
    ∑ c, highInc M k c * colDeg M c ≤
      (n - 1) * highCount M k + (k * highCount M k + excess M k) := by
  rw [sum_highInc_mul]
  calc
    _ ≤ ∑ r ∈ highRows M k, ((n - 1) + rowDeg M r) :=
      sum_le_sum fun r _ => row_neighborhood_degree_sum_le hM r
    _ = _ := by rw [sum_add_distrib, sum_high_degrees]; simp [highCount, mul_comm]

/-- If `n < k²`, every high row has to meet a column of degree below `k`.
Otherwise its neighbours would use more than the available `n - 1` other rows. -/
theorem highInc_cover (hM : RectangleFree M) (hk : 0 < k) :
    (if n < k^2 then highCount M k else 0) ≤
      ∑ c, highInc M k c * (if colDeg M c < k then 1 else 0) := by
  split
  next hn =>
    rw [sum_highInc_mul, highCount, card_eq_sum_ones]
    apply sum_le_sum
    intro r hr
    by_contra! hz
    have hz' := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz)
    have hd : ∀ c ∈ rowSupport M r, k ≤ colDeg M c := by
      intro c hc
      have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz' c hc
      split at this <;> omega
    have ht : rowDeg M r * k ≤ (n-1) + rowDeg M r := by
      have h := (sum_le_sum hd).trans (row_neighborhood_degree_sum_le hM r)
      simpa [rowDeg] using h
    have hdeg := (mem_filter.mp hr).2
    have he := Nat.mul_le_mul_right (k-1) hdeg
    have hpos : 1 ≤ n := lt_of_lt_of_le (lt_trans hk hdeg) (rowDeg_le M r)
    zify [hk, hpos] at he ht hn
    linarith
  next => exact Nat.zero_le _

theorem highInc_pairs (hM : RectangleFree M) :
    ∑ c, highInc M k c * (highInc M k c - 1) ≤ highCount M k * (highCount M k - 1) :=
  submatrix_ordered_pair_bound hM (highRows M k) univ

theorem highInc_squares (hM : RectangleFree M) :
    ∑ c, highInc M k c ^ 2 ≤ highCount M k ^ 2 + (k - 1) * highCount M k + excess M k := by
  have hx (x : ℕ) : x * (x - 1) + x = x ^ 2 := by cases x <;> simp; ring
  have h := Nat.add_le_add_right (highInc_pairs k hM) (∑ c, highInc M k c)
  rw [← sum_add_distrib, sum_highInc] at h
  simp only [hx] at h
  have hk := Nat.mul_le_mul_right (highCount M k) (show k ≤ k - 1 + 1 by omega)
  rw [add_mul, one_mul] at hk
  have := hx (highCount M k)
  omega

end TruthMines.Results.ZarankiewiczExtremalBounds

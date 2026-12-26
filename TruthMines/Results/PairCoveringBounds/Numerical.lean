module

public import TruthMines.Results.PairCoveringBounds.Bound
public import TruthMines.Results.PairCoveringBounds.CoveringNumber

/-!
# Numerical consequences and an infinite family

The covering number itself is noncomputable. The lower bound below uses
only natural-number arithmetic. A return value of zero means that the
parameters are outside the range of this method.
-/

@[expose] public section

namespace TruthMines.Results.PairCoveringBounds

variable {v k : ℕ}

def candidate (v k r d p : ℕ) : ℕ :=
  if 2 ≤ k ∧ k ≤ v ∧ 2 ≤ p ∧ (r - 1) * (k - 1) < v - 1 ∧
      r * (k - 1) = v - 1 + d ∧ d < r - 1 ∧
      d * (d + (k - 1)) < (r - 1) * (r - 1 + 1) ∧ d + (k - 1) < p * (r - 1 + 1) then
    ((p + (p - 1) * r) * v + (p + (p - 1) * k - 1)) / (p + (p - 1) * k)
  else 0

/-- Use the least admissible number of classes. -/
def pairBound (v k : ℕ) : ℕ :=
  let r := (v - 2) / (k - 1) + 1
  let d := r * (k - 1) - (v - 1)
  let p := max 2 ((d + (k - 1)) / r + 1)
  candidate v k r d p

private theorem candidate_le (v k r d p : ℕ) : candidate v k r d p ≤ coveringNumber v k 2 := by
  unfold candidate
  split
  · rename_i h
    obtain ⟨ht, hk, hp, hr, hdef, hd, hprod, hD⟩ := h
    obtain ⟨B, hc⟩ := attained ht hk
    have H := partition_bound (pair_iff.mp hc) hp
      (r := r) (d := d) (by simpa using hr) (by simpa using hdef) hd hprod hD
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul (coveringNumber v k 2),
      mul_comm (coveringNumber _ _ _)]
    omega
  · exact Nat.zero_le _

theorem pairBound_le (v k : ℕ) : pairBound v k ≤ coveringNumber v k 2 :=
  candidate_le _ _ _ _ _

/-- Bound on `C(v+i,k+i,2+i)` with all intermediate ceilings. -/
def liftedBound (v k : ℕ) : ℕ → ℕ
  | 0 => pairBound v k
  | i + 1 => ((v + i + 1) * liftedBound v k i + (k + i)) / (k + i + 1)

theorem liftedBound_le (ht : 2 ≤ k) (hk : k ≤ v) (i : ℕ) :
    liftedBound v k i ≤ coveringNumber (v + i) (k + i) (2 + i) := by
  induction i with
  | zero => exact pairBound_le v k
  | succ i ih =>
    apply le_trans _ (schoenheim (Nat.add_le_add_right ht i) (Nat.add_le_add_right hk i))
    rw [liftedBound]
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _)

/-- For replication `r = 6m` and block size `2r`, the partition bound is
at least `r² + 3m`. -/
theorem double_replication (m : ℕ) (hm : 2 ≤ m) :
    (6*m)^2 + 3*m ≤ coveringNumber (6*m * (12*m - 1) + 1) (12*m) 2 := by
  obtain ⟨B, h⟩ := attained (by omega : 2 ≤ 12*m)
    (show 12*m ≤ 6*m * (12*m - 1) + 1 by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 12*m)])
  have hpos : 0 < 12*m - 1 := by omega
  have H := partition_bound (pair_iff.mp h) (by decide : 2 ≤ 2) (r := 6*m) (d := 0)
    (by rw [Nat.add_sub_cancel, one_mul]; exact Nat.mul_lt_mul_of_pos_right (by omega) hpos)
    (by simp) (by omega) (by rw [zero_mul]; exact Nat.mul_pos (by omega) (by omega)) (by omega)
  simp only [Nat.reduceSub, one_mul] at H
  by_contra! hlt
  have HH := Nat.mul_le_mul_left (2 + 12*m) hlt
  have hsub : 12*m - 1 + 1 = 12*m := by omega
  nlinarith only [H, HH, congrArg (fun x => (2 + 6*m) * (6*m) * x) hsub]

/-- At these same parameters, even after rounding up, the expression
from Horsley's Theorem 14(a) is at most `r² + m`. The two sides here
clear the denominator of `3(r+1)v/(6r+2)`. -/
private theorem previous_double_replication (m : ℕ) (hm : 2 ≤ m) :
    3 * (6*m + 1) * (6*m * (12*m - 1) + 1) ≤ (6 * (6*m) + 2) * ((6*m)^2 + m) := by
  have hsub : 12*m - 1 + 1 = 12*m := by omega
  nlinarith only [hm, congrArg (fun x => 3 * (6*m + 1) * (6*m) * x) hsub]

/-- An unbounded improvement over the rounded Theorem 14(a) expression. -/
theorem double_replication_gap (m : ℕ) (hm : 2 ≤ m) :
    (3 * (6*m + 1) * (6*m * (12*m - 1) + 1) + (6 * (6*m) + 1)) / (6 * (6*m) + 2) +
      2*m ≤ coveringNumber (6*m * (12*m - 1) + 1) (12*m) 2 := by
  apply le_trans _ (double_replication m hm)
  rw [show (6*m)^2 + 3*m = (6*m)^2 + m + 2*m by omega]
  apply Nat.add_le_add_right
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul ((6*m)^2 + m),
    mul_comm ((6*m)^2 + m)]
  exact Nat.add_lt_add_of_le_of_lt (previous_double_replication m hm) (by omega)

end TruthMines.Results.PairCoveringBounds

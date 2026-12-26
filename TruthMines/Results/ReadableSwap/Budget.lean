module

public import Mathlib.Tactic.Ring

/-!
# Worker budget for the stages

A stage can lose at most r fixed live workers per dimension to
retiring swaps, plus one worker taking a solo step. The extra k
positions in the protected ranks allow for acquiring new fixed
writers on faces. Even at the maximum expenditure we need a fresh
batch of runners for each dimension from 0 to k.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

def quota (k t : ℕ) := t*(k+1)
def budget (k r t : ℕ) := k + (r + 1 - t) * ((k+1)*(r+1))
def batch (k r : ℕ) := r * quota k (r+1) + 1
def threshold (k r : ℕ) :=
  budget k r 0 + r * (quota k (r+1) + k) + (k+1) * batch k r

variable {k r t : ℕ}

theorem quota_mono {u : ℕ} (h : t ≤ u) : quota k t ≤ quota k u :=
  Nat.mul_le_mul_right _ h

theorem quota_succ (k t : ℕ) : quota k (t+1) = quota k t + (k+1) := Nat.succ_mul ..

theorem budget_max (k r t : ℕ) : budget k r t ≤ budget k r 0 :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.zero_le t) _)) _

theorem budget_succ (h : t + 1 ≤ r+1) (k : ℕ) :
    budget k r (t+1) + (k+1)*(r+1) = budget k r t := by
  unfold budget
  rw [add_assoc, ← Nat.succ_mul, show (r+1 - (t+1)).succ = r+1 - t by omega]

/-- A simpler uniform polynomial bound for the required supply. -/
theorem threshold_le (k r : ℕ) : threshold k r ≤ (k+1) * (k+3) * (r+1)^2 := by
  have he : (k+1) * (k+3) * (r+1)^2 = threshold k r +
      (k^2*r + k^2 + 2*k*r + k + 2*r + 1) := by
    unfold threshold budget batch quota
    simp only [Nat.sub_zero]
    ring
  rw [he]
  exact Nat.le_add_right _ _

end TruthMines.Results.ReadableSwap

module

public import TruthMines.Results.HighGirthDegeneracy.Reduction

/-!
# Paying for successive reductions by a geometric series
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Core.Combinatorics.OrderData

open TruthMines.Results.HighGirthDegeneracy

variable {V : Type*} {A : OrderData V} {s k q r d t : ℕ} {W X Y : Finset V}

variable [Fintype V] {b m j : ℕ}

/-- The palette budget is 96 M b^k plus the contribution from greedily coloring
the last pieces. Here M = m b^j and the degeneracy bound is M t. -/
theorem iterate (tree : A.Branches (k+2)) (sep : 2*k ≤ b) (hb : 0 < b)
    (ht : 0 < t) (large : 4*2^t ≤ m)
    (size : Fintype.card V ≤ 2^((b*m*t)^k))
    (limit : A.Limit W (b^j*m*t)) :
    A.Paint W (96*(b^j*m)*b^k + k^j*(m*t+1)) := by
  induction j generalizing W with
  | zero =>
    simp only [pow_zero, one_mul] at limit ⊢
    exact (greedy (s := m*t+1) (fun x hx => Nat.lt_succ_of_le (limit x hx))).mono
      (Subset.refl _) (Nat.le_add_left _ _)
  | succ j ih =>
    have hm : 0 < m := lt_of_lt_of_le (by positivity) large
    have grow : m ≤ b^j*m := Nat.le_mul_of_pos_left _ (by positivity)
    have identity : b^(j+1)*m*t = b*(b^j*m*t) := by ring
    have grow' : b*m*t ≤ b^(j+1)*m*t := by
      rw [identity, mul_assoc]
      exact Nat.mul_le_mul_left b (Nat.mul_le_mul_right _ grow)
    have many : Fintype.card V ≤ 2^((b^(j+1)*m*t)^k) :=
      size.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left grow' _))
    have step : A.Paint W (48*(b^(j+1)*m)*b^k + k*(96*(b^j*m)*b^k + k^j*(m*t+1))) := by
      apply reduction tree limit (large.trans (Nat.le_mul_of_pos_left _ (by positivity :
        0 < b^(j+1)))) le_rfl (by positivity) many identity.le
      intro X _ deg
      exact ih (fun x hx => (deg x hx).le)
    apply step.mono (Subset.refl _)
    have cost := Nat.mul_le_mul_right (48*b^j*m*b^k) sep
    rw [pow_succ b j, pow_succ k j]
    nlinarith only [cost]

/-- A single pass at an arbitrary scale. -/
theorem single (tree : A.Branches (k+2)) (limit : A.Limit W d)
    (large : 4*2^t ≤ m) (bound : d ≤ m*t) (hd : 0 < d)
    (size : Fintype.card V ≤ 2^(d^k)) (stride : d ≤ b*s) :
    A.Paint W (48*m*b^k + k*s) :=
  reduction tree limit large bound hd size stride (fun _ _ deg => greedy deg)

end TruthMines.Core.Combinatorics.OrderData

namespace TruthMines.Results.HighGirthDegeneracy

namespace OrderData
export TruthMines.Core.Combinatorics.OrderData (iterate single)
end OrderData

end TruthMines.Results.HighGirthDegeneracy

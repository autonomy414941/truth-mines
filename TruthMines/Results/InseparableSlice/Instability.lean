module

public import TruthMines.Results.InseparableSlice.Nonsingular
public import TruthMines.Results.InseparableSlice.Cover

/-! No constant can compare slice ranks before and after extension to an
algebraic closure, even at order three over one fixed field. -/

@[expose] public section

namespace TruthMines.Results.InseparableSlice

open TruthMines.Core.Algebra.TensorStrength

noncomputable section

theorem price_gap (C : ℕ) : ∃ m : ℕ, C * (3 * (low m).card) < 2 ^ (3*m) := by
  let k := C * 3
  let m := 5*k
  have he : k * 27 ^ m < 32 ^ m := TruthMines.Core.Algebra.TensorStrength.exp_gap_27_32 k
  refine ⟨m, ?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (4 ^ m))
  calc
    _ = k * ((low m).card * 4 ^ m) := by unfold k; simp only [mul_assoc]
    _ ≤ k * 27 ^ m := Nat.mul_le_mul_left k (low_cost m)
    _ < 32 ^ m := he
    _ = 2 ^ (3*m) * 4 ^ m := by rw [pow_mul 2 3 m, ← mul_pow, show 2 ^ 3 * 4 = 32 by decide]

/-- A quantitative family over the same ground field in every dimension. -/
theorem rank_bounds_proof (m : ℕ) :
    let T := tensor (param (n := 3*m))
    2 ^ (3*m) ≤ sliceRank T ∧
    sliceRank (changeField T : Table (Word (3*m)) Closure) ≤ 3 * (low m).card := by
  refine ⟨ground_bound _, ?_⟩
  rw [change_tensor]
  exact extension_bound _

/-- Negative answer to the arbitrary-field version of Adiprasito–Kazhdan–Ziegler
Conjecture 1.16, using just the span of a single trilinear form. -/
theorem unbounded_loss_proof (C : ℕ) :
    ∃ (n : ℕ) (T : Table (Word n) Ground),
      C * sliceRank (changeField T : Table (Word n) Closure) < sliceRank T := by
  obtain ⟨m, hm⟩ := price_gap C
  obtain ⟨hg, hc⟩ := rank_bounds_proof m
  exact ⟨3*m, tensor param, lt_of_le_of_lt (Nat.mul_le_mul_left C hc) (hm.trans_le hg)⟩

end

end TruthMines.Results.InseparableSlice

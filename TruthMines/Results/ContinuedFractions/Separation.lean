module

public import TruthMines.Results.ContinuedFractions.ReturnMatrix
import Mathlib.Tactic.Linarith

/-!
# Reversed convergents at a first match

When the last letters differ, the two reversed convergents have
distance at least (b+1)⁻³. This excludes cancellation of the
largest entry in the return-matrix estimate.
-/

public section
noncomputable section

namespace TruthMines.ContinuedFractions.Alphabet
open TruthMines.Core.NumberTheory.ContinuedFractions

variable {b i j : ℕ} {d : ℕ → ℤ}

private theorem next (d : ℕ → ℤ) (i : ℕ) :
    Q d (i+1) = Q d i * d i + word d 0 i 0 1 := by
  simp [Q, word_left]

private theorem diff (d : ℕ → ℤ) (i j : ℕ) :
    (ret d (i+1) (j+1) 0 1 : ℝ) = Q d j * Q d (i+1) - Q d (j+1) * Q d i := by
  rw [ret_right, word_right, word_right]
  rfl

variable (hd : Alphabet d b)
include hd

private theorem next_le (i : ℕ) : Q d (i+1) ≤ (b+1 : ℝ) * Q d i := by
  rw [next, add_mul, one_mul, mul_comm (b : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast (hd i).2) ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) i).le)
    ((le_abs_self _).trans (TruthMines.ContinuedFractions.Alphabet.Q_entry hd ..))

private theorem last_lt (hj : 1 ≤ j) (hne : d i < d j) :
    Q d (i+1) * Q d (j+1) ≤ (b+1 : ℝ)^3 * |(ret d (i+1) (j+1) 0 1 : ℝ)| := by
  have he : Q d (i+1) ≤ Q d i * d j := by
    refine le_trans (b := Q d i * (d i + 1 : ℝ)) ?_
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show d i + 1 ≤ d j by omega))
        ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) _).le)
    rw [next, mul_add, mul_one]
    exact add_le_add le_rfl ((le_abs_self _).trans (TruthMines.ContinuedFractions.Alphabet.Q_entry hd ..))
  have hl : Q d i * (word d 0 j 0 1 : ℝ) ≤ |(ret d (i+1) (j+1) 0 1 : ℝ)| := by
    apply le_trans _ (neg_le_abs _)
    rw [diff, next d j]
    linarith only [mul_le_mul_of_nonneg_left he ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) j).le]
  have hu : Q d j ≤ (b+1 : ℝ) * word d 0 j 0 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, word_right]
    exact (next_le hd) _
  calc
    _ ≤ (↑b + 1) * Q d i * ((↑b + 1) * ((↑b + 1) * word d 0 j 0 1)) :=
      mul_le_mul ((next_le hd) i) (((next_le hd) j).trans
        (mul_le_mul_of_nonneg_left hu (by positivity))) ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) _).le
          (((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) _).le.trans ((next_le hd) _))
    _ = (b+1 : ℝ)^3 * (Q d i * word d 0 j 0 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem separated (hi : 2 ≤ i) (hj : 2 ≤ j) (hne : d (i-1) ≠ d (j-1)) :
    Q d i * Q d j ≤ (b+1 : ℝ)^3 * |(ret d i j 0 1 : ℝ)| := by
  cases i with
  | zero => omega
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [Nat.succ_sub_one] at hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (last_lt hd) (by omega) h
      · have ht := (last_lt hd) (by omega : 1 ≤ i) h
        rw [mul_comm (Q d _), diff] at ht
        rw [diff, abs_sub_comm, mul_comm (Q d (j+1)), mul_comm (Q d j)]
        exact ht

end TruthMines.ContinuedFractions.Alphabet

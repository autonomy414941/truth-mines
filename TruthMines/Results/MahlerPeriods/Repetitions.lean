module

public import TruthMines.Results.MahlerPeriods.DigitSeparation
public import TruthMines.Results.MahlerPeriods.WordCount

/-!
# The first repetition in a curve period

A shift between two equal, possibly overlapping, blocks can be
iterated until half-length blocks with disjoint supports agree.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Core.NumberTheory.Transcendence Filter

export TruthMines.Core.Combinatorics.Words (spread complexity_of_first_repetition)

variable {b : ℕ} {x : ℝ}

/-- The first repeated block of length n begins at an index growing
faster than any constant times n. This includes overlapping occurrences. -/
theorem first_repetition (hb : 1 < b) (hx : Irrational x)
    (hp : (x : ℂ) ∈ Curves.periodField) (C : ℕ) :
    ∀ᶠ n in atTop, ∀ i j : ℕ, i < j → j ≤ C * n →
      block (digit b x) n i ≠ block (digit b x) n j := by
  have ht : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    omega
  filter_upwards [ht.eventually (separated hb hx hp (C * 3 + 1)), eventually_ge_atTop 2]
    with n hn hn' i j hij hj h
  obtain ⟨k, hk, hk', hh⟩ := spread (n := n / 2) h hij (by omega)
  apply hn i k hk _ hh
  rw [add_mul, one_mul, mul_assoc]
  exact hk'.trans (Nat.add_le_add_right
    (hj.trans (Nat.mul_le_mul_left C (by omega))) _)

theorem complexity_growth (hb : 1 < b) (hx : Irrational x)
    (hp : (x : ℂ) ∈ Curves.periodField) :
    Tendsto (fun n : ℕ => (complexity b x n : ℝ) / n) atTop atTop :=
  complexity_of_first_repetition (finite_digits hb x) (first_repetition hb hx hp)

end TruthMines.MahlerPeriods.Digits

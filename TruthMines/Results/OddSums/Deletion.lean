module

public import TruthMines.Results.OddSums.Statement
public import TruthMines.Results.EvenSums.Scale

/-!
# Recording a marked message and a shortened vector of counts
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.OddSums

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} {s b : ℕ}

def spin (g : A → Word b) (u : Tuple s A) (k : Fin b) (i : Slots s) :=
  sign i.1 * sign (g (u i) k)

theorem spin_sq (g : A → Word b) (u : Tuple s A) (k : Fin b) (i : Slots s) :
    spin g u k i ^ 2 = 1 := by rw [spin, mul_pow, sq, sq, sign_sq, sign_sq, one_mul]

theorem centered_eq (j : Slots s) (g : A → Word b) (u : Tuple s A) (k : Fin b) :
    centered (digit j g u k) = (∑ i, spin g u k i) - spin g u k j := by
  have he (i : Slots s) : spin g u k i = 2 * (bit i.1 (g (u i) k) : ℝ) - 1 := by
    unfold spin
    generalize i.1 = d
    generalize g (u i) k = x
    cases d <;> cases x <;> norm_num [sign, bit]
  rw [← sum_erase_eq_sub (mem_univ j), centered, digit]
  simp only [he, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
    card_erase_of_mem (mem_univ _), card_univ, card_slots, Nat.cast_sum]

end TruthMines.Results.OddSums

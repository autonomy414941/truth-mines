module

public import TruthMines.OddSums.Design

/-!
# Recording a marked message and a shortened vector of counts
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddSums

open Finset Function Real
open scoped Classical

open EvenSums

variable {A : Type} {s b : ℕ}

abbrev Count (s : ℕ) := Fin (2*s)

def spin (g : A → Word b) (u : Tuple s A) (k : Fin b) (i : Slots s) :=
  sign i.1 * sign (g (u i) k)

theorem spin_sq (g : A → Word b) (u : Tuple s A) (k : Fin b) (i : Slots s) :
    spin g u k i ^ 2 = 1 := by rw [spin, mul_pow, sq, sq, sign_sq, sign_sq, one_mul]

def bit (d x : Bool) : ℕ := if d = x then 1 else 0

def digit (j : Slots s) (g : A → Word b) (u : Tuple s A) (k : Fin b) : Count s :=
  ⟨∑ i ∈ univ.erase j, bit i.1 (g (u i) k), by
    calc
      _ ≤ ∑ _i ∈ univ.erase j, 1 := by
        apply sum_le_sum
        intro i _
        unfold bit
        split <;> decide
      _ < 2*s := by
        rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,card_slots,smul_eq_mul,mul_one]
        have := j.2.isLt
        omega⟩

def centered (d : Count s) := 2 * (d.val:ℝ) - ((2*s-1:ℕ):ℝ)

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

theorem recover (j : Slots s) (g : A → Word b) {u v : Tuple s A} (hj : u j = v j)
    (hd : digit j g u = digit j g v) : delta g u = delta g v := by
  funext k
  have he := congrArg centered (congrFun hd k)
  simp only [centered_eq, spin, hj, signed_row] at he
  apply Fin.ext
  apply Nat.cast_injective (R := ℝ)
  linarith

end TruthMines.OddSums

module

public import TruthMines.OddSums.Deletion

/-!
# Omitting one slot preserves the variance bound on average
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddSums

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} {a b s : ℕ}

def square (i : Count s) := (centered i / 2)^2

def score (z : Fin b → Count s) := ∑ k, square (z k)

def meanCost (s : ℕ) := ((2*s-1:ℕ):ℝ) / 4

theorem remove_one (v : Slots s → ℝ) (hv : ∀ i, v i ^ 2 = 1) :
    ∑ j, ((∑ i, v i) - v j)^2 = (2*(s:ℝ)-2)*(∑ i, v i)^2 + 2*s := by
  simp only [sub_sq, hv, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    card_slots, nsmul_eq_mul, ← mul_sum]
  push_cast
  ring

theorem sum_score (g : A → Word b) (u : Tuple s A) :
    ∑ j, score (digit j g u) = (2*(s:ℝ)-2)*cost (delta g u) + b*s/2 := by
  have he (k : Fin b) : ∑ j, square (digit j g u k) =
      (2*(s:ℝ)-2)*(((delta g u k).val:ℝ)-s)^2 + s/2 := by
    simp only [square, centered_eq, div_pow, ← sum_div, remove_one _ (spin_sq g u k)]
    simp only [spin, signed_row]
    ring
  unfold score cost
  rw [sum_comm]
  simp_rw [he, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul]
  ring

variable [Fintype A]

theorem some_slot (hs : 2 ≤ s) (f : A → Word a) (g : A → Word b) :
    ∃ j : Slots s, ∑ u ∈ hits s f, score (digit j g u) ≤
      b * meanCost s * energy s f := by
  by_contra! h
  have hn : (univ : Finset (Slots s)).Nonempty :=
    ⟨(true,⟨0,by omega⟩),mem_univ _⟩
  have hi := sum_lt_sum_of_nonempty hn (fun j _ ↦ h j)
  rw [sum_const,card_univ,card_slots,nsmul_eq_mul,sum_comm] at hi
  simp_rw [sum_score, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hi
  have he := mul_le_mul_of_nonneg_left (cost_bound hs f g)
    (show 0 ≤ 2*(s:ℝ)-2 by have : (2:ℝ) ≤ s := by exact_mod_cast hs
                           linarith)
  unfold meanCost energy at *
  rw [Nat.cast_sub (by omega : 1 ≤ 2*s)] at hi
  push_cast at hi
  linarith

end TruthMines.OddSums

module

public import TruthMines.Results.FractionalDP.Step

/-!
# Evolution of the credit and discount
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

namespace Rates

variable {t d : ℕ} {A : Rates t d} {w : V → ℝ} {B P : Finset V} {G : SimpleGraph V} {x y : V}

theorem sum_fair (A : Rates t d) (G : SimpleGraph V) (P : Finset V)
    (w : V → ℝ) (x : V) (U : Finset V) :
    A.prob (w x) * (∑ i ∈ U, A.play G P w x true i) +
      (1-A.prob (w x)) * (∑ i ∈ U, A.play G P w x false i) = ∑ i ∈ U, w i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => play_fair _ _ _ _ _ _

theorem credit_fair (hx : x ∉ B) :
    A.prob (w x) * credit G B (insert x P) (A.play G P w x true) +
    (1-A.prob (w x)) * credit G B (insert x P) (A.play G P w x false) =
    credit G B P w := by
  have he : B ∩ insert x P = B ∩ P := by
    ext z
    simp only [mem_inter, mem_insert]
    grind
  unfold credit
  rw [he, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  rw [play_past (mem_inter.mp hi).2, play_past (mem_inter.mp hi).2,
    mul_left_comm, mul_left_comm (1-A.prob (w x)), ← mul_add]
  exact congrArg (w i * ·) (sum_fair _ _ _ _ _ _)

/-- Decisions outside B keep the balance fair, since all the first
factors in the credit are fixed at vertices already processed. -/
theorem balance_fair (hx : x ∉ B) :
    A.prob (w x) * A.balance G B (insert x P) (A.play G P w x true) +
    (1-A.prob (w x)) * A.balance G B (insert x P) (A.play G P w x false) =
    A.balance G B P w := by
  unfold balance
  linear_combination 2 * credit_fair (A := A) (G := G) (P := P) (w := w) hx -
    sum_fair A G P w x B

theorem credit_gain (h : A.Good w) (hx : x ∈ B) (hp : x ∉ P) :
    credit G B P w + w x * mass G B w x ≤
      credit G B (insert x P) (A.play G P w x false) := by
  have he : B ∩ insert x P = insert x (B ∩ P) := by
    ext z
    simp only [mem_inter, mem_insert]
    grind
  have hnp : x ∉ B ∩ P := fun e => hp (mem_inter.mp e).2
  unfold credit
  rw [he, sum_insert hnp, add_comm]
  have term (i : V) :
      w i * mass G B w i ≤ A.play G P w x false i * mass G B (A.play G P w x false) i :=
    mul_le_mul (h.miss_ge i)
      (sum_le_sum (fun j _ => h.miss_ge j)) (h.mass_nn i) ((h.play false).nn i)
  exact add_le_add (term x) (sum_le_sum fun i _ => term i)

/-- The new row pays for the increase in predecessor mass on the miss
branch. The hit branch will give zero weight to the monitored vertex. -/
theorem balance_gain (h : A.Good w) (hx : x ∈ B) (hp : x ∉ P) :
    A.balance G B P w ≤ A.balance G B (insert x P) (A.play G P w x false) := by
  have hs : ∑ j ∈ B, A.play G P w x false j ≤ (∑ j ∈ B, w j) + 2*w x*mass G B w x := by
    refine le_trans (sum_le_sum fun j _ => h.miss_extra j) ?_
    rw [sum_add_distrib, ← sum_filter, ← mul_sum]
    exact le_rfl
  unfold balance
  linarith [credit_gain (G := G) h hx hp]

end Rates

end TruthMines.Results.FractionalDP

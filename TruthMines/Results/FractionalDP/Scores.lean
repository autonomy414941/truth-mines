module

public import TruthMines.Results.FractionalDP.Balance

/-!
# One-step lower bounds on expected scores
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

namespace Rates

variable {t d : ℕ} {A : Rates t d} {w : V → ℝ} {B P : Finset V} {G : SimpleGraph V} {x y : V}

private theorem weighted_balance (h : A.Good w) (hp : x ∉ P) (hy : y ∉ P)
    (earlier : x ∈ B ↔ G.Adj x y) (live : w y ≤ A.c) :
    w y * A.balance G B P w ≤
      A.prob (w x) * (A.play G P w x true y *
        A.balance G B (insert x P) (A.play G P w x true)) +
      (1-A.prob (w x)) * (A.play G P w x false y *
        A.balance G B (insert x P) (A.play G P w x false)) := by
  by_cases e : x ∈ B
  · have eq : A.play G P w x true y = 0 := by
      simp only [play, ite_eq_left (show G.Adj x y ∧ y ∉ P ∧ w y ≤ A.c from
        ⟨earlier.mp e, hy, live⟩), ite_true]
    have fair := play_fair A G P w x y
    rw [eq, mul_zero, zero_add] at fair
    rw [eq, zero_mul, mul_zero, zero_add, ← mul_assoc, fair]
    exact mul_le_mul_of_nonneg_left (balance_gain h e hp) (h.nn y)
  have he := mt earlier.mpr e
  rw [play_far he, play_far he, mul_left_comm (A.prob (w x)),
    mul_left_comm (1-A.prob (w x)), ← mul_add, balance_fair e]

theorem score_avg (h : A.Good w) (sparse : Sparse G t B) (hp : x ∉ P)
    (hy : y ∉ P) (earlier : x ∈ B ↔ G.Adj x y)
    (live : ∑ j ∈ B, w j ≤ A.L → w y ≤ A.c) :
    A.score G B P w y ≤
      A.prob (w x) * A.score G B (insert x P) (A.play G P w x true) y +
      (1-A.prob (w x)) * A.score G B (insert x P) (A.play G P w x false) y := by
  have hq := A.prob_nn (h.nn x)
  have hr := (A.rest_pos (A.prob_cap (w x))).le
  have nn (b : Bool) : 0 ≤ A.score G B (insert x P) (A.play G P w x b) y :=
    score_nn (h.play b)
  have nn' := add_nonneg (mul_nonneg hq (nn true)) (mul_nonneg hr (nn false))
  by_cases hs : ∑ j ∈ B, w j ≤ A.L
  · by_cases hb : 0 ≤ A.balance G B P w
    · have lo (b : Bool) := score_floor (P := insert x P) (y := y) sparse
        (h.play (G := G) (P := P) (x := x) b) (h.sum_after hs b)
      refine le_trans ?_
        (add_le_add (mul_le_mul_of_nonneg_left (lo true) hq)
          (mul_le_mul_of_nonneg_left (lo false) hr))
      rw [score, ite_eq_left hs, max_eq_right hb, ← mul_div_assoc, ← mul_div_assoc,
        ← add_div]
      exact div_le_div_of_nonneg_right (weighted_balance h hp hy earlier (live hs))
        A.log_pos.le
    simpa only [score, ite_eq_left hs, max_eq_left (le_of_not_ge hb), mul_zero,
      zero_div] using nn'
  rw [score, ite_eq_right hs]
  exact nn'

theorem score_start (A : Rates t d) (G : SimpleGraph V) (size : #B ≤ d) (y : V) :
    A.target ≤ A.score G B ∅ (fun _ => A.p) y := by
  have h : ∑ _j ∈ B, A.p ≤ A.L/2 := by
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast size) A.init_pos.le).trans A.start
  rw [score, ite_eq_left (h.trans (by linarith [A.log_pos])), target, le_div_iff₀ A.log_pos,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right _ _)) A.init_pos.le
  simp only [balance, credit, inter_empty, sum_empty]
  linarith

end Rates

end TruthMines.Results.FractionalDP

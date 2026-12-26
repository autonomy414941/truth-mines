module

public import TruthMines.Results.FractionalDP.Credit

/-!
# A binary decision and its effect on live weights
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

namespace Rates

variable {t d : ℕ} {A : Rates t d} {w : V → ℝ} {B P : Finset V} {G : SimpleGraph V} {x y : V}

/-- Include x on the true branch and exclude x on the false branch.
Only live, unprocessed neighbors change. -/
def play (A : Rates t d) (G : SimpleGraph V) (P : Finset V)
    (w : V → ℝ) (x : V) (b : Bool) (j : V) : ℝ :=
  if G.Adj x j ∧ j ∉ P ∧ w j ≤ A.c then
    if b then 0 else w j / (1-A.prob (w x))
  else w j

theorem play_past (h : y ∈ P) (b : Bool) : A.play G P w x b y = w y :=
  ite_eq_right (fun e => e.2.1 h)

theorem play_far (h : ¬ G.Adj x y) (b : Bool) : A.play G P w x b y = w y :=
  ite_eq_right (fun e => h e.1)

theorem play_self (b : Bool) : A.play G P w x b x = w x :=
  play_far (G.loopless.irrefl x) b

theorem play_fair (A : Rates t d) (G : SimpleGraph V) (P : Finset V)
    (w : V → ℝ) (x i : V) :
    A.prob (w x) * A.play G P w x true i +
      (1-A.prob (w x)) * A.play G P w x false i = w i := by
  have hp := (A.rest_pos (A.prob_cap (w x))).ne'
  unfold play
  split
  · simp [mul_div_cancel₀ _ hp]
  ring

theorem Good.miss_ge (h : A.Good w) (i : V) :
    w i ≤ A.play G P w x false i := by
  unfold play
  split
  · simp only [Bool.false_eq_true, ite_false]
    rw [le_div_iff₀ (A.rest_pos (A.prob_cap (w x)))]
    nlinarith [mul_nonneg (h.nn i) (A.prob_nn (h.nn x))]
  exact le_rfl

theorem Good.play_le (h : A.Good w) (i : V) (b : Bool) :
    A.play G P w x b i ≤ 2*w i := by
  unfold play
  split
  · cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [div_le_iff₀ (A.rest_pos (A.prob_cap (w x)))]
      have hp : A.prob (w x) ≤ 1/2 := by linarith [A.prob_cap (w x), A.cap]
      nlinarith [mul_le_mul_of_nonneg_right hp (h.nn i)]
    · simpa using mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (h.nn i)
  linarith [h.nn i]

theorem Good.play (h : A.Good w) (b : Bool) : A.Good (A.play G P w x b) := by
  intro i
  constructor
  · unfold Rates.play
    split
    · cases b
      · exact div_nonneg (h.nn i) (A.rest_pos (A.prob_cap (w x))).le
      exact le_rfl
    exact h.nn i
  by_cases e : G.Adj x i ∧ i ∉ P ∧ w i ≤ A.c
  · exact (h.play_le i b).trans (by linarith [e.2.2])
  simpa only [Rates.play, ite_eq_right e] using h.ub i

theorem Good.sum_after (h : A.Good w) (hs : ∑ i ∈ B, w i ≤ A.L) (b : Bool) :
    ∑ i ∈ B, A.play G P w x b i ≤ 2*A.L := by
  apply le_trans (sum_le_sum fun i _ => h.play_le i b)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

/-- A miss increases a neighbor's weight by at most twice the product
of its old weight and that of the vertex making the decision. -/
theorem Good.miss_extra (h : A.Good w) (i : V) :
    A.play G P w x false i ≤ w i + if G.Adj x i then 2 * w x * w i else 0 := by
  by_cases e : G.Adj x i
  · rw [ite_eq_left e]
    unfold Rates.play
    split
    · simp only [Bool.false_eq_true, ite_false]
      rw [div_le_iff₀ (A.rest_pos (A.prob_cap (w x)))]
      have hp : A.prob (w x) ≤ 1/2 := by linarith [A.prob_cap (w x), A.cap]
      have hq : 1 ≤ (1+2*w x) * (1-A.prob (w x)) := by
        nlinarith [mul_le_mul_of_nonneg_left hp (h.nn x), A.prob_le (h.nn x)]
      nlinarith [mul_le_mul_of_nonneg_left hq (h.nn i)]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (h.nn x)) (h.nn i))
  simp [play_far e, e]

end Rates

end TruthMines.Results.FractionalDP

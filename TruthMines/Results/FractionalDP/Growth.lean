module

public import TruthMines.Results.FractionalDP.Order

/-!
# The growth bound follows the order of decisions
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

variable {t d : ℕ} {S : Scheme V t d} {A : Rates t d}
    {w : V → ℝ} {P I : Finset V} {x y : V}

namespace Rates

private theorem scale_step (good : A.Good w) (b : Bool) :
    A.play S.G P w x b y ≤ w y *
      Real.exp ((1+2*A.c)*(if S.G.Adj x y then w x else 0)) := by
  by_cases e : S.G.Adj x y
  · rw [ite_eq_left e]
    unfold play
    split
    · cases b
      · simp only [Bool.false_eq_true, ite_false]
        rw [div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_left _ (good.nn y)
        exact (A.scale_le (A.prob_nn (good.nn x)) (A.prob_cap _)).trans
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (A.prob_le (good.nn x)) A.coef_pos.le))
      · exact mul_nonneg (good.nn y) (Real.exp_pos _).le
    exact le_mul_of_one_le_right (good.nn y)
      (Real.one_le_exp_iff.mpr (mul_nonneg A.coef_pos.le (good.nn x)))
  simp [play_far e, e]

theorem Growth.step (h : A.Growth S P w) (good : A.Good w)
    (first : S.First P x) (b : Bool) :
    A.Growth S (insert x P) (A.play S.G P w x b) := by
  intro y hy
  have hn : y ∉ P := fun e => hy (mem_insert_of_mem e)
  rw [first.load_step hn, mul_add, Real.exp_add, ← mul_assoc]
  exact (scale_step (S := S) good b).trans
    (mul_le_mul_of_nonneg_right (h y hn) (Real.exp_pos _).le)

/-- Scores are compatible with the actual inclusion probability. -/
theorem Growth.available (h : A.Growth S P w) (good : A.Good w) (hy : y ∉ P) :
    A.score S.G (S.pred y) P w y ≤ A.prob (w y) := by
  by_cases hs : ∑ i ∈ S.pred y, w i ≤ A.L
  · rw [prob, ite_eq_left (h.live good hy hs)]
    exact score_le (S.sparse y) good
  rw [score, ite_eq_right hs]
  exact A.prob_nn (good.nn y)

end Rates

/-- Processed vertices, those selected among them, and all current weights. -/
structure State (V : Type*) where
  past : Finset V
  selected : Finset V
  w : V → ℝ

namespace State

def start (A : Rates t d) : State V := ⟨∅, ∅, fun _ => A.p⟩

def next (U : State V) (A : Rates t d) (S : Scheme V t d) (x : V) (b : Bool) : State V :=
  ⟨insert x U.past, if b then insert x U.selected else U.selected, A.play S.G U.past U.w x b⟩

/-- Once a decision has been made, read its actual outcome. -/
def value (U : State V) (A : Rates t d) (S : Scheme V t d) (y : V) : ℝ :=
  if y ∈ U.past then (if y ∈ U.selected then 1 else 0)
  else A.score S.G (S.pred y) U.past U.w y

structure Valid (U : State V) (A : Rates t d) (S : Scheme V t d) : Prop where
  good : A.Good U.w
  growth : A.Growth S U.past U.w
  subset : U.selected ⊆ U.past
  indep : S.G.IsIndepSet U.selected
  blocked : ∀ i ∈ U.selected, ∀ j ∉ U.past, S.G.Adj i j → A.prob (U.w j) = 0

end State

end TruthMines.Results.FractionalDP

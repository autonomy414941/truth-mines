module

public import TruthMines.Results.FractionalDP.Growth

/-!
# Preservation of independence and blocked choices
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

variable {t d : ℕ} {S : Scheme V t d} {A : Rates t d}
    {w : V → ℝ} {P I : Finset V} {x y : V}

namespace State

variable {U : State V}

theorem valid_start (A : Rates t d) (S : Scheme V t d) : (start A).Valid A S := by
  constructor
  · intro j
    exact ⟨A.init_pos.le, show A.p ≤ 2*A.c by linarith [A.init_le, A.cap_pos]⟩
  · intro j hj
    simp [start, Scheme.load]
  · exact empty_subset _
  · simp [start]
  simp [start]

private theorem stay_zero {b : Bool} (h : A.prob (w y) = 0) :
    A.prob (A.play S.G P w x b y) = 0 := by
  unfold Rates.play
  split
  next e =>
    rw [Rates.prob, ite_eq_left e.2.2] at h
    cases b <;> simp [h, Rates.prob]
  exact h

private theorem hit_zero (hy : y ∉ P) (e : S.G.Adj x y) :
    A.prob (A.play S.G P w x true y) = 0 := by
  by_cases live : w y ≤ A.c
  · simp [Rates.play, Rates.prob, hy, e, live]
  simp [Rates.play, Rates.prob, live]

theorem Valid.next (h : U.Valid A S) (first : S.First U.past x) (b : Bool)
    (supp : b = true → 0 < A.prob (U.w x)) :
    (U.next A S x b).Valid A S := by
  refine ⟨h.good.play b, h.growth.step h.good first b, ?_, ?_, ?_⟩
  · cases b
    · exact h.subset.trans (subset_insert _ _)
    exact insert_subset_insert _ h.subset
  · cases b
    · exact h.indep
    have pos := supp rfl
    refine S.G.isIndepSet_iff.mpr ?_
    intro i hi j hj ne he
    change i ∈ insert x U.selected at hi
    change j ∈ insert x U.selected at hj
    rcases mem_insert.mp hi with ei | hi'
    · subst i
      exact pos.ne' (h.blocked _ ((mem_insert.mp hj).resolve_left ne.symm) _ first.fresh he.symm)
    rcases mem_insert.mp hj with ej | hj'
    · subst j
      exact pos.ne' (h.blocked _ hi' _ first.fresh he)
    exact (S.G.isIndepSet_iff.mp h.indep) hi' hj' ne he
  intro i hi j hj he
  have hn : j ∉ U.past := fun e => hj (mem_insert_of_mem e)
  cases b
  · exact stay_zero (h.blocked i hi j hn he)
  change i ∈ insert x U.selected at hi
  rcases mem_insert.mp hi with rfl | hi
  · exact hit_zero hn he
  exact stay_zero (h.blocked i hi j hn he)

theorem bounds (h : A.Good U.w) (S : Scheme V t d) (y : V) :
    0 ≤ U.value A S y ∧ U.value A S y ≤ 1 := by
  unfold value
  split
  · split <;> norm_num
  exact ⟨Rates.score_nn h,
    (Rates.score_le (S.sparse y) h).trans (by linarith [h.ub y, A.cap])⟩

theorem Valid.value_avg (h : U.Valid A S) (first : S.First U.past x) (y : V) :
    U.value A S y ≤
      A.prob (U.w x) * (U.next A S x true).value A S y +
      (1-A.prob (U.w x)) * (U.next A S x false).value A S y := by
  by_cases hy : y ∈ U.past
  · have ne : y ≠ x := fun e => first.fresh (e ▸ hy)
    simp only [value, State.next, hy, ite_true, Bool.false_eq_true, ite_false, mem_insert,
      ne, false_or]
    exact le_of_eq (by ring)
  by_cases e : y = x
  · subst y
    have hn : x ∉ U.selected := fun e => hy (h.subset e)
    simpa [value, State.next, hn, hy] using h.growth.available h.good hy
  simpa only [value, State.next, mem_insert, e, hy, or_self, ite_false] using
    Rates.score_avg h.good (S.sparse y) first.fresh hy (first.mem hy)
      (h.growth.live h.good hy)

end State

end TruthMines.Results.FractionalDP

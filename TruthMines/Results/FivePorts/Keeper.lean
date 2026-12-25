module

public import TruthMines.Results.FivePorts.Play

/-!
# A winner in every run of a nonempty subfamily
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

variable {r : Rule} {p e : Word} {u v : Hands}

theorem Win.short {i : Actor} {w : Word} (h : i ≠ .main)
    (hw : w = solo r p (u i)) : Win r p u i w := by
  cases i with
  | main => contradiction
  | one | two => exact hw

/-- If every script in a nonempty family is short, the first caller
sees exactly its solo reply. Empty scripts win without a call. -/
theorem short_winner (t : Plan) (s : Actor → Prop)
    (somebody : ∃ i, s i) (absent : ¬ s .main)
    (h : Play r t.init (mask t.script s) v e) :
    ∃ i, s i ∧ Win r t.init t.script i (v i) := by
  generalize eq : mask t.script s = q at h
  generalize hp : t.init = p at *
  cases h with
  | done =>
    obtain ⟨i,hi⟩ := somebody
    have ne : i ≠ .main := by rintro rfl; contradiction
    have emp := congrFun eq i
    simp [mask,hi,empty] at emp
    exact ⟨i,hi,Win.short ne (by simp [empty,emp,solo])⟩
  | @step p u v e i x h =>
    have g := congrFun eq i
    simp [mask,put] at g
    have hi : s i := by by_contra hn; simp [hn] at g
    simp [hi] at g
    have ne : i ≠ .main := by rintro rfl; contradiction
    have len := t.short i ne
    rw [g,List.length_cons] at len
    have hu := List.eq_nil_of_length_eq_zero (show (u i).length = 0 by omega)
    exact ⟨i,hi,Win.short ne (by simp [put,g,hu,h.idle hu,solo])⟩

theorem keeper (t : Plan) (s : Actor → Prop)
    (somebody : ∃ i, s i) (h : Play r t.init (mask t.script s) v e) :
    ∃ i, s i ∧ Win r t.init t.script i (v i) := by
  by_cases a : s .main
  · by_contra! f
    have eq : mask t.script s = trim t.script (decide (s .one)) (decide (s .two)) := by
      funext i
      cases i <;> simp [mask,trim,hands,a]
    rw [eq] at h
    exact f .main a ⟨_,_,v,e,h,rfl,fun hx => f .one (of_decide_eq_true hx),
      fun hx => f .two (of_decide_eq_true hx)⟩
  · exact short_winner t s somebody a h

/-- This predicate treats a non-existent good plan as a universal
indistinguishability assertion. -/
def Resistant (r : Rule) := ∀ t : Plan, Success r t.init t.script

theorem Resistant.test (h : Resistant r)
    (p : Word) (u : Hands)
    (a : ∀ i j x, x ∈ u i → x ∈ u j → i = j)
    (b : ∀ i, i ≠ .main → (u i).length ≤ 1) :
    Success r p u := h ⟨p,u,a,b⟩

end TruthMines.Results.FivePorts

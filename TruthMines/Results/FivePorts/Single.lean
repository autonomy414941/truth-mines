module

public import TruthMines.Results.FivePorts.Tree
public import TruthMines.Results.FivePorts.Replies

/-!
# Constraints from ordinary solo tests
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

variable {r : Rule} {p e : Word} {u v : Hands}

def Legal (d x y : Word) : Prop :=
  (d ++ (x ++ y)).Nodup ∧ x.length ≤ 1 ∧ y.length ≤ 1

instance (d x y : Word) : Decidable (Legal d x y) := by
  unfold Legal
  infer_instance

theorem Legal.pass {d x y : Word} (h : Legal d x y) (R : Resistant r) (p : Word) :
    Success r p (hands d x y) := by
  apply R.test
  · have g := (List.nodup_append.mp h.1).2
    have k := (List.nodup_append.mp g.1).2.2
    intro i j z hi hj
    cases i <;> cases j <;> try rfl
    · exact (g.2 z hi z (List.mem_append.mpr (.inl hj)) rfl).elim
    · exact (g.2 z hi z (List.mem_append.mpr (.inr hj)) rfl).elim
    · exact (g.2 z hj z (List.mem_append.mpr (.inl hi)) rfl).elim
    · exact (k z hi z hj rfl).elim
    · exact (g.2 z hj z (List.mem_append.mpr (.inr hi)) rfl).elim
    · exact (k z hj z hi rfl).elim
  · intro i ne
    cases i
    · contradiction
    · exact h.2.1
    · exact h.2.2

theorem Resistant.meet (R : Resistant r) (p d x y : Word) (h : Legal d x y) :
    clash r p (hands d x y) :=
  (h.pass R p).clash

theorem Play.extends (h : Play r p u v e) : values r p ⊆ values r e := by
  induction h with
  | done => exact Subset.rfl
  | step _ _ _ ih => exact Subset.trans (by rw [values]; exact subset_insert _ _) ih

theorem Play.received (h : Play r p u v e) (i : Actor) {x : Name} (hx : x ∈ v i) :
    x ∈ values r e := by
  induction h with
  | done => exact False.elim (List.not_mem_nil hx)
  | step j y h ih =>
    by_cases e : i = j
    · subst j
      simp only [put,ite_true,List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact h.extends (by rw [values]; exact mem_insert_self _ _)
      · exact ih hx
    · exact ih (by simpa [put,e] using hx)

theorem Play.first (h : Play r p u v e) (j : Actor) (ne : u j ≠ [])
    (short : ∀ i, (u i).length ≤ 1) :
    ∃ i, u i ≠ [] ∧ v i = solo r p (u i) := by
  cases h with
  | done => exact (ne rfl).elim
  | @step p q t _ i x h =>
    have g := short i
    simp [put] at g
    exact ⟨i,by simp [put],by simp [put,g,h.idle g,solo]⟩

theorem Witness.first {x : Name} {a b : Word}
    (sa : a.length ≤ 1) (sb : b.length ≤ 1) {w : Word}
    (h : Witness r p (hands [x] a b) w) : w = [r (x::p)] := by
  obtain ⟨d,f,v,e,run,rfl,u,z⟩ := h
  obtain ⟨i,hi,he⟩ := run.first .main (by simp [trim,hands]) (by
    intro j
    cases j <;> cases d <;> cases f <;> simp [trim,hands,sa,sb])
  cases i with
  | main => exact he
  | one =>
    cases d
    · exact (hi rfl).elim
    · exact (u rfl he).elim
  | two =>
    cases f
    · exact (hi rfl).elim
    · exact (z rfl he).elim

/-- At most two new labels can survive separately after a call. Else
the three-singleton test must return all three in one execution. -/
theorem Resistant.degree (R : Resistant r) (B : Bounded r) (a b c d : Name)
    (h : Legal [b] [c] [d]) (ne : ¬repeat4 a b c d) :
    ¬ (r [b,a] = b ∧ r [c,a] = c ∧ r [d,a] = d) := by
  rintro ⟨eb,ec,ed⟩
  obtain ⟨v,e,run,ok⟩ := h.pass R [a]
  have x := Witness.first h.2.1 h.2.2 (ok .main)
  have y : v .one = [r [c,a]] := ok .one
  have z : v .two = [r [d,a]] := ok .two
  have g : r [a] = a := by simpa using B.valid a []
  exact ne (more (B.limit e)
    (run.extends (by simp [values,g]))
    (run.received .main (by rw [x,eb]; simp))
    (run.received .one (by rw [y,ec]; simp))
    (run.received .two (by rw [z,ed]; simp)))

end TruthMines.Results.FivePorts

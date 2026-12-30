module

public import TruthMines.Core.Automata.MergeGraph

/-!
# Minimum merging time of a subset

The shortest word sending a set to a common state. Realize its
minimum in a synchronizing automaton, relate it to the merge
graph, and bound the additional time under preimages. The
two-point omission lemma is independent of any fiber-size
hypothesis.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Core.Automata.SubsetReset

variable {Q α : Type*} {A : Automaton Q α} {F : Finset Q} {t : ℕ}

/-- The shortest time to send all the elements of a cell to one state. -/
noncomputable def time (A : Automaton Q α) (F : Finset Q) : ℕ :=
  sInf {j | ∃ (w : List α) (x : Q), w.length = j ∧ ∀ z ∈ F, A.eval z w = x}

lemma time_le {w : List α} {x : Q} (h : ∀ z ∈ F, A.eval z w = x) :
    time A F ≤ w.length :=
  Nat.sInf_le ⟨w, x, rfl, h⟩

lemma realize (hs : A.IsSynchronizing) (F : Finset Q) :
    ∃ (w : List α) (x : Q), w.length = time A F ∧ ∀ z ∈ F, A.eval z w = x := by
  obtain ⟨w, x, hw⟩ := hs
  exact Nat.sInf_mem (s := {j | ∃ (u : List α) (y : Q), u.length = j ∧
    ∀ z ∈ F, A.eval z u = y}) ⟨w.length, w, x, rfl, fun z _ => hw z⟩

lemma time_singleton (A : Automaton Q α) (x : Q) : time A {x} = 0 :=
  Nat.eq_zero_of_le_zero (time_le (w := []) (x := x) (by simp))

lemma edge (hs : A.IsSynchronizing) (ht : time A F ≤ t)
    {x y : Q} (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) :
    A.AreMergedWithin t x y := by
  obtain ⟨w, z, hw, he⟩ := realize hs F
  exact ⟨hne, w, hw.le.trans ht, (he _ hx).trans (he _ hy).symm⟩

variable [Fintype Q] [DecidableEq Q]

lemma time_pull (hs : A.IsSynchronizing) (F : Finset Q) (v : List α) :
    time A (A.preimage F v) ≤ time A F + v.length := by
  obtain ⟨w, x, hw, he⟩ := realize hs F
  have h : ∀ z ∈ A.preimage F v, A.eval z (v ++ w) = x := by
    intro z hz
    rw [A.eval_append]
    exact he _ (A.mem_preimage.mp hz)
  exact (time_le h).trans (by rw [List.length_append, hw, add_comm])

/-- A missing output can be erased before taking a word preimage. -/
lemma preimage_subset_erase_of_miss {v : List α} {y : Q}
    (hm : y ∉ A.image univ v) :
    A.preimage F v ⊆ A.preimage (F.erase y) v := by
  intro z hz
  exact A.mem_preimage.mpr (mem_erase.mpr
    ⟨fun he => hm (A.mem_image.mpr ⟨z, mem_univ _, he⟩), A.mem_preimage.mp hz⟩)

/-- Omitting one element of a pair leaves a preimage merged by the
omitting word itself. -/
lemma time_of_miss {v : List α} {y : Q} (hc : F.card ≤ 2)
    (hy : y ∈ F) (hm : y ∉ A.image univ v) :
    time A (A.preimage F v) ≤ v.length := by
  by_cases h : (A.preimage F v).Nonempty
  · obtain ⟨p, hp⟩ := h
    apply time_le (x := A.eval p v)
    have hcard : (F.erase y).card ≤ 1 := by rw [card_erase_of_mem hy]; omega
    have mem (z) (hz : z ∈ A.preimage F v) : A.eval z v ∈ F.erase y :=
      A.mem_preimage.mp (preimage_subset_erase_of_miss hm hz)
    exact fun z hz => card_le_one.mp hcard _ (mem _ hz) _ (mem _ hp)
  · apply time_le (x := y)
    exact fun z hz => (h ⟨z, hz⟩).elim

end TruthMines.Core.Automata.SubsetReset

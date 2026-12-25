module

public import TruthMines.Results.BinarySinkReset.Tail

@[expose] public section

/-!
Access to the distinguished position suffices for synchronization
after attaching the path.
-/

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.BinarySinkReset.Body

variable {X : Type} (G : Body X) {k : ℕ}

private lemma drive (k : ℕ) {x : Option X} {w : List Bool} (h : G.eval x w = none) :
    ∃ v, (G.machine k).eval (home k x) v = sink X k := by
  induction w generalizing x with
  | nil =>
    change x = none at h
    subst x
    exact ⟨bs k,G.path k le_rfl⟩
  | cons b w ih =>
    cases x with
    | none => exact ⟨bs k,G.path k le_rfl⟩
    | some x =>
      obtain ⟨v,hv⟩ := ih (x := G.step (some x) b) h
      exact ⟨b::v,hv⟩

private lemma access (h : ∀ x, ∃ w, G.eval x w = none) (s : State X k) :
    ∃ v, (G.machine k).eval s v = sink X k := by
  have hh (x : Option X) : ∃ v, (G.machine k).eval (home k x) v = sink X k := by
    obtain ⟨w,hw⟩ := h x
    exact G.drive k hw
  cases s with
  | inl x => exact hh (some x)
  | inr i =>
    by_cases hi : i.val = k
    · exact ⟨[],congrArg Sum.inr (Fin.ext hi)⟩
    obtain ⟨w,hw⟩ := hh (G.step none false)
    exact ⟨false::w,by simpa [machine,hi] using hw⟩

private lemma all_access [DecidableEq X] (h : ∀ x, ∃ w, G.eval x w = none)
    (S : Finset (State X k)) : ∃ v, ∀ s ∈ S, (G.machine k).eval s v = sink X k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert x S _ ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,hv⟩ := G.access h ((G.machine k).eval x w)
    refine ⟨w++v,fun y hy => ?_⟩
    rw [Automaton.eval_append]
    rcases mem_insert.mp hy with rfl|hs
    · exact hv
    rw [hw y hs,G.sink_eval]

lemma synchronizes [Fintype X] [DecidableEq X] (h : ∀ x, ∃ w, G.eval x w = none) (k : ℕ) :
    (G.machine k).IsSynchronizing := by
  obtain ⟨v,hv⟩ := G.all_access h (k := k) univ
  exact ⟨v,sink X k,fun s => hv s (mem_univ _)⟩

end TruthMines.Results.BinarySinkReset.Body

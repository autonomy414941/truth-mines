module

public import TruthMines.Results.OddPeriodReset.Machine

@[expose] public section

/-!
Each state can reach the sink. Concatenating suitable words
synchronizes the whole automaton, since the sink is absorbing.
-/

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.OddPeriodReset

variable {d k : ℕ} [NeZero d]

private lemma finish (x : State d k) (hx : loc x = 0) : ∃ w, (machine d k).eval x w = sink d k := by
  by_cases he : x = sink d k
  · exact ⟨[],he⟩
  have hh : level x < k :=
    lt_of_le_of_ne (level_le x) (fun h => he (state_ext hx h))
  have hs : (machine d k).step x false = path d (level x+1) hh := by
    apply state_ext <;> simp [machine,hx,he,hh]
  obtain ⟨w,hw⟩ := finish (path d (level x+1) hh) rfl
  exact ⟨false::w,by rw [Automaton.eval_cons,hs,hw]⟩
termination_by k-level x
decreasing_by simp only [level_path]; omega

private lemma reach (x : State d k) : ∃ w, (machine d k).eval x w = sink d k := by
  obtain ⟨w,hw⟩ := to_zero (loc x)
  by_cases he : (machine d k).eval x w = sink d k
  · exact ⟨w,he⟩
  obtain ⟨v,hv⟩ := finish _ ((slot_eval he).trans hw)
  exact ⟨w++v,by rw [Automaton.eval_append,hv]⟩

private lemma simultaneous (S : Finset (State d k)) :
    ∃ w, ∀ x ∈ S, (machine d k).eval x w = sink d k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert a S _ ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,hv⟩ := reach ((machine d k).eval a w)
    refine ⟨w++v,fun x hx => ?_⟩
    rw [Automaton.eval_append]
    rcases mem_insert.mp hx with rfl|hs
    · exact hv
    rw [hw x hs,sink_eval]

lemma synchronizes (d k : ℕ) [NeZero d] : (machine d k).IsSynchronizing := by
  obtain ⟨w,hw⟩ := simultaneous (d := d) (k := k) univ
  exact ⟨w,sink d k,fun x => hw x (mem_univ _)⟩

end TruthMines.Results.OddPeriodReset

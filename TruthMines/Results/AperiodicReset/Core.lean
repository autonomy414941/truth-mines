module

public import TruthMines.Results.AperiodicReset.BlockCost

/-!
# The strongly connected part

This auxiliary estimate is deliberately weaker than Volkov's published
bound. It suffices to check the general result without assuming any
external theorem about the strongly connected case.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset

universe u

variable {α : Type*}

private lemma strong (n : ℕ) {Q : Type u} [Fintype Q] [Nonempty Q] (hn : Fintype.card Q = n)
    (A : Automaton Q α) (ha : Aperiodic A) (hc : A.IsStronglyConnected) :
    ∃ w : List α, A.IsResetWord w ∧ 8*w.length + 6 ≤ 3*n^2+3*n := by
  classical
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    rcases subsingleton_or_nontrivial Q with ht|ht
    · obtain ⟨x⟩ := ‹Nonempty Q›
      have hh := Fintype.card_le_one_iff_subsingleton.mpr ht
      have hp := Fintype.card_pos (α := Q)
      exact ⟨[],⟨x,fun y => Subsingleton.elim _ _⟩,by rw [show n = 1 by omega]; simp⟩
    obtain ⟨G,p,q,hpq⟩ := orientation ha
    let : Fintype G.Blocks := Fintype.ofSurjective G.proj G.onto
    have : Nonempty G.Blocks := ⟨G.proj p⟩
    have hm : Fintype.card G.Blocks < n := by
      rw [← hn]
      apply Fintype.card_lt_of_surjective_not_injective G.proj G.onto
      intro hi
      have he := hi (Orientation.same hpq)
      exact (ne_of_lt (G.up hpq)) (congrArg G.height he)
    have hf : Aperiodic G.factor := ha.project G.proj G.onto G.project
    obtain ⟨v,⟨b,hb⟩,hl⟩ := ih _ hm rfl G.factor hf (G.connected hc)
    obtain ⟨w,hw,hw'⟩ := Orientation.block_cost hc b
    have hs : A.image univ v ⊆ G.fiber b := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := A.mem_image.mp hy
      rw [Orientation.mem_fiber,G.project,hb]
    refine ⟨v++w,(A.isResetWord_iff_card_image_univ_le_one _).mpr ?_,?_⟩
    · rw [A.image_append]
      exact (card_le_card (A.image_subset_image hs w)).trans hw
    rw [List.length_append,← hn]
    omega

variable {Q : Type u} [Fintype Q] {A : Automaton Q α}

lemma core (hs : A.IsSynchronizing) (ha : Aperiodic A) :
    ∃ w : List α, A.sinkAutomaton.IsResetWord w ∧
      8*w.length + 6 ≤ 3*(#A.sinkFinset)^2+3*#A.sinkFinset := by
  classical
  obtain ⟨x,hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hs
  have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  have hp : Aperiodic A.sinkAutomaton := by
    intro w y
    have hh : Function.Semiconj (fun z : A.SinkState => z.val)
        (act A.sinkAutomaton w) (act A w) := fun z => A.sinkAutomaton_eval_val z w
    obtain ⟨i,hi⟩ := ha w y.val
    refine ⟨i,Subtype.ext ?_⟩
    exact (hh.iterate_right (i+1) y).trans (hi.trans (hh.iterate_right i y).symm)
  exact strong _ (Fintype.card_coe _) _ hp A.sinkAutomaton_isStronglyConnected

end TruthMines.Results.AperiodicReset

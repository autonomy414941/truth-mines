import TruthMines.FinitelyGeneratedReset.Necessity

/-!
# Counterexamples to the proposed n−1 bound for finitely generated automata
-/

open TruthMines.CernyCubicResetBound

namespace TruthMines.FinitelyGeneratedReset

/-- At every even order n ≥ 4, a strongly connected binary DFA whose
reset language is generated as a two-sided ideal by an explicit finite
set, with shortest reset word of length n. -/
theorem finitely_generated_reset (d : ℕ) (hd : 0 < d) :
    Fintype.card (State d) = 2*d+2 ∧
    (dfa d).IsStronglyConnected ∧
    (∀ w, (dfa d).IsResetWord w ↔ ∃ g ∈ generators d, g <:+: w) ∧
    (dfa d).IsSynchronizing ∧
    (dfa d).resetThreshold = Fintype.card (State d) := by
  have hc : Fintype.card (State d) = 2*d+2 := by simp [State]
  have hg : two (d-1) ++ gap d ∈ generators d :=
    mem_generators.mpr (.inr (.inr ⟨d,by omega,rfl⟩))
  have hr := reset_generator hd hg
  have hs : (dfa d).IsSynchronizing := ⟨_,hr⟩
  refine ⟨hc,connected hd,fun w => ⟨covered_of_reset hd,reset_of_covered hd⟩,hs,?_⟩
  rw [hc]
  apply le_antisymm
  · have := (dfa d).resetThreshold_le_of_isResetWord hr
    simp only [two,List.length_append,List.length_singleton,gap_length] at this
    omega
  obtain ⟨w,hw,hrw⟩ := (dfa d).exists_resetWord_of_isSynchronizing hs
  obtain ⟨v,hv,he⟩ := covered_of_reset hd hrw
  rw [← hw]
  exact (length_generator hd hv).1.trans he.length_le

end TruthMines.FinitelyGeneratedReset

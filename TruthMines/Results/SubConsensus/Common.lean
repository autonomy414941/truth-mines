module

public import TruthMines.Results.SubConsensus.Tandem

/-!
# A common possible decision despite unequal memory
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

variable {P I K V : Type} {x y : Config P (bank I K V) Bool} {i : I} {p q : P}

variable {n : ℕ}

/-- Make progress until some process decides. If an ordinary step is
available we can take it. When all steps are pulses on the disputed
instance we can use either one or two of them. -/
theorem common [Fintype P] [Nontrivial P] (h : Together i x y) (s : State.Link (cell x i) (cell y i))
    (hf : Fuel x n) : ∃ d, x.Possible d ∧ y.Possible d := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases next : ∀ p : P, Press i p x
    · obtain ⟨p,q,hpq⟩ := exists_pair_ne P
      obtain ⟨v,f,e⟩ := next p
      obtain ⟨m,hm,hf'⟩ := hf.step e
      rcases s.advance with a | a
      · obtain ⟨h',s'⟩ := h.single (next p) a
        obtain ⟨d,l,r⟩ := ih m hm h' s' hf'
        exact ⟨d,l.of_next,r.of_next⟩
      · obtain ⟨w,g,e'⟩ := next q
        obtain ⟨k,hk,hf''⟩ := hf'.step ((Config.other hpq.symm).trans e')
        obtain ⟨h',s'⟩ := h.double (next p) (next q) hpq.symm a
        obtain ⟨d,l,r⟩ := ih k (hk.trans hm) h' s' hf''
        exact ⟨d,l.of_next.of_next,r.of_next.of_next⟩
    push Not at next
    obtain ⟨p,hp⟩ := next
    cases e : x.pc p with
    | done d =>
      exact ⟨d,⟨[],p,e⟩,[],p,(congrFun h.localEq p).symm.trans e⟩
    | ask c f =>
      obtain ⟨h',s'⟩ := h.silent s e hp
      obtain ⟨m,hm,hf'⟩ := hf.step e
      obtain ⟨d,l,r⟩ := ih m hm h' s' hf'
      exact ⟨d,l.of_next,r.of_next⟩

/-- After two silent calls in opposite orders the two configurations
have identical private states. Their memories are related at one cell. -/
theorem exchange (ne : p ≠ q) {a b : Op} {f g : Letter → Tree P (bank I K V) Bool}
    (hp : x.pc p = .ask (.use i a) f) (hq : x.pc q = .ask (.use i b) g)
    (ha : State.Silent a) (hb : State.Silent b) :
    let l := (x.move p).move q
    let r := (x.move q).move p
    Together i l r ∧ (State.Link (cell l i) (cell r i) ∨ cell l i = cell r i) := by
  have hp' := (Config.other (x := x) ne).trans hp
  have hq' := (Config.other (x := x) ne.symm).trans hq
  dsimp only
  rw [Config.moved hq',Config.moved hp',Config.moved hp,Config.moved hq]
  refine ⟨⟨?_,rfl,rfl,?_⟩,?_⟩
  · simp only [Call.eval,bank,device,State.silent_reply ha,State.silent_reply hb]
    exact update_comm ne _ _ _
  · intro j hj
    simp only [Call.eval,update_of_ne hj]
  · simp only [cell,Call.eval,update_self]
    exact State.outcomes ha hb (cell x i)

end TruthMines.Results.SubConsensus

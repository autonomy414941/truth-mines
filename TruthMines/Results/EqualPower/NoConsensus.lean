module

public import TruthMines.Results.EqualPower.Descent
public import TruthMines.Results.EqualPower.Together

/-!
# No binary consensus from the product
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Joint

variable {I K V : Type}

variable {x y : C I K V} {p q : Bool} {i : I} {s t : Dor} {n : ℕ}
  {a b : Ticket} {f g : Letter → Code I K V}


variable {team : Bool → Bool}

theorem active_cmd (hs : x.Split team) (hf : Fuel x n) (ht : team p ≠ team q)
    {c : Command} (hp : x.pc p = .ask (.use i c) f) : BlindCmd c := by
  rcases test_cmd c with e | e
  · exact e
  have hm : (x.move p).mem = x.mem := by
    rw [Config.moved hp]; exact passive e x.mem p i
  have ne := ne_of_apply_ne team ht
  obtain ⟨d,k,hq⟩ := hs.active q
  have hq' := (Config.other (x := x) ne.symm).trans hq
  have m : ((x.move p).move q).mem = (x.move q).mem := by
    rw [Config.moved hq',Config.moved hq,hm]
  have z : ((x.move p).move q).pc q = (x.move q).pc q := by
    rw [Config.moved hq',Config.moved hq,hm]; simp only [update_self]
  obtain ⟨b,l,r⟩ := Config.common m z ((hf.bound.next p).next q q)
  exact (ht ((hs.fixed p _ l.of_next).symm.trans (hs.fixed q _ r))).elim

/-- Only opposed DOR enrollments survive the paired-execution test. -/
theorem prune (hs : x.Split team) (hf : Fuel x n) :
    ∃ (y : C I K V) (m : ℕ), m < n ∧ Fuel y m ∧ y.Safe ∧ y.Both := by
  obtain ⟨j,loc⟩ := hs.location hf.bound
  obtain ⟨p,hp⟩ := hs.onto false
  obtain ⟨q,hq⟩ := hs.onto true
  have ht : team p ≠ team q := by simp [hp,hq]
  have ne := ne_of_apply_ne team ht
  obtain ⟨c,f,ep⟩ := loc p
  obtain ⟨d,g,eq⟩ := loc q
  have ha := active_cmd hs hf ht ep
  have hb := active_cmd hs hf ht.symm eq
  rcases joint_race ha hb with h | ⟨a,b,rfl,rfl⟩
  · have e := race_of_blind (blind_cmd ha) (blind_cmd hb) h x.mem p q j
    obtain ⟨v,l,r⟩ := Match.swap ne ep eq e hf
    exact (ht ((hs.fixed p _ l).symm.trans (hs.fixed q _ r))).elim
  · exact descent ne ep eq (hs.fixed p) (by
      rw [hp]; exact fun v hv => (hs.fixed q v hv).trans hq) hf

theorem no_both (hf : Fuel x n) (hs : x.Safe) (hb : x.Both) : False := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases last : ∀ i, ¬(x.move i).Both
    · obtain ⟨t,ht⟩ := hb.split hs hf.bound last
      obtain ⟨y,m,hm,hf',hs',hb'⟩ := prune ht hf
      exact ih m hm hf' hs' hb'
    push Not at last
    obtain ⟨i,hi⟩ := last
    obtain ⟨c,g,hg⟩ := hb.awake hs i
    obtain ⟨m,hm,hf'⟩ := hf.step hg
    exact ih m hm hf' (hs.next _) hi

/-- Both components are unrestricted. Additional proper-subset helpers
are permitted here, as are arbitrary initial states of all instances. -/
theorem impossible (M : Protocol Bool (joint I K V)) : ¬Consensus M := by
  intro h
  obtain ⟨x,n,t,hf,hs⟩ := critical h
  obtain ⟨y,m,_,hf',hs',hb'⟩ := prune hs hf
  exact no_both hf' hs' hb'

theorem noSystem {S : Type} (M : System Bool (joint I K V) S Bool) : ¬M.Solves := by
  intro h
  obtain ⟨m,hm⟩ := h.compile
  exact impossible _ hm

end Joint

end TruthMines.Results.EqualPower

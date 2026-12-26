module

public import TruthMines.Results.SubConsensus.Common

/-!
# No consensus with any bank of pulse objects
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

variable {P I K V : Type} {x y : Config P (bank I K V) Bool} {i : I} {p q : P}

theorem memory_eq (h : Together i x y) (e : cell x i = cell y i) : x.mem = y.mem := by
  have eq : x.mem.cells = y.mem.cells := by
    funext j
    by_cases hj : j = i
    · subst j; exact e
    · exact h.rest j hj
  change Memory.mk x.mem.cells x.mem.regs x.mem.logs = y.mem
  rw [eq,h.regs,h.logs]

variable {n : ℕ} {team : P → Bool}

theorem must_change (hs : x.Split team) (h : x.Bound n) (ht : team p ≠ team q)
    {a : Op} {f : Letter → Tree P (bank I K V) Bool}
    (hp : x.pc p = .ask (.use i a) f) : State.Silent a := by
  cases a with
  | mark | pulse => exact trivial
  | read =>
    have hm : (x.move p).mem = x.mem := by
      rw [Config.moved hp]
      simp only [Call.eval,bank,device,State.step,update_eq_self]
      rfl
    have ne := ne_of_apply_ne team ht
    obtain ⟨c,g,hq⟩ := hs.active q
    have hq' := (Config.other (x := x) ne.symm).trans hq
    have m : ((x.move p).move q).mem = (x.move q).mem := by
      rw [Config.moved hq',Config.moved hq,hm]
    have s : ((x.move p).move q).pc q = (x.move q).pc q := by
      rw [Config.moved hq',Config.moved hq,hm]; simp only [update_self]
    obtain ⟨d,l,r⟩ := Config.common m s ((h.next p).next q q)
    exact (ht ((hs.fixed p _ l.of_next).symm.trans (hs.fixed q d r))).elim

variable [Fintype P] [Nontrivial P]

/-- Even proper-subset log helpers, snapshots and arbitrary initialization
cannot supplement these objects to solve consensus. The proof imposes
no per-instance quota and does not assume any upper bound on the bank. -/
theorem impossible (M : Protocol P (bank I K V)) : ¬Consensus M := by
  intro h
  obtain ⟨z,m,t,hf,hs⟩ := critical h
  obtain ⟨i,loc⟩ := hs.location hf.bound
  obtain ⟨p,hp⟩ := hs.onto true
  obtain ⟨q,hq⟩ := hs.onto false
  have ht : t p ≠ t q := by simp [hp,hq]
  have ne := ne_of_apply_ne _ ht
  obtain ⟨a,f,ep⟩ := loc p
  obtain ⟨b,g,eq⟩ := loc q
  have ha := must_change hs hf.bound ht ep
  have hb := must_change hs hf.bound ht.symm eq
  obtain ⟨h',e⟩ := exchange ne ep eq ha hb
  obtain ⟨k,_,hk⟩ := hf.step ep
  obtain ⟨j,_,hj⟩ := hk.step ((Config.other ne.symm).trans eq)
  have he : ∃ d, ((z.move p).move q).Possible d ∧ ((z.move q).move p).Possible d := by
    rcases e with l | w
    · exact common h' l hj
    · exact Config.common (memory_eq h' w) (congrFun h'.localEq p) (hj.bound p)
  obtain ⟨d,l,r⟩ := he
  exact ht ((hs.fixed p d l.of_next).symm.trans (hs.fixed q d r.of_next))

end TruthMines.Results.SubConsensus

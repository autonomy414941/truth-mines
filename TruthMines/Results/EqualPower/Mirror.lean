module

public import TruthMines.Results.EqualPower.Project

/-!
# Maintaining two opposite original executions while simulating them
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

open Plan

variable {u : Plan} {h : Flags}

def Corresponds (i : I) (u : Plan) (h : Flags) (p : Bool) (z w : Code I K V) :=
  w = project i u p z ∨
    (h = full ∧ w = .done (!p) ∧ ∃ f, z = .ask (put i .t5) f)

structure Mirror (i : I) (u : Plan) (n : ℕ) (y x : C I K V) (h : Flags) : Prop where
  bound : x.Bound n
  opp : Opp x i (u.real h) .dead
  mem : y.mem = (setD x i (mock h)).mem
  pc : ∀ p, Corresponds i u h p (x.pc p) (y.pc p)
  first : ∀ p, u.seen h p = false → Pending x i p (u.first p)

namespace Mirror

variable {z : C I K V} {h' : Flags}

theorem update (m : Mirror i u n y x h)
    (hb : z.Bound n) (ho : Opp z i (u.real h') .dead)
    (mem : (y.move p).mem = (setD z i (mock h')).mem)
    (own : (y.move p).pc p = project i u p (z.pc p))
    (seen : u.seen h' p = true)
    (others : ∀ q, q ≠ p → z.pc q = x.pc q)
    (same : ∀ q, q ≠ p → u.seen h' q = u.seen h q) :
    Mirror i u n (y.move p) z h' := by
  refine ⟨hb,ho,mem,?_,?_⟩
  · intro j
    by_cases hj : j = p
    · subst j; exact .inl own
    rw [Config.other hj,others j hj]
    rcases m.pc j with hh | ⟨he,hj',hz⟩
    · exact .inl hh
    · have hq : u.seen h' j = true := by rw [same j hj,he,full_seen]
      exact .inr ⟨both hj hq seen,hj',hz⟩
  · intro j e
    have hj : j ≠ p := by rintro rfl; rw [seen] at e; contradiction
    rw [same j hj] at e
    obtain ⟨k,hk⟩ := m.first j e
    exact ⟨k,(others j hj).trans hk⟩

theorem pending_eq (hz : Pending x i p b) (e : x.pc p = .ask (put i a) f) : b = a := by
  obtain ⟨g,hg⟩ := hz
  have he := (Tree.ask.inj (hg.symm.trans e)).1
  exact Command.enroll.inj (eq_of_heq (Call.use.inj he).2)

theorem prior (m : Mirror i u n y x h) (e : x.pc p = .ask (put i a) f)
    (hstop : a = u.stop ∨ a = .t5) : u.seen h p = true := by
  by_contra hn
  have hh : u.seen h p = false := by simpa using hn
  have he := pending_eq (m.first p hh) e
  have h' := (accepted hh).2.2
  rw [← he] at hstop
  exact hstop.elim h'.1 h'.2

theorem forced (m : Mirror i u n y x h) (e : x.pc p = .ask (put i a) f)
    (ha : a ≠ u.stop) (ha' : a ≠ .t5) : u.seen h p = false ∧ a = u.first p := by
  by_cases seen : u.seen h p = false
  · exact ⟨seen,(pending_eq (m.first p seen) e).symm⟩
  have hs : u.seen h p = true := by simpa using seen
  rcases invalid hs ha ha' with gone | ⟨other,kill⟩
  · have hh := (m.opp.step e).ne (x := go x p f) (by
      have hb := m.bound.next p
      rw [enroll e] at hb
      exact hb)
    exact (hh (gone.trans (show Dor.dead = Dor.dead.add a by cases a <;> rfl))).elim
  · obtain ⟨g,hg⟩ := m.first _ other
    obtain ⟨_,hf⟩ := fuel m.bound
    have ne : p ≠ !p := by cases p <;> decide
    have hh := two_steps ne m.opp hf e hg
    exact (hh (kill.trans (by cases a <;> cases u.first (!p) <;> rfl))).elim

end Mirror

end Joint

end TruthMines.Results.EqualPower

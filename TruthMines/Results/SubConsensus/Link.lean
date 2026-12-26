module

public import TruthMines.Results.SubConsensus.Statement

/-!
# Which pairs of object states can be kept indistinguishable?
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory

namespace State

/-- Only one of the two projections has to match. The cases distinguish
how many pulses have occurred and which projection the scheduler will protect. -/
inductive Link : State → State → Prop
  | first (a b c) : Link (.full a b) (.full a c)
  | small (a b c) : Link (.full b a) (.full c a)
  | left (a b c) : Link (.sealed a b) (.sealed a c)
  | right (a b c) : Link (.sealed b a) (.sealed c a)
  | visible (a b c) : Link (.live a b) (.live a c)

variable {s t : State}

theorem Link.symm (h : Link s t) : Link t s := by cases h <;> constructor

theorem Link.still (h : Link s t) : s.read = t.read ∧
    ∀ v, s.mark v = s ∧ t.mark v = t := by
  cases h <;> exact ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩

/-- Start with a single pulse or keep taking pulses in pairs. In a pair
no read will be scheduled between the two silent operations. -/
theorem Link.advance (h : Link s t) :
    (∀ v, Link (s.pulse v) (t.pulse v)) ∨
    (∀ v w, Link ((s.pulse v).pulse w) ((t.pulse v).pulse w)) := by
  cases h with
  | first => exact .inl fun _ => .left ..
  | small => exact .inl fun _ => .right ..
  | left => exact .inl fun _ => .visible ..
  | right | visible => exact .inr fun _ _ => .visible ..

theorem two_marks (s : State) (a b : Letter) :
    Link ((s.mark a).mark b) ((s.mark b).mark a) ∨
    (s.mark a).mark b = (s.mark b).mark a := by
  cases s with
  | empty =>
    simp only [mark,min_comm b a]
    exact .inl (.small ..)
  | one => exact .inl (.first ..)
  | full | sealed | live => exact .inr rfl

theorem mixed (s : State) (a b : Letter) :
    Link ((s.mark a).pulse b) ((s.pulse b).mark a) ∨
    (s.mark a).pulse b = (s.pulse b).mark a := by
  cases s with
  | empty => exact .inl (.right ..)
  | one => exact .inl (.left ..)
  | full | sealed | live => exact .inr rfl

theorem two_pulses (s : State) (a b : Letter) :
    Link ((s.pulse a).pulse b) ((s.pulse b).pulse a) := by
  cases s <;> exact .visible ..

def Silent : Op → Prop
  | .read => False
  | _ => True

theorem silent_reply {a : Op} (h : Silent a) (s : State) : (step a s).2 = 0 := by
  cases a <;> first | rfl | exact False.elim h

theorem outcomes {a b : Op} (ha : Silent a) (hb : Silent b) (s : State) :
    let l := (step b (step a s).1).1
    let r := (step a (step b s).1).1
    Link l r ∨ l = r := by
  cases a <;> cases b <;> try contradiction
  · exact two_marks ..
  · exact mixed ..
  · exact (mixed s _ _).imp Link.symm Eq.symm
  · exact .inl (two_pulses ..)

end State

end TruthMines.Results.SubConsensus

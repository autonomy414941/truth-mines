module

public import TruthMines.Results.EqualPower.Contest

/-!
# Using the enrollment component itself to record two participation flags
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Joint

variable {I K V : Type}

/-- Whether 3 or 4 is the second initial ticket and which process has
the first ticket, 2. -/
structure Plan where
  lead : Bool
  flip : Bool

structure Flags where
  left : Bool
  right : Bool
  deriving DecidableEq, Fintype

namespace Plan

def first (u : Plan) (p : Bool) : Ticket :=
  if p = u.lead then .t2 else if u.flip then .t4 else .t3

def stop (u : Plan) : Ticket := if u.flip then .t3 else .t4

def seen (u : Plan) (a : Flags) (p : Bool) :=
  if p = u.lead then a.left else a.right

def record (u : Plan) (a : Flags) (p : Bool) : Flags :=
  if p = u.lead then {a with left := true} else {a with right := true}

/-- The actual state before any deciding enrollment. -/
def real (u : Plan) (a : Flags) : Dor :=
  match a.left,a.right with
  | false,false => .n01
  | true,false => .n012
  | false,true => if u.flip then .n014 else .n013
  | true,true => if u.flip then .n0124 else .n0123

/-- The state used by the shorter protocol. A reveal returns 0 exactly
when both steps have occurred. -/
def mock (a : Flags) : Dor :=
  match a.left,a.right with
  | false,false => .n012
  | true,false => .n0123
  | false,true => .n0124
  | true,true => .n01234

def stamp (a : Ticket) : Ticket := if a = .t2 then .t3 else .t4

def full : Flags := ⟨true,true⟩
def empty : Flags := ⟨false,false⟩

variable {u : Plan} {h : Flags} {p q : Bool} {v : Ticket}

theorem seen_same (u : Plan) (h : Flags) (p : Bool) :
    u.seen (u.record h p) p = true := by simp [seen,record]; split <;> simp_all

theorem seen_other (u : Plan) (h : Flags) (e : p ≠ q) :
    u.seen (u.record h p) q = u.seen h q := by
  cases u with
  | mk i f => cases p <;> cases q <;> cases i <;> simp_all [seen,record]

theorem white (u : Plan) (h : Flags) : (u.real h).reveal = 1 := by
  obtain ⟨i,f⟩ := u
  obtain ⟨l,r⟩ := h
  cases l <;> cases r <;> cases f <;> rfl

theorem mock_value (h : Flags) : (mock h).reveal = 0 ↔ h = full := by
  obtain ⟨l,r⟩ := h
  cases l <;> cases r <;> decide

theorem transparent (u : Plan) (hh : h ≠ full) : (u.real h).add .t5 = u.real h := by
  obtain ⟨i,f⟩ := u
  obtain ⟨l,r⟩ := h
  cases l <;> cases r <;> cases f <;> first | rfl | exact (hh rfl).elim

theorem accepted (hs : u.seen h p = false) :
    (u.real h).add (u.first p) = u.real (u.record h p) ∧
    (mock h).add (stamp (u.first p)) = mock (u.record h p) ∧
    u.first p ≠ u.stop ∧ u.first p ≠ .t5 := by
  obtain ⟨i,f⟩ := u
  obtain ⟨l,r⟩ := h
  cases p <;> cases i <;> cases f <;> cases l <;> cases r <;>
    first | contradiction | decide

theorem invalid (hs : u.seen h p = true) (h₁ : v ≠ u.stop) (h₂ : v ≠ .t5) :
    (u.real h).add v = .dead ∨ (u.seen h (!p) = false ∧
      ((u.real h).add v).add (u.first (!p)) = .dead) := by
  have check : ∀ (i f : Bool) (x : Flags) (j : Bool) (a : Ticket),
      let z := Plan.mk i f
      z.seen x j = true → a ≠ z.stop → a ≠ .t5 →
      (z.real x).add a = .dead ∨ (z.seen x (!j) = false ∧
        ((z.real x).add a).add (z.first (!j)) = .dead) := by decide +kernel
  exact check u.lead u.flip h p v hs h₁ h₂

theorem both (e : p ≠ q) (hp : u.seen h p = true) (hq : u.seen h q = true) : h = full := by
  obtain ⟨l,r⟩ := h
  obtain ⟨i,f⟩ := u
  cases p <;> cases q <;> cases i <;> simp_all [seen,full]

theorem full_seen (u : Plan) (p : Bool) : u.seen full p = true := by simp [seen,full]

theorem repeated (u : Plan) :
    ((u.real full).add u.stop).add u.stop = .dead ∧
    ((u.real full).add .t5).add .t5 = .dead := by
  obtain ⟨i,f⟩ := u
  cases f <;> exact ⟨rfl,rfl⟩

end Plan

end Joint

end TruthMines.Results.EqualPower

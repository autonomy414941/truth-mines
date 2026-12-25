module

public import TruthMines.Results.Nonrobust.Tables

/-!
# A nine-step algorithm using both types and two register bits
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

namespace Mixed

inductive Slot
  | vote (w : Bool)
  | check
  | source
  deriving Fintype

def part : Slot → Kind
  | .vote _ | .check => .X
  | .source => .Y

abbrev kit := bank Slot part Bool Bool

inductive PC
  | elect (b : Bool)
  | publish (b : Bool)
  | startX
  | startY
  | askY
  | sendX (v : Reply)
  | askAgain (v : Reply) (d : Bool)
  | pay (u : Label)
  | read (w : Bool)
  | halt (b : Bool)
  deriving Fintype

def target (p : Actor) (v w : Reply) := if square p = none then v.2 else w.2

def vote (p : Actor) (bit : Bool) : Actor := ⟨bit,p.rest⟩

/-- Each command has the same interpretation for all processes. The
algorithm uses the process identity to select arguments. -/
def next (p : Actor) : PC → Instruction Actor kit PC Bool
  | .elect b => .ask (.use (.vote p.win) (.mark (vote p b))) fun v => .publish v.1
  | .publish b => .ask (.write p.win b) fun _ => .startX
  | .startX => .ask (.use .check (.mark p)) fun _ => .startY
  | .startY => .ask (.use .source (.mark p)) fun _ => .askY
  | .askY => .ask (.use .source (.reserve p 0)) fun v => .sendX v
  | .sendX v => .ask (.use .check (.reserve p v.2)) fun w => .askAgain v w.1
  | .askAgain v d => .ask (.use .source (.redeem p 0 d v.1)) fun w => .pay (target p v w)
  | .pay u => .ask (.use .check (.redeem p u false false)) fun w => .read w.1
  | .read w => .ask .read fun arr => .halt (arr w)
  | .halt b => .done b

def initCell : Slot → State
  | .vote _ => .poll
  | .check | .source => .fresh

def protocol : System Actor kit PC Bool where
  mem := ⟨initCell,fun _ => false,fun _ => []⟩
  start _ b := .elect b
  next := next

abbrev View := World Actor kit PC

def remain : PC → ℕ
  | .elect _ => 9
  | .publish _ => 8
  | .startX => 7
  | .startY => 6
  | .askY => 5
  | .sendX _ => 4
  | .askAgain .. => 3
  | .pay _ => 2
  | .read _ => 1
  | .halt _ => 0

theorem cheaper (x : View) (p : Actor) (h : protocol.Active x p) :
    remain ((protocol.step x p).pc p) < remain (x.pc p) := by
  cases e : x.pc p <;>
    simp [System.Active,System.Decided,System.step,protocol,e,next,remain] at h ⊢

theorem live : protocol.WaitFree := by
  intro u s x hi ht p hp
  by_contra! h
  have act (t : ℕ) : protocol.Active (x t) p := h t
  have reducing (t : ℕ) : remain ((x (t+1)).pc p) ≤ remain ((x t).pc p) := by
    rw [ht]
    by_cases e : p = s t
    · rw [←e]; exact (cheaper _ p (act t)).le
    · rw [protocol.other _ e]
  have dec : Antitone (fun t => remain ((x t).pc p)) := antitone_nat_of_succ_le reducing
  have ex : ∃ n, ∃ t, remain ((x t).pc p) = n := ⟨_,0,rfl⟩
  obtain ⟨t,hm⟩ := Nat.find_spec ex
  obtain ⟨j,hj,e⟩ := hp t
  have hmin : remain ((x t).pc p) ≤ remain ((x (j+1)).pc p) := hm.le.trans (Nat.find_min' ex ⟨_,rfl⟩)
  have hl := dec hj
  have hc := cheaper _ p (act j)
  exact (not_lt.mpr hmin) (lt_of_lt_of_le (by rw [ht,e]; exact hc) hl)

theorem ordinary : protocol.Ordinary := by
  intro u l p q m f
  change next p _ ≠ _
  generalize (protocol.run u l).pc p = w
  cases w <;> simp [next]

end Mixed

end TruthMines.Results.Nonrobust

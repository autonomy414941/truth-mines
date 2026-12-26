module

public import TruthMines.Results.CommonTwoQueue.Records

/-!
# An unrestricted process scheduler

Only the device is shared. A process stores a local serial number,
and, while busy, the argument and the finite list of replies from its
own hardware operations. The next-action function has no access to the
clock, other processes' states, or any part of the history outside this
list. In particular no function or oracle is kept in local memory.

Each tick is a return or one primitive operation when the process is
busy. An explicit pause, an idle tick and an attempt to invoke on a busy
process have no effect.
No fairness condition is imposed on the scheduler.
-/

@[expose] public section

namespace TruthMines.Results.CommonTwoQueue

variable {Q R M : Type} {n : ℕ}

namespace Plan

/-- Replay the finite local transcript. -/
def follow (p : Plan Q R Answer) : List R → Plan Q R Answer
  | [] => p
  | r :: rs =>
    match p with
    | .done y => .done y
    | .ask _ f => follow (f r) rs

def front : Plan Q R Answer → Answer ⊕ Q
  | .done y => .inl y
  | .ask q _ => .inr q

theorem follow_append (p : Plan Q R Answer) (rs vs : List R) :
    p.follow (rs ++ vs) = (p.follow rs).follow vs := by
  induction rs generalizing p with
  | nil => simp [follow]
  | cons r rs ih =>
    cases p with
    | done y => cases vs <;> rfl
    | ask q f => exact ih (f r)

end Plan

abbrev Protocol (n : ℕ) (Q R : Type) := Job n → Request → Plan Q R Answer

def driver (p : Protocol n Q R) : Driver n Q R :=
  fun j x rs => ((p j x).follow rs).front

def Thread.phase (l : Thread R) := 2 * l.count + if l.busy.isSome then 1 else 0

namespace Execution

variable (a : Execution n Q R M)

abbrev localAt (t : ℕ) (i : Fin n) := (a.config t).thread i
abbrev phase (t : ℕ) (i : Fin n) := (a.localAt t i).phase
abbrev memory (t : ℕ) := (a.config t).memory

theorem next_config (t : ℕ) :
    a.config (t + 1) = (a.config t).respond a.device (a.event t) := rfl

end Execution
end TruthMines.Results.CommonTwoQueue

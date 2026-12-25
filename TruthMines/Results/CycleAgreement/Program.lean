module

public import TruthMines.Results.CycleAgreement.Cycle

/-!
# A single task instance and a directed walk using individual registers
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

variable {k : ℕ}

namespace Schedule

variable (s : Schedule k)

/-- Each early port raises the bit of the port returned by the task, then
checks its own. The task need not return the same answer to any pair. -/
def Elected (ans : Port k → Port k) (i : Port k) : Prop :=
  s.Early i ∧ ∃ j, s.Early j ∧ ans j = i ∧ s.award j < s.check i

/-- On edge r of the walk from i, the caller reads the proposal register
at its tail, then the one at its head. If only the former was present,
it sets the warning bit at the tail. -/
def Warn (i : Port k) (r : ℕ) : Prop :=
  s.post (turn i r) < s.tail i r ∧ ¬ s.post (succ (turn i r)) < s.head i r

/-- A port reads its own warning bit once, after its walk. -/
def Warned (i : Port k) : Prop :=
  ∃ j r, r < k+1 ∧ turn j r = i ∧ s.Warn j r ∧ s.set j r < s.judge i

def Own (ans : Port k → Port k) (i : Port k) : Prop :=
  s.Elected ans i ∨ s.Warned i

/-- The only accesses to proposal values are a publication at the beginning
and a final read of the successor's register on the second branch.
The fallback for an empty register will be proved unreachable. -/
def result (ans : Port k → Port k) {V : Type} (arg : Port k → V) (i : Port k) : V :=
  if s.Own ans i then arg i else
    if s.post (succ i) < s.fetch i then arg (succ i) else arg i

end Schedule

end TruthMines.Results.CycleAgreement

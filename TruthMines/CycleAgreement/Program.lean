module

public import TruthMines.CycleAgreement.Cycle

/-!
# A single task instance and a directed walk using individual registers
-/

@[expose] public noncomputable section

namespace TruthMines.CycleAgreement

open scoped Classical
open Finset Function

variable {k : ℕ}

/-- The relative times of instructions within first calls. Times may coincide
across ports. A simultaneous read sees the value just before the writes.
Unused instructions are local steps. No process reads this clock. -/
structure Schedule (k : ℕ) where
  atStep : Port k → ℕ → ℕ
  ordered : ∀ i, StrictMono (atStep i)

namespace Schedule

variable (s : Schedule k)

abbrev post (i : Port k) := s.atStep i 0
abbrev enter (i : Port k) := s.atStep i 1
abbrev close (i : Port k) := s.atStep i 2
abbrev award (i : Port k) := s.atStep i 3
abbrev check (i : Port k) := s.atStep i 4
abbrev tail (i : Port k) (r : ℕ) := s.atStep i (5+3*r)
abbrev head (i : Port k) (r : ℕ) := s.atStep i (6+3*r)
abbrev set (i : Port k) (r : ℕ) := s.atStep i (7+3*r)
abbrev judge (i : Port k) := s.tail i (k+1)
abbrev fetch (i : Port k) := s.atStep i (6+3*(k+1))
abbrev store (i : Port k) := s.atStep i (7+3*(k+1))

/-- The gate bit is still clear on the read. Every first caller sets it. -/
def Early (i : Port k) : Prop := ¬ ∃ j, s.close j < s.enter i

/-- Only early ports invoke the task, each with its own index. The vector
is arbitrary away from those ports. Even a selection of another invocation
that will only submit later is allowed. -/
structure Legal (ans : Port k → Port k) : Prop where
  valid : ∀ i, s.Early i → s.Early (ans i)
  bound : ((univ.filter s.Early).image ans).card ≤ k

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

end TruthMines.CycleAgreement

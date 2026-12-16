module

public import TruthMines.CycleAgreement.Serialization

/-!
# Local programs and observations of ordinary registers
-/

@[expose] public noncomputable section

namespace TruthMines.CycleAgreement

open scoped Classical
open Finset Function

variable {k : ℕ} {V : Type}

/-- Local read results at the first operation on each port. A missing
proposal and a present proposal are distinguished even when V has a
distinguished empty value. Reads on skipped branches may be performed
and ignored. Each edge has two separate proposal reads. -/
structure Reads (k : ℕ) (V : Type) where
  gate : Port k → Bool
  prize : Port k → Bool
  left : Port k → Port k → Option V
  right : Port k → Port k → Option V
  warning : Port k → Bool
  next : Port k → Option V

namespace Reads

variable (r : Reads k V)

/-- The only condition for raising a warning. -/
def raise (i e : Port k) := (r.left i e).isSome ∧ r.right i e = none

/-- At the final store the port needs only local data. -/
def decide (i : Port k) (v : V) : V :=
  if (!r.gate i && r.prize i) || r.warning i then v else (r.next i).getD v

/-- Only ports with a clear gate reading run a task role. Each such
port runs its own role once with its own index as input. -/
structure Task (ans : Port k → Port k) : Prop where
  valid : ∀ i, r.gate i = false → r.gate (ans i) = false
  bound : ((univ.filter (fun i => r.gate i = false)).image ans).card ≤ k

end Reads

namespace Schedule

variable (s : Schedule k) (x : Call k → V)

def postedValue (t : ℕ) (i : Port k) : Option V :=
  if s.post i < t then some (x (.first i)) else none

/-- The gate bit starts clear and is set by every first operation.
Prize bits are set by task participants. The address of each such
write is that participant's task output. Each warning bit is set by
any callers that have detected the corresponding gap.
All bit writes are monotone, so a read needs just the existence of
a preceding write to its address. -/
structure Executes (a : Port k → Port k) (r : Reads k V) : Prop where
  gate : ∀ i, r.gate i = decide (∃ j, s.close j < s.enter i)
  task : r.Task a
  prize : ∀ i, r.prize i =
    decide (∃ j, r.gate j = false ∧ a j = i ∧ s.award j < s.check i)
  left : ∀ i e, r.left i e = s.postedValue x (s.tail i e.val) (turn i e.val)
  right : ∀ i e, r.right i e = s.postedValue x (s.head i e.val) (succ (turn i e.val))
  warning : ∀ i, r.warning i = decide
    (∃ j e, turn j e.val = i ∧ r.raise j e ∧ s.set j e.val < s.judge i)
  next : ∀ i, r.next i = s.postedValue x (s.fetch i) (succ i)

/-- The first call stores the local decision, and all later calls at
that port read the same slot. Well-formedness excludes a second caller
until the first has returned, so no additional arbitration is needed. -/
def output (r : Reads k V) (x : Call k → V) (c : Call k) : V :=
  r.decide c.port (x (.first c.port))

end Schedule

end TruthMines.CycleAgreement

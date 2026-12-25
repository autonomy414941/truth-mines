module

public import TruthMines.Core.Distributed.LinearizableObjects
public import Mathlib.Data.Finset.Card

/-!
# Statement for Deterministic Linearizable `(k + 1, k)`-Set Agreement on the Diagonal

Defines the cyclic sequential specification `cyclic k V`, the port-schedule execution model
`Schedule` / `Reads` / `Schedule.Implements`, the reverse reduction predicate `OneCall`,
and the headline claim `Claim.diagonal`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function
open TruthMines.Core.Distributed.LinearizableObjects

abbrev Port (k : ℕ) := Fin (k + 1)

/-- Move forward by `r` ports, reducing the index modulo the number of ports. -/
def turn {k : ℕ} (a : Port k) (r : ℕ) : Port k :=
  ⟨(a.val + r) % (k + 1), Nat.mod_lt _ (by omega)⟩

abbrev succ {k : ℕ} (a : Port k) := turn a 1

/-- Each entry permanently stores the first proposal and the first reply. -/
abbrev Cache (k : ℕ) (V : Type) := Port k → Option (V × V)

def reply {k : ℕ} {V : Type} (c : Cache k V) (i : Port k) (v : V) : V :=
  match c i with
  | some (_, x) => x
  | none => match c (succ i) with
    | none => v
    | some (w, _) => w

def put {k : ℕ} {V : Type} (c : Cache k V) (i : Port k) (v : V) : Cache k V :=
  if c i = none then update c i (some (v, reply c i v)) else c

def cache {k : ℕ} {V : Type} : History (Port k) V → Cache k V
  | [] => fun _ => none
  | (i, v) :: h => put (cache h) i v

def cyclic (k : ℕ) (V : Type) : Table (Port k) V :=
  fun h a => reply (cache h) a.1 a.2

/-- The relative times of instructions within first calls. Times may coincide
across ports. A simultaneous read sees the value just before the writes. -/
structure Schedule (k : ℕ) where
  atStep : Port k → ℕ → ℕ
  ordered : ∀ i, StrictMono (atStep i)

namespace Schedule

variable {k : ℕ} (s : Schedule k)

abbrev post (i : Port k) := s.atStep i 0
abbrev enter (i : Port k) := s.atStep i 1
abbrev close (i : Port k) := s.atStep i 2
abbrev award (i : Port k) := s.atStep i 3
abbrev check (i : Port k) := s.atStep i 4
abbrev tail (i : Port k) (r : ℕ) := s.atStep i (5 + 3 * r)
abbrev head (i : Port k) (r : ℕ) := s.atStep i (6 + 3 * r)
abbrev set (i : Port k) (r : ℕ) := s.atStep i (7 + 3 * r)
abbrev judge (i : Port k) := s.tail i (k + 1)
abbrev fetch (i : Port k) := s.atStep i (6 + 3 * (k + 1))
abbrev store (i : Port k) := s.atStep i (7 + 3 * (k + 1))

/-- The gate bit is still clear on the read. Every first caller sets it. -/
def Early (i : Port k) : Prop := ¬ ∃ j, s.close j < s.enter i

/-- Only early ports invoke the task, each with its own index. -/
structure Legal (ans : Port k → Port k) : Prop where
  valid : ∀ i, s.Early i → s.Early (ans i)
  bound : ((univ.filter s.Early).image ans).card ≤ k

end Schedule

/-- Later calls are identified by their port and the time of the
cache read. They have completely arbitrary proposals. -/
inductive Call (k : ℕ)
  | first (p : Port k)
  | again (p : Port k) (time : ℕ)
deriving DecidableEq

namespace Call

def port {k : ℕ} : Call k → Port k
  | .first i | .again i _ => i

def request {k : ℕ} {V : Type} (x : Call k → V) (c : Call k) := (c.port, x c)

end Call

namespace Schedule

variable {k : ℕ} (s : Schedule k)

/-- Times of the first shared action and the final cache action. -/
def start : Call k → ℕ
  | .first i => s.post i
  | .again _ t => t

def finish : Call k → ℕ
  | .first i => s.store i
  | .again _ t => t

structure History (s : Schedule k) where
  used : Port k → Prop
  repeats : Port k → ℕ → Prop
  late : ∀ i j, used i → ¬used j → s.store i < s.post j
  valid : ∀ i t, repeats i t → used i ∧ s.store i < t

variable {s} in
def History.has (H : s.History) : Call k → Prop
  | .first i => H.used i
  | .again i t => H.repeats i t

/-- A lower set of times is either a time cutoff or the whole run. -/
structure Window where
  seen : ℕ → Prop
  down : ∀ {i j}, i ≤ j → seen j → seen i

end Schedule

/-- Local read results at the first operation on each port. -/
structure Reads (k : ℕ) (V : Type) where
  gate : Port k → Bool
  prize : Port k → Bool
  left : Port k → Port k → Option V
  right : Port k → Port k → Option V
  warning : Port k → Bool
  next : Port k → Option V

namespace Reads

variable {k : ℕ} {V : Type} (r : Reads k V)

/-- The only condition for raising a warning. -/
def raise (i e : Port k) := (r.left i e).isSome ∧ r.right i e = none

/-- At the final store the port needs only local data. -/
def decide (i : Port k) (v : V) : V :=
  if (!r.gate i && r.prize i) || r.warning i then v else (r.next i).getD v

/-- Only ports with a clear gate reading run a task role. -/
structure Task (ans : Port k → Port k) : Prop where
  valid : ∀ i, r.gate i = false → r.gate (ans i) = false
  bound : ((univ.filter (fun i => r.gate i = false)).image ans).card ≤ k

end Reads

namespace Schedule

variable {k : ℕ} {V : Type} (s : Schedule k) (x : Call k → V)

def postedValue (t : ℕ) (i : Port k) : Option V :=
  if s.post i < t then some (x (.first i)) else none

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

def output (r : Reads k V) (x : Call k → V) (c : Call k) : V :=
  r.decide c.port (x (.first c.port))

/-- A serialization is a single order of the retained calls. It includes
every completed call and may include pending ones. For each of its replies
we test the actual sequential table on the entire history of predecessors. -/
def _root_.TruthMines.Results.CycleAgreement.Linearizes
    (f : Table (Port k) V)
    (invoked completed : Call k → Prop) (start finish : Call k → ℕ)
    (request : Call k → Port k × V) (out : Call k → V) : Prop :=
  ∃ (keep : Call k → Prop) (place : Call k → ℕ),
    (∀ c, completed c → keep c) ∧ (∀ c, keep c → invoked c) ∧
    Injective place ∧
    (∀ c d, keep c → keep d → finish c < start d → place c < place d) ∧
    ∀ c, keep c → ∃ l : List (Call k),
      (∀ d, d ∈ l ↔ keep d ∧ place d < place c) ∧
      l.Pairwise (fun i j => place j < place i) ∧
      f (l.map request) (request c) = out c

/-- At most one participation in the shared task per port. All other
communication is through individual registers. -/
def Implements (s : Schedule k) (x : Call k → V) : Prop :=
  (∃ a, s.Legal a) ∧
  (∀ a, s.Legal a → ∃ r, s.Executes x a r) ∧
  (∀ a r, s.Executes x a r → ∀ (H : s.History) (w : Window),
    Linearizes (cyclic k V)
      (fun c => H.has c ∧ w.seen (s.start c)) (fun c => H.has c ∧ w.seen (s.finish c))
      s.start s.finish (Call.request x) (output r x))

end Schedule

/-- The reverse reduction: process `i` proposes its input at port `i`
and adopts the reply. -/
def OneCall {k : ℕ} {V : Type} (f : Table (Port k) V) : Prop :=
  ∀ (input : Port k → V) (run : List (Port k)), run.Nodup →
    ∃ good : Finset V, good.card ≤ k ∧ ∀ i p, i :: p <:+ run →
      let d := f (p.map fun j => (j, input j)) (i, input i)
      d ∈ good ∧ ∃ j ∈ i :: p, d = input j

/-! ## Claims -/

/-- The table is a deterministic linearizable `(k + 1, k)`-set agreement
specification. Any solution of that task on port indices can supply
the only task instance needed to implement the specification. -/
def Claim.diagonal : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type),
    DLSA (cyclic k V) k ∧ OneCall (cyclic k V) ∧
      ∀ (s : Schedule k) (x : Call k → V), s.Implements x

end TruthMines.Results.CycleAgreement

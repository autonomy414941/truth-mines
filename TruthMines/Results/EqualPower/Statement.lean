module

public import TruthMines.Results.SubConsensus.Statement

/-!
# Statements for equal set agreement power concealing inequivalent deterministic objects
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

/-- The six arguments 0 through 5 in Lo and Hadzilacos, Fig. 3. -/
inductive Ticket
  | t0 | t1 | t2 | t3 | t4 | t5
  deriving DecidableEq

instance : Fintype Ticket :=
  ⟨{.t0,.t1,.t2,.t3,.t4,.t5},by intro t; cases t <;> simp⟩

/-- Subscripts list the effective enrollments. -/
inductive Dor
  | fresh | dead | n0 | n01 | n02 | n012 | n013 | n014 | n023
  | n0123 | n0124 | n0134 | n0235 | n01234 | n01235 | n01245 | n012345
  deriving DecidableEq

instance : Fintype Dor :=
  ⟨{.fresh,.dead,.n0,.n01,.n02,.n012,.n013,.n014,.n023,.n0123,.n0124,
     .n0134,.n0235,.n01234,.n01235,.n01245,.n012345},
   by intro s; cases s <;> simp⟩

namespace Dor

def row (t : Ticket) (a b c d e f : Dor) :=
  match t with
  | .t0 => a
  | .t1 => b
  | .t2 => c
  | .t3 => d
  | .t4 => e
  | .t5 => f

/-- Rows in the order of the six tickets. Enrollments never report a result. -/
def add (t : Ticket) : Dor → Dor
  | .fresh => row t .n0 .dead .fresh .fresh .fresh .fresh
  | .dead => row t .dead .dead .dead .dead .dead .dead
  | .n0 => row t .dead .n01 .n02 .n013 .n014 .n0
  | .n01 => row t .dead .dead .n012 .n013 .n014 .n01
  | .n02 => row t .dead .n012 .dead .n023 .n0124 .n02
  | .n012 => row t .dead .dead .dead .n0123 .n0124 .n012
  | .n013 => row t .dead .dead .n0123 .dead .n0134 .n013
  | .n014 => row t .dead .dead .n0124 .n0134 .dead .n014
  | .n023 => row t .dead .n0123 .dead .dead .n01234 .n0235
  | .n0123 => row t .dead .dead .dead .dead .n01234 .n01235
  | .n0124 => row t .dead .dead .dead .n01234 .dead .n01245
  | .n0134 => row t .dead .dead .n01234 .dead .dead .n0134
  | .n0235 => row t .dead .n01235 .dead .dead .n012345 .dead
  | .n01234 => row t .dead .dead .dead .dead .dead .n012345
  | .n01235 => row t .dead .dead .dead .dead .n012345 .dead
  | .n01245 => row t .dead .dead .dead .n012345 .dead .dead
  | .n012345 => row t .dead .dead .dead .dead .dead .dead

def reveal : Dor → Letter
  | .n0134 | .n0235 | .n01234 | .n01235 | .n01245 | .n012345 => 0
  | _ => 1

end Dor

/-- Either act on the original instance, enroll, or reveal. All
operations are total and available without restrictions. -/
inductive Command
  | base (o : Op)
  | enroll (t : Ticket)
  | reveal
  deriving DecidableEq, Fintype

abbrev Cell := State × Dor

def step : Command → Cell → Cell × Letter
  | .base o, (s,t) => (((State.step o s).1,t),(State.step o s).2)
  | .enroll v, (s,t) => ((s,t.add v),0)
  | .reveal, (s,t) => ((s,t),t.reveal)

abbrev product : Object := ⟨Cell,Command,Letter,step⟩

abbrev kit (T : Object) (I K V : Type) : Kit := ⟨I,fun _ => T,K,V⟩
abbrev joint (I K V : Type) := kit product I K V

abbrev Mem (P : Type) (T : Object) (I K V : Type) := Memory P (kit T I K V)
abbrev Request (P : Type) (T : Object) (I K V : Type) := Call P (kit T I K V)

/-- Existence of an algorithm for every input alphabet, with at most
`k` distinct decisions in each finite prefix. Ordinary systems use just
registers (with snapshots) and their designated object instances. -/
def Can (T : Object) (P : Type) (k : ℕ) :=
  ∀ D : Type, ∃ (I K V S : Type) (M : System P (kit T I K V) S D),
    M.Ordinary ∧ M.WaitFree ∧ M.Valid ∧
    ∀ u l, ∃ s : Finset D, s.card ≤ k ∧ ∀ p d, M.Decided (M.run u l) p d → d ∈ s

structure Profile (T : Object) : Prop where
  finite : Finite T.State ∧ Finite T.Op ∧ Finite T.Reply
  numbers : ∀ (P : Type) [Fintype P] [Nonempty P] (k : ℕ), 0 < k →
    (Can T P k ↔ Subsingleton P ∨ 2 ≤ k)

namespace Client

inductive Role
  | a | b | c
  deriving DecidableEq

inductive Phase
  | one | two | peek | over
  deriving DecidableEq

open Role Phase

instance : Fintype Role := ⟨{a,b,c},by intro p; cases p <;> simp⟩
instance : Fintype Phase := ⟨{one,two,peek,over},by intro p; cases p <;> simp⟩

def dist : Phase → ℕ
  | one => 0
  | two => 1
  | peek => 2
  | over => 3

def later : Phase → Phase
  | one => two
  | two => peek
  | peek | over => over

/-- Only three calls per client. No further calls after the reveal. -/
def job : Role → Phase → Command
  | a, one => .enroll .t0
  | b, one => .enroll .t1
  | c, one => .enroll .t2
  | a, two => .enroll .t3
  | b, two => .enroll .t4
  | c, two => .enroll .t5
  | _, _ => .reveal

abbrev Board := Role → Phase

def threshold : Role → Phase → ℕ
  | c, one => 1
  | c, two => 2
  | c, _ => 0
  | _, t => dist t

/-- The two leaders wait after their enrollments. The third process waits
before each enrollment. Only the scheduler observes this release rule. -/
def ready (s : Board) (p : Role) : Prop :=
  s p ≠ over ∧
  match p with
  | a => threshold a (s a) ≤ dist (s b) ∨ threshold a (s a) ≤ dist (s c)
  | b => threshold b (s b) ≤ dist (s a) ∨ threshold b (s b) ≤ dist (s c)
  | c => threshold c (s c) ≤ dist (s a) ∨ threshold c (s c) ≤ dist (s b)

instance (s : Board) (p : Role) : Decidable (ready s p) := by
  unfold ready; cases p <;> exact inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

def heighten (s : Board) (p : Role) : Board := update s p (later (s p))

structure Shadow where
  cell : Cell
  phase : Board
  reply : Role → Letter

namespace Shadow

def initial : Shadow := ⟨(.empty,.fresh),fun _ => one,fun _ => 0⟩

/-- Apply the specified joint operation atomically. -/
def tick (y : Shadow) (p : Role) : Shadow :=
  let v := product.run (job p (y.phase p)) y.cell
  ⟨v.1,heighten y.phase p,update y.reply p v.2⟩

end Shadow

/-- Arbitrary private state persists across high-level calls. An invocation
passes the command to the code for this process. Each active step chooses
one base operation, then changes private state and may return an answer.
Private steps, including local returns, can use a read and ignore its reply. -/
structure Library (I K V S : Type) where
  mem : Mem Role device I K V
  start : Role → S
  enter : Role → S → Command → S
  request : Role → S → Request Role device I K V
  ordinary : ∀ p s q v, request p s ≠ .post q v
  resume : ∀ p s, (request p s).Result → S × Option Letter

/-- Only the private state is visible to the library. The other fields
track the history of the client for the specification. -/
structure Local (S : Type) where
  privateState : S
  phase : Phase
  busy : Bool
  last : Letter

variable {I K V S : Type}

abbrev Scene (I K V S : Type) := World Role (bank I K V) (Local S)

def board (x : Scene I K V S) : Board := fun p => (x.pc p).phase

/-- Every completed operation has taken effect. At most one extra operation
per process can have taken effect, and that requires an outstanding call.
When idle, the last return must be the one in the serial history. -/
structure Fits (x : Scene I K V S) (y : Shadow) : Prop where
  count : ∀ p, board x p = y.phase p ∨
    ((x.pc p).busy = true ∧ later (board x p) = y.phase p)
  reply : ∀ p, (x.pc p).busy = false → (x.pc p).last = y.reply p

namespace Library

def result (z : Local S) (r : S × Option Letter) : Local S :=
  match r.2 with
  | none => {z with privateState := r.1}
  | some d => ⟨r.1,later z.phase,false,d⟩

variable (M : Library I K V S)

/-- The script always requests the three prescribed operations, independent
of past returns. A scheduled idle client invokes its next operation.
The invocation itself is local and ignores the register array. -/
def machine : System Role (bank I K V) (Local S) Unit where
  mem := M.mem
  start p _ := ⟨M.start p,one,false,0⟩
  next p z :=
    if z.phase = over then .done ()
    else if z.busy then
      .ask (M.request p z.privateState) fun r => result z (M.resume p z.privateState r)
    else
      .ask .read fun _ => ⟨M.enter p z.privateState (job p z.phase),z.phase,true,z.last⟩

noncomputable def play (l : List Role) := M.machine.run (fun _ => ()) l

/-- We only need linearizability on this subset of the schedules.
Readiness is a restriction on timing, invisible to the library. -/
inductive Legal : List Role → Prop
  | nil : Legal []
  | next {l p} : Legal l → ready (board (M.play l)) p → Legal (l ++ [p])

/-- Interleave the given steps with atomic applications of the product.
The inserted steps, in their order of insertion, form the serial history.
An insertion must lie inside its own operation's interval. A pending
operation with no insertion is left out of the history. -/
inductive Linear : List Role → Shadow → Prop
  | start : Linear [] .initial
  | physical {l y p} : Linear l y → ready (board (M.play l)) p →
      Fits (M.play (l ++ [p])) y → Linear (l ++ [p]) y
  | atomic {l y p} : Linear l y → ((M.play l).pc p).busy = true →
      board (M.play l) p = y.phase p → Linear l (y.tick p)

/-- The existential is inside the universal. No consistency is required
between the linearizations of different prefixes. -/
def Linearizable := ∀ l, M.Legal l → ∃ y, M.Linear l y

end Library

end Client

/-- Two finite total deterministic types without ports. Both have
set agreement numbers 1, ∞, ∞, …, yet no wait-free library built from
the first and registers can linearize the second, even for this client. -/
def Claim.separation : Prop :=
  Profile device ∧ Profile product ∧
    ∀ (I K V S : Type) (M : Client.Library I K V S), M.machine.WaitFree → ¬M.Linearizable

end TruthMines.Results.EqualPower

module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Bits

/-!
# Statement for an exact wait-free FIFO queue from registers and test-and-set

This is the unrestricted enqueue/dequeue problem posed in the
introduction of Attiya, Castañeda and Hendler, OPODIS 2015, paper 31,
and listed as TCS-3416. Every named process may perform either kind
of operation, any number of times.
-/

@[expose] public section

namespace TruthMines.Results.CommonTwoQueue

/-- Finite binary payload string. -/
abbrev Bits := List Bool

/-- Process identifier and a private invocation number. -/
abbrev Job (n : ℕ) := Fin n × ℕ

structure Device (Q R M : Type) where
  init : M
  action : M → Q → M × R

namespace RAM

inductive Op (L K V : Type) where
  | read (address : L)
  | write (address : L) (word : V)
  | test (index : K)
  deriving DecidableEq

structure Memory (L K V : Type) where
  reg : L → V
  bit : K → Bool

def hardware {L K V : Type} [DecidableEq L] [DecidableEq K] [Inhabited V] :
    Device (Op L K V) (V × Bool) (Memory L K V) where
  init := ⟨fun _ => default, fun _ => false⟩
  action m
    | .read r => (m, m.reg r, false)
    | .write r v => ({m with reg := Function.update m.reg r v}, default, false)
    | .test k => ({m with bit := Function.update m.bit k true}, default, m.bit k)

end RAM

inductive Request where
  | enqueue (value : Bits)
  | dequeue
  deriving DecidableEq, Repr, Inhabited

inductive Answer where
  | ack
  | item (value : Bits)
  | empty
  deriving DecidableEq, Repr, Inhabited

structure Calls (n : ℕ) (A B : Type) where
  jobs : Finset (Job n)
  input : Job n → A
  output : Job n → B

abbrev Driver (n : ℕ) (Q R : Type) := Job n → Request → List R → Answer ⊕ Q

inductive Event (n : ℕ) (Q R : Type) where
  | idle
  | start (j : Job n) (x : Request)
  | use (j : Job n) (q : Q) (r : R)
  | finish (j : Job n) (y : Answer)

inductive Command (n : ℕ) where
  | pause
  | invoke (i : Fin n) (x : Request)
  | tick (i : Fin n)
  deriving DecidableEq

abbrev Schedule (n : ℕ) := ℕ → Command n

structure Thread (R : Type) where
  count : ℕ
  busy : Option (Request × List R)

structure System (n : ℕ) (R M : Type) where
  memory : M
  thread : Fin n → Thread R

namespace System

variable {Q R M : Type} {n : ℕ}

def initial (D : Device Q R M) : System n R M := ⟨D.init, fun _ => ⟨0, none⟩⟩

def issue (D : Device Q R M) (d : Driver n Q R) (s : System n R M) :
    Command n → Event n Q R
  | .pause => .idle
  | .invoke i x =>
    match (s.thread i).busy with
    | none => .start (i, (s.thread i).count) x
    | some _ => .idle
  | .tick i =>
    match (s.thread i).busy with
    | none => .idle
    | some (x, rs) =>
      let j := (i, (s.thread i).count)
      match d j x rs with
      | .inl y => .finish j y
      | .inr q => .use j q (D.action s.memory q).2

def respond (D : Device Q R M) (s : System n R M) : Event n Q R → System n R M
  | .idle => s
  | .start j x =>
    ⟨s.memory, Function.update s.thread j.1 ⟨j.2, some (x, [])⟩⟩
  | .use j q r =>
    let next := (s.thread j.1).busy.map fun (x, rs) => (x, rs ++ [r])
    ⟨(D.action s.memory q).1, Function.update s.thread j.1 ⟨j.2, next⟩⟩
  | .finish j _ =>
    ⟨s.memory, Function.update s.thread j.1 ⟨j.2 + 1, none⟩⟩

end System

/-- All schedules, including those that stop scheduling any subset of
processes forever, define an execution. -/
structure Execution (n : ℕ) (Q R M : Type) where
  device : Device Q R M
  next : Driver n Q R
  schedule : Schedule n

namespace Execution

variable {Q R M : Type} {n : ℕ} (a : Execution n Q R M)

def config : ℕ → System n R M
  | 0 => System.initial a.device
  | t + 1 =>
    let s := config t
    s.respond a.device (s.issue a.device a.next (a.schedule t))

def event (t : ℕ) := (a.config t).issue a.device a.next (a.schedule t)

end Execution

abbrev Raw := RAM.Op ℕ ℕ Bits
abbrev RawReply := Bits × Bool
abbrev RawMemory := RAM.Memory ℕ ℕ Bits

namespace Effective

def request : Request ≃ Option Bits where
  toFun
    | .enqueue x => some x
    | .dequeue => none
  invFun
    | some x => .enqueue x
    | none => .dequeue
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

def answer : Answer ≃ Unit ⊕ Option Bits where
  toFun
    | .ack => .inl ()
    | .item x => .inr (some x)
    | .empty => .inr none
  invFun
    | .inl _ => .ack
    | .inr (some x) => .item x
    | .inr none => .empty
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨⟩ | (_ | _)) <;> rfl

def op {L K V : Type} : RAM.Op L K V ≃ L ⊕ (L × V) ⊕ K where
  toFun
    | .read l => .inl l
    | .write l v => .inr (.inl (l, v))
    | .test k => .inr (.inr k)
  invFun
    | .inl l => .read l
    | .inr (.inl v) => .write v.1 v.2
    | .inr (.inr k) => .test k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (_ | (_ | _)) <;> rfl

/-- A primitive recursive function of the process, its private counter,
its input, and the finite list of replies in this invocation. -/
def ActionRule {n : ℕ} (d : Driver n Raw RawReply) : Prop :=
  Primrec fun u : Job n × Option Bits × List (Bits × Bool) =>
    (d u.1 (request.symm u.2.1) u.2.2).map answer op

end Effective

namespace Queue

variable {n : ℕ}

abbrev Work (n : ℕ) := Calls n Request Answer

inductive FIFO : List Bits → Request → Answer → List Bits → Prop where
  | enqueue (q : List Bits) (x : Bits) : FIFO q (.enqueue x) .ack (q ++ [x])
  | item (x : Bits) (q : List Bits) : FIFO (x :: q) .dequeue (.item x) q
  | empty : FIFO [] .dequeue .empty []

inductive Legal (w : Work n) : List (Job n) → List Bits → List Bits → Prop where
  | nil (q) : Legal w [] q q
  | cons {j js q u v} : FIFO q (w.input j) (w.output j) u → Legal w js u v →
      Legal w (j :: js) q v

def Linear (w : Work n) (earlier : Job n → Job n → Prop) : Prop :=
  ∃ js : List (Job n), js.Nodup ∧ (∀ j, j ∈ js ↔ j ∈ w.jobs) ∧
    js.Pairwise (fun i j => ¬earlier j i) ∧ ∃ q, Legal w js [] q

end Queue

namespace Execution

variable {Q R M : Type} {n : ℕ}

def Continues (s : Schedule n) (i : Fin n) : Prop :=
  ∀ m : ℕ, ∃ t ≥ m, s t = .tick i

def WaitFree (a : Execution n Q R M) : Prop :=
  ∀ t j x, a.event t = .start j x → Continues a.schedule j.1 →
    ∃ k > t, ∃ y, a.event k = .finish j y

def Invoked (a : Execution n Q R M) (l : ℕ) (j : Job n) : Prop :=
  ∃ t < l, ∃ x, a.event t = .start j x

def Earlier (a : Execution n Q R M) (l : ℕ) (i j : Job n) : Prop :=
  (i.1 = j.1 ∧ i.2 < j.2) ∨ ∃ t < l, ∃ u < l, t < u ∧
    (∃ y, a.event t = .finish i y) ∧ (∃ x, a.event u = .start j x)

structure Covers (a : Execution n Q R M) (l : ℕ) (w : Queue.Work n) : Prop where
  jobs : ∀ j, j ∈ w.jobs ↔ a.Invoked l j
  arguments : ∀ t < l, ∀ j x, a.event t = .start j x → w.input j = x
  responses : ∀ t < l, ∀ j y, a.event t = .finish j y → j ∈ w.jobs ∧ w.output j = y

def Linearizable (a : Execution n Q R M) (l : ℕ) : Prop :=
  ∃ w, a.Covers l w ∧ Queue.Linear w (a.Earlier l)

end Execution

def Correct {Q R M : Type} {n : ℕ} (D : Device Q R M) (d : Driver n Q R) : Prop :=
  ∀ s : Schedule n, let a : Execution n Q R M := ⟨D, d, s⟩
    (∀ l, a.Linearizable l) ∧ a.WaitFree

namespace Counter

@[ext] structure Store where
  cell : ℕ → ℕ
  input : List Bool
  outRev : List Bool

namespace Store

def set (s : Store) (i a : ℕ) : Store := {s with cell := Function.update s.cell i a}

def inc (s : Store) (i : ℕ) : Store := s.set i (s.cell i + 1)

def dec (s : Store) (i : ℕ) : Store := s.set i (s.cell i - 1)

def send (s : Store) (b : Bool) : Store := {s with outRev := b :: s.outRev}

def drop (s : Store) : Store := {s with input := s.input.tail}

end Store

abbrev Word := List Bool

def start (x : Word) : Store := ⟨fun _ => 0, x, []⟩

inductive Op (L : Type) where
  | halt
  | go (next : L)
  | add (i : ℕ) (next : L)
  | test (i : ℕ) (consume : Bool) (zero pos : L)
  | get (eof no yes : L)
  | put (b : Bool) (next : L)

def Op.act {L : Type} (s : Store) : Op L → Option (L × Store)
  | .halt => none
  | .go l => some (l, s)
  | .add i l => some (l, s.inc i)
  | .test i dec l r =>
    if s.cell i = 0 then some (l, s) else some (r, if dec then s.dec i else s)
  | .get l k r =>
    match s.input with
    | [] => some (l, s)
    | b :: _ => some (if b then r else k, s.drop)
  | .put b l => some (l, s.send b)

inductive Outputs {L : Type} (c : L → Op L) (y : Word) : L → Store → Prop where
  | done {l} {s : Store} : c l = .halt → s.outRev.reverse = y → Outputs c y l s
  | more {l s k t} : (c l).act s = some (k, t) → Outputs c y k t → Outputs c y l s

/-- A deterministic finite instruction table computes the word function. -/
def Computed (f : Word → Word) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (l : L) (c : L → Op L),
    ∀ x, Outputs c (f x) l (start x)

end Counter

namespace Frame

def digits (n : ℕ) : Bits := if n = 0 then [false] else n.bits.reverse

def field (x : Bits) : Bits := List.replicate x.length true ++ false :: x

def code (n : ℕ) := field (digits n)

def triple (a b c : Bits) := field a ++ (field b ++ (field c ++ []))

def argument : Request → Bits
  | .enqueue x => false :: false :: x
  | .dequeue => [false, true]

def result : Answer → Bits
  | .ack => [false, false]
  | .empty => [false, true]
  | .item x => true :: x

def ready {n : ℕ} (j : Job n) : Bits :=
  triple (digits n) (digits j.2) (digits (j.1.val + 1))

def invoke (p : Bits) (x : Request) : Bits := triple [false] p (argument x)

def reply (p r : Bits) : Bits := triple [true] p r

inductive Action where
  | read (r : ℕ) (p : Bits)
  | write (r : ℕ) (v p : Bits)
  | test (r : ℕ) (p : Bits)
  | ret (v p : Bits)

def Action.code : Action → Bits
  | .read r p => Frame.code 1 ++ Frame.code r ++ p
  | .write r v p => Frame.code 2 ++ Frame.code r ++ (field v ++ p)
  | .test r p => Frame.code 3 ++ Frame.code r ++ p
  | .ret v p => Frame.code 4 ++ (field v ++ p)

end Frame

open Frame

/-- A private machine for `d`. The `busy` relation is an invariant, not
an input to the machine. It must hold on entry and after each action,
including a read of an arbitrary binary string. -/
structure Controller {n : ℕ} (d : Driver n Raw RawReply) where
  next : Bits → Action
  computed : Counter.Computed (fun s => (next s).code)
  busy : Job n → Request → List RawReply → Bits → Prop
  start : ∀ j x, busy j x [] (invoke (ready j) x)
  finish : ∀ {j x rs s y}, busy j x rs s → d j x rs = .inl y →
    next s = .ret (result y) (ready (j.1, j.2 + 1))
  read : ∀ {j x rs s r}, busy j x rs s → d j x rs = .inr (.read r) →
    ∃ p, next s = .read r p ∧ ∀ v, busy j x (rs ++ [(v, false)]) (reply p v)
  write : ∀ {j x rs s r v}, busy j x rs s → d j x rs = .inr (.write r v) →
    ∃ p, next s = .write r v p ∧ busy j x (rs ++ [([], false)]) p
  test : ∀ {j x rs s r}, busy j x rs s → d j x rs = .inr (.test r) →
    ∃ p, next s = .test r p ∧ ∀ b, busy j x (rs ++ [([], b)]) (reply p [b])

/-- For every finite process count at least two there is a deterministic
wait-free linearizable FIFO implementation from registers and test-and-set
with a primitive recursive next-action rule and a single-word controller. -/
def Claim.waitFreeExactFIFO : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ d : Driver n (RAM.Op ℕ ℕ Bits) (Bits × Bool),
      Effective.ActionRule d ∧ Correct RAM.hardware d ∧ Nonempty (Controller d)

end TruthMines.Results.CommonTwoQueue

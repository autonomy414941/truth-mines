module

public import TruthMines.Results.TwoRegisters.Model

/-!
# Implementing two-slot scans by individual reads

Read left, right, then left again. The last read checks a stamp formed
from the writer's name and a private counter incremented on every write.
A failed check restarts the scan. No process needs to know another
process's private counter, or compare the payloads in the registers.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

abbrev Stamp := Option (Name × ℕ)

structure Word (V : Type) where
  stamp : Stamp
  data : V

inductive Phase (V : Type)
  | idle
  | one (left : Word V)
  | both (left right : Word V)

structure Thread (V S : Type) where
  ticket : ℕ
  code : S
  phase : Phase V

abbrev Concrete (V S : Type) := State (Word V) (Thread V S)

variable {V S D : Type}

def pair (a b : Word V) : Bank V
  | .left => a.data
  | .right => b.data

def confirm (l : Thread V S) (k : Bank V → S) (a b c : Word V) : Thread V S :=
  ⟨l.ticket, if c.stamp = a.stamp then k (pair a b) else l.code, .idle⟩

def issue (i : Name) (l : Thread V S) : Command V S D → Instruction (Word V) (Thread V S) D
  | .done d => .done d
  | .post j v s => .write j ⟨some (i,l.ticket),v⟩ ⟨l.ticket+1,s,.idle⟩
  | .scan k =>
    match l.phase with
    | .idle => .read .left (fun a => {l with phase := .one a})
    | .one a => .read .right (fun b => {l with phase := .both a b})
    | .both a b => .read .left (confirm l k a b)

def Machine.compile (M : Machine V S D) : Protocol (Word V) (Thread V S) D where
  initial := fun j => ⟨none,M.initial j⟩
  start := fun i d => ⟨0,M.start i d,.idle⟩
  next := fun i l => issue i l (M.next i l.code)

theorem issued_done {M : Machine V S D} {l : Thread V S} {i : Name} {d : D} :
    M.compile.next i l = .done d ↔ M.next i l.code = .done d := by
  simp only [Machine.compile,issue]
  cases M.next i l.code <;> cases l.phase <;> simp

/-- A trace of the ordinary read/write protocol. -/
structure Trace (V S D : Type) where
  machine : Machine V S D
  input : Name → D
  schedule : Schedule

namespace Trace

variable (E : Trace V S D)

def state (t : ℕ) : Concrete V S := E.machine.compile.run E.input E.schedule t

def thread (i : Name) (t : ℕ) := (E.state t).pc i
def mem (t : ℕ) := (E.state t).mem
def cmd (i : Name) (t : ℕ) := E.machine.next i (E.thread i t).code

/-- All the local cases, including all three read steps. -/
inductive Move (i : Name) (t : ℕ) : Concrete V S → Prop
  | done {d} (op : E.cmd i t = .done d) : Move i t (E.state t)
  | post {j v s} (op : E.cmd i t = .post j v s) :
      Move i t ((E.state t).change i ⟨(E.thread i t).ticket+1,s,.idle⟩
        (Function.update (E.mem t) j ⟨some (i,(E.thread i t).ticket),v⟩))
  | first {k} (op : E.cmd i t = .scan k) (p : (E.thread i t).phase = .idle) :
      Move i t ((E.state t).change i
        {(E.thread i t) with phase := .one (E.mem t .left)} (E.mem t))
  | middle {k a} (op : E.cmd i t = .scan k) (p : (E.thread i t).phase = .one a) :
      Move i t ((E.state t).change i
        {(E.thread i t) with phase := .both a (E.mem t .right)} (E.mem t))
  | last {k a b} (op : E.cmd i t = .scan k) (p : (E.thread i t).phase = .both a b) :
      Move i t ((E.state t).change i
        (confirm (E.thread i t) k a b (E.mem t .left)) (E.mem t))

variable {E} {i l : Name} {t u : ℕ}

theorem tick (E : Trace V S D) (t : ℕ) :
    E.state (t+1) = E.machine.compile.step (E.state t) (E.schedule t) := rfl

theorem move (h : E.schedule t = some i) : E.Move i t (E.state (t+1)) := by
  rw [tick,h]
  simp only [Protocol.step,show E.machine.compile.next i ((E.state t).pc i) =
    issue i (E.thread i t) (E.cmd i t) from rfl]
  cases op : E.cmd i t with
  | done _ => exact .done op
  | post _ _ _ => exact .post op
  | scan k =>
    simp only [issue]
    cases p : (E.thread i t).phase with
    | idle => exact .first op p
    | one _ => exact .middle op p
    | both _ _ => exact .last op p

theorem still (h : E.schedule t ≠ some l) : E.thread l (t+1) = E.thread l t := by
  unfold thread
  cases hs : E.schedule t with
  | none => rw [tick,hs]; rfl
  | some i =>
    have ne : l ≠ i := fun e => h (e.symm ▸ hs)
    have m := move hs
    generalize E.state (t+1) = y at m ⊢
    cases m <;> simp [State.change,ne]

theorem next_time (h : Often (fun t => E.schedule t = some i)) (t : ℕ) :
    ∃ u, t ≤ u ∧ E.schedule u = some i ∧ E.thread i u = E.thread i t ∧
      ∀ v, t ≤ v → v < u → E.schedule v ≠ some i := by
  classical
  have g : ∃ u, t ≤ u ∧ E.schedule u = some i := h t
  obtain ⟨le,hs⟩ := Nat.find_spec g
  have no (v : ℕ) (hv : t ≤ v) (hw : v < Nat.find g) : E.schedule v ≠ some i :=
    fun e => Nat.find_min g hw ⟨hv,e⟩
  refine ⟨_,le,hs,?_,no⟩
  generalize Nat.find g = u at le no ⊢
  clear hs
  induction u, le using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    rw [still (no u hu (by omega)),ih (fun v hv hw => no v hv (by omega))]

end Trace

end TruthMines.Results.TwoRegisters

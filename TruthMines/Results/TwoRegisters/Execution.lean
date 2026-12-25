module

public import TruthMines.Results.TwoRegisters.Algorithm

/-!
# Reading the execution one instruction at a time

Time t refers to the state just before step t. An idle time leaves the
entire configuration unchanged. Statements about a process count only
steps in which the schedule picks that process.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

def Stage.Read (k : Stage) : Prop := k = .readR ∨ k = .readL

def put : Slot → Stage
  | .left => .putL
  | .right => .putR

variable {D : Type}

/-- The possible changes in a selected private state. -/
inductive Visit (i : Name) (s : Local D) (m : Memory D) : Local D → Prop
  | left (h : s.stage = .putL) : Visit i s m (s.atStage .readR)
  | right (h : s.stage = .putR) : Visit i s m (s.atStage .readL)
  | save (h : s.stage = .readR) (le : ∀ j, (m j).tag ≤ s.round) :
      Visit i s m {s with saved := m .right, stage := .putR}
  | retry (h : s.stage = .readL) (le : ∀ j, (m j).tag ≤ s.round)
      (miss : ¬ ((m .left).tag = s.round ∧ (m .right).tag = s.round)) :
      Visit i s m (s.atStage .putL)
  | normal (h : s.stage = .readL) (eq : ∀ j, (m j).tag = s.round) :
      Visit i s m (finish i s (m .left))
  | late (h : s.stage.Read) (j : Slot) (gt : s.round < (m j).tag) :
      Visit i s m (s.advance (m j).val .stopped)
  | done (h : s.stage = .stopped) : Visit i s m s

theorem Visit.scan {i : Name} {s : Local D} {m : Memory D} (h : s.stage.Read) :
    Visit i s m (TwoRegisters.scan i s m) := by
  unfold TwoRegisters.scan
  split
  · exact .late h .left ‹_›
  rename_i ha
  split
  · exact .late h .right ‹_›
  rename_i hb
  have le : ∀ j, (m j).tag ≤ s.round := by
    intro j
    cases j
    · exact le_of_not_gt ha
    · exact le_of_not_gt hb
  split
  · exact .save ‹_› le
  rename_i hn
  have hr := h.resolve_left hn
  split
  · rename_i e; exact .normal hr (fun j => by cases j; exact e.1; exact e.2)
  exact .retry hr le ‹_›

structure Exec (D : Type) where
  input : Name → D
  schedule : Schedule

namespace Exec

variable [Inhabited D] (E : Exec D)

def state (t : ℕ) := (algorithm D).run E.input E.schedule t
def loc (i : Name) (t : ℕ) := (E.state t).pc i
def mem (t : ℕ) := (E.state t).mem
def rd (i : Name) (t : ℕ) := (E.loc i t).round
def op (i : Name) (t : ℕ) := (E.loc i t).stage
def val (i : Name) (t : ℕ) := (E.loc i t).pref
def buf (i : Name) (t : ℕ) := (E.loc i t).saved

def Post (j : Slot) (i : Name) (t : ℕ) : Prop :=
  E.schedule t = some i ∧ E.op i t = put j

def Read (i : Name) (t : ℕ) : Prop :=
  E.schedule t = some i ∧ (E.op i t).Read

def Normal (i : Name) (t : ℕ) : Prop :=
  E.schedule t = some i ∧ E.op i t = .readL ∧ ∀ j, (E.mem t j).tag = E.rd i t

@[simp] theorem rd_zero (i : Name) : E.rd i 0 = 1 := rfl
@[simp] theorem op_zero (i : Name) : E.op i 0 = .putL := rfl
@[simp] theorem val_zero (i : Name) : E.val i 0 = E.input i := rfl
@[simp] theorem tag_zero (j : Slot) : (E.mem 0 j).tag = 0 := rfl

variable {E} {i k : Name} {t u : ℕ} {j : Slot}

theorem tick (E : Exec D) (t : ℕ) :
    E.state (t+1) = (algorithm D).step (E.state t) (E.schedule t) := rfl

theorem still (h : E.schedule t ≠ some i) : E.loc i (t+1) = E.loc i t := by
  unfold loc
  rw [tick]
  cases hs : E.schedule t with
  | none => rfl
  | some k =>
    have ne : i ≠ k := fun he => h (he.symm ▸ hs)
    simp only [Machine.step]
    split <;> simp [State.change,ne]

theorem visit (h : E.schedule t = some i) :
    Visit i (E.loc i t) (E.mem t) (E.loc i (t+1)) := by
  unfold loc
  rw [tick,h]
  change Visit i (E.loc i t) _ (((algorithm D).step (E.state t) (some i)).pc i)
  simp only [Machine.step,show (algorithm D).next = command from rfl, command,
    show (E.state t).pc i = E.loc i t from rfl]
  cases e : (E.loc i t).stage <;> simp only [State.change,Function.update_self]
  · exact .left e
  · exact .scan (.inl e)
  · exact .right e
  · exact .scan (.inr e)
  · exact .done e

theorem mem_step (E : Exec D) (j : Slot) (t : ℕ) :
    (E.mem (t+1) j = E.mem t j ∧ ¬∃ i, E.Post j i t) ∨
    ∃ i, E.Post j i t ∧ E.mem (t+1) j = (E.loc i t).message i := by
  simp only [mem, tick, Post, op, loc]
  cases h : E.schedule t with
  | none => simp [Machine.step]
  | some i =>
    simp only [Machine.step,show (algorithm D).next = command from rfl, command]
    cases j <;> cases e : ((E.state t).pc i).stage <;>
      simp [put,State.change,eq_comm,e]

theorem Post.after (h : E.Post j i t) :
    E.mem (t+1) j = (E.loc i t).message i := by
  obtain ⟨_,hn⟩|⟨k,hk,he⟩ := E.mem_step j t
  · exact (hn ⟨i,h⟩).elim
  have e : k = i := Option.some.inj (hk.1.symm.trans h.1)
  exact e ▸ he

theorem Post.next (h : E.Post j i t) : (E.op i (t+1)).Read := by
  have h' := h.2
  unfold op at *
  have v := visit h.1
  generalize E.loc i (t+1) = s at v ⊢
  cases v <;> cases j <;> simp_all [put,Local.atStage,Stage.Read]

theorem between {α : Type} (f : ℕ → α) (h : t ≤ u)
    (e : ∀ v, t ≤ v → v < u → f (v+1) = f v) : f u = f t := by
  induction u, h using Nat.le_induction with
  | base => rfl
  | succ v hv ih => rw [e _ hv (by omega), ih (fun w hw hw' => e w hw (by omega))]

theorem no_steps (h : t ≤ u) (hs : ∀ v, t ≤ v → v < u → E.schedule v ≠ some i) :
    E.loc i u = E.loc i t :=
  between _ h (fun v hv hu => still (hs v hv hu))

theorem mem_same (h : t ≤ u) (hs : ∀ v, t ≤ v → v < u → ¬∃ i, E.Post j i v) :
    E.mem u j = E.mem t j := by
  apply between (fun v => E.mem v j) h
  intro v hv hu
  exact ((E.mem_step j v).resolve_right (fun ⟨i,hi,_⟩ => hs v hv hu ⟨i,hi⟩)).1

end Exec

end TruthMines.Results.TwoRegisters

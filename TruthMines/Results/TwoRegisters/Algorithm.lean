module

public import TruthMines.Results.TwoRegisters.Model

/-!
# A rotating two-register protocol

In each round one process P can decide, one process Q keeps its
estimate, and a third process R copies either of the others if seen.
P copies Q if seen, and decides if it did not see R. Here "seen" means
the writer of a **current round** message in one of two observations:
the right slot after posting left, and the left slot after posting right.

A scan finding a later round returns the estimate it finds there
immediately. A final scan with missing entries retries the same round.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

def P (r : ℕ) : Name :=
  if r % 3 = 0 then .red else if r % 3 = 1 then .green else .blue

def Q (r : ℕ) : Name :=
  if r % 3 = 0 then .green else if r % 3 = 1 then .blue else .red

def R (r : ℕ) : Name :=
  if r % 3 = 0 then .blue else if r % 3 = 1 then .red else .green

theorem roles (r : ℕ) : P r ≠ Q r ∧ P r ≠ R r ∧ Q r ≠ R r ∧
    ∀ i, i = P r ∨ i = Q r ∨ i = R r := by
  by_cases h : r % 3 = 0
  · simp [P,Q,R,h]
    intro i; cases i <;> simp
  by_cases e : r % 3 = 1
  · simp [P,Q,R,e]
    intro i; cases i <;> simp
  simp [P,Q,R,h,e]
  intro i; cases i <;> simp

def Copies (r : ℕ) (i j : Name) : Prop :=
  (i = P r ∧ j = Q r) ∨ (i = R r ∧ j ≠ i)

instance (r : ℕ) (i j : Name) : Decidable (Copies r i j) := by
  unfold Copies; infer_instance

structure Message (D : Type) where
  tag : ℕ
  owner : Name
  val : D

abbrev Memory (D : Type) := Bank (Message D)

inductive Stage | putL | readR | putR | readL | stopped
  deriving DecidableEq, Repr

structure Local (D : Type) where
  round : ℕ
  pref : D
  saved : Message D
  stage : Stage

variable {D : Type}

def Local.message (s : Local D) (i : Name) : Message D := ⟨s.round,i,s.pref⟩

def Local.atStage (s : Local D) (k : Stage) : Local D := {s with stage := k}

def Local.advance (s : Local D) (v : D) (k : Stage) : Local D :=
  {s with round := s.round+1, pref := v, stage := k}

def Accept (r : ℕ) (i : Name) (m : Message D) : Prop :=
  m.tag = r ∧ Copies r i m.owner

instance (r : ℕ) (i : Name) (m : Message D) : Decidable (Accept r i m) := by
  unfold Accept; infer_instance

def choice (i : Name) (s : Local D) (l : Message D) : D :=
  if Accept s.round i l then l.val else
  if Accept s.round i s.saved then s.saved.val else s.pref

def Decide (i : Name) (s : Local D) (l : Message D) : Prop :=
  i = P s.round ∧ l.owner ≠ R s.round ∧
    (s.saved.tag = s.round → s.saved.owner ≠ R s.round)

instance (i : Name) (s : Local D) (l : Message D) : Decidable (Decide i s l) := by
  unfold Decide; infer_instance

def finish (i : Name) (s : Local D) (l : Message D) : Local D :=
  s.advance (choice i s l) (if Decide i s l then .stopped else .putL)

def scan (i : Name) (s : Local D) (m : Memory D) : Local D :=
  if s.round < (m .left).tag then s.advance (m .left).val .stopped else
  if s.round < (m .right).tag then s.advance (m .right).val .stopped else
  if s.stage = .readR then {s with saved := m .right, stage := .putR} else
  if (m .left).tag = s.round ∧ (m .right).tag = s.round then finish i s (m .left)
  else s.atStage .putL

def command (i : Name) (s : Local D) : Command (Message D) (Local D) D :=
  match s.stage with
  | .putL => .post .left (s.message i) (s.atStage .readR)
  | .putR => .post .right (s.message i) (s.atStage .readL)
  | .readR | .readL => .scan (scan i s)
  | .stopped => .done s.pref

/-- A fixed dummy value in round zero is never eligible for copying. -/
def algorithm (D : Type) [Inhabited D] : Machine (Message D) (Local D) D where
  initial := fun _ => ⟨0,.red,default⟩
  start := fun i d => ⟨1,d,⟨0,i,d⟩,.putL⟩
  next := command

theorem command_done {s : Local D} {i : Name} {d : D} :
    command i s = .done d ↔ s.stage = .stopped ∧ s.pref = d := by
  unfold command
  cases s.stage <;> simp

end TruthMines.Results.TwoRegisters

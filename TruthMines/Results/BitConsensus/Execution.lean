module

public import TruthMines.Results.BitConsensus.Evidence

/-!
# Projecting the deterministic execution onto a trace

For a scheduled worker we compute the new local state using
only its old state and the value returned by the addressed bit.
This decomposition will also describe solo executions.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

namespace Local

def posts : Local k → Bool
  | .put .. => true
  | _ => false

def address (hk : 0 < k) : Local k → Bit k
  | .put x _ => x
  | _ => first hk

def value : Local k → Bool
  | .put _ v => v
  | _ => false

def advance (w : Word k) : Local k → Local k
  | .scan z n ref [] buf => finish z n ref buf
  | .scan z n ref (x::todo) buf => .scan z n ref todo (update buf x (w x))
  | .put x _ => fresh k (w x)
  | .done v => .done v

def store (hk : 0 < k) (w : Word k) (c : Local k) :=
  if c.posts then update w (address hk c) c.value else w

end Local

variable {hk : 0 < k} {input : Input k} {σ : Schedule k}

theorem step_eq (hk : 0 < k) (c : State k (Local k)) (i : Worker k) :
    (protocol hk).step c i =
      ⟨Local.store hk c.mem (c.pc i),update c.pc i (Local.advance c.mem (c.pc i))⟩ := by
  unfold Protocol.step
  cases e : c.pc i with
  | scan z n w todo buf => cases todo <;> rfl
  | put => rfl
  | done v =>
    simp only [protocol,next,Local.store,Local.posts,Local.advance]
    simp [← e]

abbrev pc (hk : 0 < k) (input : Input k) (σ : Schedule k) (t : ℕ) :=
  ((protocol hk).run input σ t).pc

def trace (hk : 0 < k) (input : Input k) (σ : Schedule k) : Trace k where
  input := input
  who := σ
  mem t := ((protocol hk).run input σ t).mem
  writes t := (pc hk input σ t (σ t)).posts
  loc t := Local.address hk (pc hk input σ t (σ t))
  value t := (pc hk input σ t (σ t)).value

theorem tick (hk : 0 < k) (input : Input k) (σ : Schedule k) (t : ℕ) :
    (trace hk input σ).mem (t+1) =
      Local.store hk ((trace hk input σ).mem t) (pc hk input σ t (σ t)) := by
  simp only [trace,Protocol.run,step_eq,pc]

theorem own (hk : 0 < k) (input : Input k) (σ : Schedule k) (t : ℕ) :
    pc hk input σ (t+1) (σ t) =
      Local.advance ((trace hk input σ).mem t) (pc hk input σ t (σ t)) := by
  simp only [trace,pc,Protocol.run,step_eq,update_self]

theorem other (ne : i ≠ σ t) :
    pc hk input σ (t+1) i = pc hk input σ t i := by
  simp only [pc,Protocol.run,step_eq,update_of_ne ne]

theorem record (hk : 0 < k) (input : Input k) (σ : Schedule k) (t : ℕ) (i : Worker k) :
    (trace hk input σ).Record i t (pc hk input σ t i) := by
  induction t with
  | zero =>
    apply Trace.record_fresh
    exact .inl ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim,rfl⟩
  | succ t ih =>
    by_cases e : i = σ t
    · subst i
      rw [own]
      cases he : pc hk input σ t (σ t) with
      | scan z n w todo buf =>
        rw [he] at ih
        have no : (trace hk input σ).writes t ≠ true := by simp [trace,he,Local.posts]
        have step := fun h => (no h).elim (C := σ t ≠ σ t)
        cases todo with
        | nil => exact Trace.record_finish (ih.extend step)
        | cons x xs => exact Trace.record_read ih step
      | put x v =>
        apply Trace.record_fresh
        refine .inr ⟨t,by omega,?_,rfl,fun _ lo hi => (hi.not_ge lo).elim,?_⟩
        · simp [trace,he,Local.posts]
        · simp [Trace.old,trace,he,Local.address]
      | done v =>
        rw [he] at ih
        exact ih.extend (by simp [trace,he,Local.posts])
    rw [other e]
    exact ih.extend (fun _ => Ne.symm e)

theorem law (hk : 0 < k) (input : Input k) (σ : Schedule k) : (trace hk input σ).Law := by
  refine ⟨tick hk input σ,?_⟩
  intro t hw
  have inv := record hk input σ t (σ t)
  change (pc hk input σ t (σ t)).posts = true at hw
  cases e : pc hk input σ t (σ t) with
  | scan | done => simp [e,Local.posts] at hw
  | put x v =>
    rw [e] at inv
    simp only [trace,e,Local.address,Local.value]
    exact inv

end TruthMines.Results.BitConsensus

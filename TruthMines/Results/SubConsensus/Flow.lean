module

public import TruthMines.Results.SubConsensus.Program

/-!
# Flow of time at a single instance
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory

variable {P D : Type}

namespace Reduce

variable {L : Log P D} {p : P} {g : Triple P} {a b k : ℕ}

def atTime (L : Log P D) (g : Triple P) (k : ℕ) : State := (L.mem k).cells g

theorem effect {z : Op} (h : L.At p k (act g z)) :
    atTime L g (k+1) = (State.step z (atTime L g k)).1 := by
  unfold atTime
  rw [L.step k h.1,h.2]
  simp only [act,Call.eval,update_self]
  rfl

theorem unchanged (hk : k < L.len) (h : ∀ p z, ¬L.At p k (act g z)) :
    atTime L g (k+1) = atTime L g k := by
  unfold atTime
  rw [L.step k hk]
  cases he : L.evt k with
  | none => rfl
  | some e =>
    obtain ⟨p,x⟩ := e
    cases x with
    | read | write => rfl
    | post => simp [Call.eval]; split <;> rfl
    | use i z =>
      by_cases hj : g = i
      · subst i; exact (h p z ⟨hk,he⟩).elim
      · simp only [Call.eval]
        exact @update_of_ne _ _ (Classical.typeDecidableEq _) _ _ hj _ _

def phase : State → ℕ
  | .empty => 0
  | .one _ | .full .. => 1
  | .sealed .. => 2
  | .live .. => 3

theorem later (g : Triple P) (h : a ≤ b) (hb : b ≤ L.len) :
    phase (atTime L g a) ≤ phase (atTime L g b) := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine (ih (by omega)).trans ?_
    by_cases h : ∃ p z, L.At p k (act g z)
    · obtain ⟨p,z,hz⟩ := h
      rw [effect hz]
      cases atTime L g k <;> cases z <;> simp [phase,State.step,State.mark,State.pulse]
    · push Not at h
      rw [unchanged hb h]

theorem marked {v : Letter} (h : L.At p k (act g (.mark v))) (hk : k < b) (hb : b ≤ L.len) :
    1 ≤ phase (atTime L g b) := by
  refine le_trans ?_ (later g (Nat.succ_le_of_lt hk) hb)
  rw [effect h]
  cases atTime L g k <;> simp [phase,State.step,State.mark]

theorem pulsed {v : Letter} (h : L.At p k (act g (.pulse v))) (hk : k < b) (hb : b ≤ L.len)
    {r : ℕ} (hr : r ≤ phase (atTime L g k)) (hr' : r ≤ 2) :
    r+1 ≤ phase (atTime L g b) := by
  refine le_trans ?_ (later g (Nat.succ_le_of_lt hk) hb)
  rw [effect h]
  cases e : atTime L g k <;> simp [e,State.step,State.pulse,phase] at hr ⊢ <;> omega

/-- All live answers occur in the final pair, even though its order can reverse. -/
def among (s : State) (v : Letter) :=
  match s with
  | .live x y => v = x ∨ v = y
  | _ => False

theorem persists {v : Letter} (h : among (atTime L g k) v)
    (hk : k ≤ b) (hb : b ≤ L.len) : among (atTime L g b) v := by
  induction b,hk using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    specialize ih (by omega)
    by_cases he : ∃ p z, L.At p b (act g z)
    · obtain ⟨p,z,hz⟩ := he
      rw [effect hz]
      cases e : atTime L g b <;> cases z <;>
        simp only [e,among,State.step,State.mark,State.pulse,or_comm] at ih ⊢ <;> tauto
    · push Not at he
      rwa [unchanged hb he]

end Reduce

end TruthMines.Results.SubConsensus

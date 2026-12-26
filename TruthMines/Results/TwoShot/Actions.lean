module

public import TruthMines.Results.TwoShot.Nominate

/-!
# Isolating the two actions on the selected instance
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

def first (x : Contest P T) (p : P) : Program P T T.Reply :=
  .ask (.use () (x.first p)) fun r => .done r

def second : Option T.Op → Program P T (Option T.Reply)
  | some z => .ask (.use () z) fun r => .done (some r)
  | none => .ask .read fun _ => .done none

/-- Use a snapshot as the time of a pass. -/
def marker : Option T.Op → Call P (device P T)
  | some z => .use () z
  | none => .read

def cell (L : Log P T) (t : ℕ) : T.State := (L.mem t).cells ()

theorem first_cost (x : Contest P T) (p : P) :
    Budget (Only .object) 1 1 (first x p) :=
  Tree.Cost.ask (by simp [tag,Only]) (by intro i; simp [Call.cost]; split <;> decide) (m := 0)
    (j := 0) Nat.zero_lt_one (fun _ => Tree.Cost.ret _)

theorem second_cost (z : Option T.Op) :
    Budget (P := P) (T := T) (Only .object) 1 1 (second z) := by
  cases z with
  | none => exact read_cost (m := 0) Nat.zero_lt_one (fun _ => Tree.Cost.ret _)
  | some =>
    exact Tree.Cost.ask (by simp [tag,Only]) (by intro i; simp [Call.cost]; split <;> decide) (m := 0)
      (j := 0) Nat.zero_lt_one (fun _ => Tree.Cost.ret _)

theorem first_spec {p : P} {x : Contest P T} {r : T.Reply} {a b : ℕ}
    (h : L.Did p (first x p) a b r) : ∃ t, (a ≤ t ∧ t < b) ∧
      L.At p t (.use () (x.first p)) ∧ L.Quiet p a t ∧ L.Quiet p (t+1) b ∧
      (T.run (x.first p) (cell L t)).2 = r := by
  obtain ⟨t,g,l,ht,r,s⟩ := h.step
  exact ⟨t,⟨g,l⟩,ht,r,s.ret.2,s.ret.1⟩

theorem second_spec {p : P} {z : Option T.Op} {r : Option T.Reply} {a b : ℕ}
    (h : L.Did p (second z) a b r) :
    ∃ t, (a ≤ t ∧ t < b) ∧ L.At p t (marker z) ∧ L.Quiet p a t ∧ L.Quiet p (t+1) b ∧
      (T.probe (cell L t) z).2 = r := by
  cases z <;> obtain ⟨t,g,l,ht,r,s⟩ := h.step <;>
    exact ⟨t,⟨g,l⟩,ht,r,s.ret.2,s.ret.1⟩

theorem cell_call {p : P} {t : ℕ} {u : T.Op} (h : L.At p t (.use () u)) :
    cell L (t+1) = (T.run u (cell L t)).1 := by
  unfold cell
  rw [L.step t h.1,h.2]
  exact update_self _ _ _

theorem cell_probe {p : P} {t : ℕ} {z : Option T.Op} (h : L.At p t (marker z)) :
    cell L (t+1) = (T.probe (cell L t) z).1 := by
  cases z with
  | some => exact cell_call h
  | none =>
    unfold cell
    rw [L.step t h.1,h.2]
    rfl

theorem cell_same {t : ℕ} (ht : t < L.len) (h : ∀ p u, ¬L.At p t (.use () u)) :
    cell L (t+1) = cell L t := by
  unfold cell
  rw [L.step _ ht]
  cases he : L.evt t with
  | none => rfl
  | some m =>
    obtain ⟨p,c⟩ := m
    cases c with
    | read | write => rfl
    | post => simp [Call.eval]; split <;> rfl
    | use i u => exact (h p u ⟨ht,he⟩).elim

theorem marker_tag {z : Option T.Op} {j : Tag P} (h : tag (marker (T := T) z) = some j) :
    j = .object := by cases z <;> simp [marker,tag] at h; exact h.symm

end Wire

end TruthMines.Results.TwoShot

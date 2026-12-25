module

public import TruthMines.Core.Automata.Basic

/-!
# Signed endpoints

Track one state and a bit saying whether it bounds all other images
from below or above. A nonincreasing letter toggles the bit, while
a nondecreasing letter keeps it. The two initial bits stay opposite
even after the tracked states merge.
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.WeaklyMonotonic

variable {Q α : Type*} {A : Automaton Q α} {σ : α → Bool}

def track (A : Automaton Q α) (σ : α → Bool) : Automaton (Q × Bool) α :=
  ⟨fun p a => (A.step p.1 a, if σ a then !p.2 else p.2)⟩

lemma state (A : Automaton Q α) (σ : α → Bool) (p : Q × Bool) (w : List α) :
    ((track A σ).eval p w).1 = A.eval p.1 w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih ((track A σ).step p a)

lemma opposite (A : Automaton Q α) (σ : α → Bool) {p q : Q × Bool}
    (hne : p.2 ≠ q.2) (w : List α) :
    ((track A σ).eval p w).2 ≠ ((track A σ).eval q w).2 := by
  induction w generalizing p q with
  | nil => exact hne
  | cons a w ih =>
    rw [Automaton.eval_cons, Automaton.eval_cons]
    apply ih
    cases ha : σ a <;> simp [track, ha, hne]

variable [LinearOrder Q]

def Signs (A : Automaton Q α) (σ : α → Bool) : Prop :=
  ∀ a, if σ a then Antitone (fun x => A.step x a) else Monotone (fun x => A.step x a)

lemma signs_exist (hm : ∀ a, Monotone (fun x => A.step x a) ∨ Antitone (fun x => A.step x a)) :
    ∃ σ, Signs A σ := by
  classical
  refine ⟨fun a => decide (Antitone (fun x => A.step x a)), ?_⟩
  intro a
  by_cases ha : Antitone (fun x => A.step x a)
  · simp [ha]
  simp [ha, (hm a).resolve_right ha]

def Bounds (p : Q × Bool) (x : Q) : Prop := if p.2 then p.1 ≤ x else x ≤ p.1

lemma transport (h : Signs A σ) {p : Q × Bool} {x : Q} (hx : Bounds p x) (w : List α) :
    Bounds ((track A σ).eval p w) (A.eval x w) := by
  induction w generalizing p x with
  | nil => exact hx
  | cons a w ih =>
    rw [Automaton.eval_cons, Automaton.eval_cons]
    apply ih
    obtain ⟨q, b⟩ := p
    have ha := h a
    cases b <;> cases he : σ a <;> simp [Bounds, he, track] at ha hx ⊢ <;> exact ha hx

/-- It is enough to merge the two extremes in the common order. -/
lemma squeeze (h : Signs A σ) {l r : Q} (hl : ∀ x, l ≤ x) (hr : ∀ x, x ≤ r)
    {w : List α} (hw : A.eval l w = A.eval r w) : A.IsResetWord w := by
  refine ⟨A.eval r w, fun x => ?_⟩
  have ha := transport h (p := (l, true)) (show Bounds (l, true) x from hl x) w
  have hb := transport h (p := (r, false)) (show Bounds (r, false) x from hr x) w
  have he := opposite A σ (p := (l, true)) (q := (r, false)) (by simp) w
  unfold Bounds at ha hb
  rw [state, show (l, true).1 = l from rfl, hw] at ha
  rw [state] at hb
  split_ifs at ha hb <;> first | exact le_antisymm ha hb | exact le_antisymm hb ha | grind

end TruthMines.Results.WeaklyMonotonic

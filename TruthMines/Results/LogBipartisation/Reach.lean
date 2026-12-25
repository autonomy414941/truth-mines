module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite neighborhoods for a relation
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

variable {V : Type*} {E : V → V → Prop} {S : V → Prop} {n m : ℕ} {x y : V}

/-- Reachability from a set in at most the indicated number of steps. -/
def Near (E : V → V → Prop) (S : V → Prop) : ℕ → V → Prop
  | 0, v => S v
  | i+1, v => Near E S i v ∨ ∃ u, Near E S i u ∧ E u v

lemma Near.mono (h : Near E S n x) (le : n ≤ m) : Near E S m x := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma Near.start (h : S x) : Near E S n x :=
  Near.mono (n := 0) h (Nat.zero_le _)

lemma Near.step (h : Near E S n x) (e : E x y) : Near E S (n+1) y :=
  Or.inr ⟨x, h, e⟩

lemma Near.of_imp (h : Near E S n x) {T : V → Prop} (ht : ∀ y, S y → T y) :
    Near E T n x := by
  induction n generalizing x with
  | zero => exact ht x h
  | succ i ih =>
    rcases h with h | ⟨y, hy, e⟩
    · exact (ih h).mono (by omega)
    · exact (ih hy).step e

/-- Distance truncated one step beyond a region of interest. -/
def level (E : V → V → Prop) (S : V → Prop) (cap : ℕ) (v : V) : ℕ :=
  Nat.find (show ∃ r, Near E S r v ∨ cap ≤ r from ⟨cap, Or.inr le_rfl⟩)

lemma level_le_iff {cap : ℕ} (hm : m < cap) :
    level E S cap x ≤ m ↔ Near E S m x := by
  constructor
  · intro h
    have := Nat.find_spec (show ∃ r, Near E S r x ∨ cap ≤ r from ⟨cap, Or.inr le_rfl⟩)
    change Near E S (level E S cap x) x ∨ cap ≤ level E S cap x at this
    exact (this.resolve_right (by omega)).mono h
  · intro h
    exact Nat.find_min' _ (Or.inl h)

lemma level_step {cap : ℕ} (e : E x y) :
    level E S cap y ≤ level E S cap x + 1 := by
  by_cases h : level E S cap x < cap
  · have hh := (level_le_iff (E := E) (x := x) (S := S) h).mp le_rfl
    exact Nat.find_min' _ (Or.inl (hh.step e))
  · exact Nat.find_min' _ (Or.inr (by omega))

end TruthMines.Results.LogBipartisation

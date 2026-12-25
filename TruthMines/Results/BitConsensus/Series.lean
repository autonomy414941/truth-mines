module

public import TruthMines.Results.BitConsensus.Statement

/-!
# Consecutive collection intervals

The endpoints label configurations. A step at time t changes the
configuration at t into the one at t+1. A series of length zero has
identical endpoints. Positive length records ordered observations
without assuming they give an atomic snapshot.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

def rounds (k : ℕ) := (4*(k+1))^(2*k)

theorem rounds_pos (k : ℕ) : 0 < rounds k := Nat.pow_pos (by omega)

inductive Series (p : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | nil (a : ℕ) : Series p 0 a a
  | snoc {l a d b : ℕ} (prev : Series p l a d) (le : d ≤ b) (last : p d b) :
      Series p (l+1) a b

namespace Series

variable {p q : ℕ → ℕ → Prop} {m : ℕ}

theorem order (h : Series p l a b) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | snoc _ e _ ih => exact ih.trans e

theorem split (h : Series p (l+m) a b) :
    ∃ d, Series p l a d ∧ Series p m d b := by
  induction m generalizing b with
  | zero => exact ⟨b,h,.nil b⟩
  | succ m ih =>
    cases h with
    | snoc h le v =>
      obtain ⟨s,w,z⟩ := ih h
      exact ⟨s,w,.snoc z le v⟩

theorem one (h : Series p l a b) (hl : 0 < l) :
    ∃ s, a ≤ s ∧ s ≤ b ∧ p s b := by
  cases h with
  | nil => contradiction
  | snoc h le v => exact ⟨_,h.order,le,v⟩

theorem convert (h : Series p l a b)
    (f : ∀ s t, a ≤ s → s ≤ t → t ≤ b → p s t → q s t) :
    Series q l a b := by
  induction h with
  | nil => exact .nil _
  | snoc h le v ih =>
    exact .snoc (ih fun s t ha hs ht => f s t ha hs (ht.trans le)) le
      (f _ _ h.order le le_rfl v)

end Series

end TruthMines.Results.BitConsensus

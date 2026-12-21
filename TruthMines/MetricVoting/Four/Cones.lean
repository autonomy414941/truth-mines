module

/-!
# Binary subdivision of a cone with four generators

Reorder generators by rotation and transposition. A fork replaces the second
generator by the sum of the first two, in each of the two orders. The children
cover the parent by comparing the first two nonnegative coordinates. The
state and the assertions checked at a leaf differ for the two applications.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

inductive Tree (W : Type) where
  | leaf (w : W)
  | turn (t : Tree W)
  | swap (t : Tree W)
  | fork (l r : Tree W)

namespace Tree

variable {W S : Type}

def check (turn swap add : S → S) (leaf : S → W → Bool) : Tree W → S → Bool
  | .leaf w, s => leaf s w
  | .turn t, s => check turn swap add leaf t (turn s)
  | .swap t, s => check turn swap add leaf t (swap s)
  | .fork l r, s => check turn swap add leaf l (add s) &&
      check turn swap add leaf r (add (swap s))

theorem sound (turn swap add : S → S) (leaf : S → W → Bool) (G : S → Prop)
    (ht : ∀ s, G (turn s) → G s)
    (hs : ∀ s, G (swap s) → G s)
    (ha : ∀ s, G (add s) → G (add (swap s)) → G s)
    (hl : ∀ s w, leaf s w = true → G s) (t : Tree W) (s : S)
    (h : check turn swap add leaf t s = true) : G s := by
  induction t generalizing s with
  | leaf w => exact hl _ _ h
  | turn t ih => exact ht _ (ih _ h)
  | swap t ih => exact hs _ (ih _ h)
  | fork l r il ir =>
    rw [check, Bool.and_eq_true] at h
    exact ha _ (il _ h.1) (ir _ h.2)

end Tree

end TruthMines.MetricVoting.Four

module

public import TruthMines.Results.FivePorts.Replies

/-!
# Implications for the propositional check
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

namespace Check

theorem fact (p : Prop) (h : p) (e : ¬p) : False := e h
theorem impossible (e : False) : False := e

theorem left (p q : Prop) (h : p ∧ q) (e : ¬p) : False := e h.1
theorem right (p q : Prop) (h : p ∧ q) (e : ¬q) : False := e h.2
theorem both (p q : Prop) (h : ¬(p ∧ q)) (a : p) (b : q) : False := h ⟨a,b⟩
theorem either (p q : Prop) (h : p ∨ q) (m : ¬p) (n : ¬q) : False := h.elim m n
theorem inl (p q : Prop) (h : ¬(p ∨ q)) (a : p) : False := h (.inl a)
theorem inr (p q : Prop) (h : ¬(p ∨ q)) (b : q) : False := h (.inr b)
theorem opp (p : Prop) (h : ¬p) (a : p) : False := h a
theorem dne (p : Prop) (h : ¬¬p) (a : ¬p) : False := h a

theorem unique (x a b : Name) (h : a ≠ b) (p : x = a) (q : x = b) : False :=
  h (p.symm.trans q)
theorem sameLabel (x y a : Name) (h : x ≠ y) (p : x = a) (q : y = a) : False :=
  h (p.trans q.symm)
theorem moveRight (x y a : Name) (h : x = y) (p : x = a) (q : y ≠ a) : False :=
  q (h.symm.trans p)
theorem moveLeft (x y a : Name) (h : x = y) (p : x ≠ a) (q : y = a) : False :=
  p (h.trans q)

end Check

end TruthMines.Results.FivePorts

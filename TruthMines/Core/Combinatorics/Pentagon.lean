module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! The native five-cycle and the exact cyclic-coordinate predicate used by finite graph codes. -/

@[expose] public section

namespace TruthMines.Core.Combinatorics.Pentagon

abbrev Site := Fin 5
abbrev Near (a b : Site) : Prop := (SimpleGraph.cycleGraph 5).Adj a b

theorem near_iff_add (a b : Site) : Near a b ↔ a + 1 = b ∨ b + 1 = a := by
  revert a b
  decide

theorem near_ne (a b : Site) (h : Near a b) : a ≠ b :=
  (SimpleGraph.cycleGraph 5).ne_of_adj h

theorem no_triangle : ∀ a b c, Near a b → Near b c → Near c a → False := by decide

end TruthMines.Core.Combinatorics.Pentagon

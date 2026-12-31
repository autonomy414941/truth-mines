module

public import TruthMines.Results.BinaryMultiplyingChannel.Positions

/-!
# The six-cycle

If the two heavy positions differ, the two positions alone have support
the six edges of a three-by-three array off its diagonal. `Turn` encodes
an ordered pair by its first position and the direction to the second.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset
open scoped Classical

abbrev Turn := Fin 3 × Bool

def dest (p : Turn) : Fin 3 := if p.2 then p.1 + 1 else p.1 + 2

theorem turn_ext : ∀ p q : Turn, p.1 = q.1 → dest p = dest q → p = q := by decide

abbrev Cycle (D : Type) := Turn × D × D

variable {U T D : Type}

def cx (z : Cycle D) : Fin 3 × D := (z.1.1, z.2.1)

def cy (z : Cycle D) : Fin 3 × D := (dest z.1, z.2.2)

theorem joint_cycle : Joint (cx : Cycle D → _) cy := by
  intro u v he
  simp only [both, cx, cy, Prod.mk.injEq] at he
  exact Prod.ext (turn_ext _ _ he.1.1 he.2.1) (Prod.ext he.1.2 he.2.2)

theorem mass_turn : mass Turn = 6 := by norm_num [mass, Turn]

def order (b : Bool) (p : U × U) : U × U := if b then p else p.swap

@[simp] theorem order_order (b : Bool) (p : U × U) : order b (order b p) = p := by
  cases b <;> rfl

theorem weave_turn (p : Turn) (a b c : U) :
    weave p.1 a (order p.2 (b, c)).1 (order p.2 (b, c)).2 =
      weave (dest p) b (order p.2 (c, a)).1 (order p.2 (c, a)).2 := by
  have hh (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := three_cases 0 i
  rcases p with ⟨i, t⟩
  funext j
  rcases hh i with rfl | rfl | rfl <;> rcases hh j with rfl | rfl | rfl <;> cases t <;> rfl

end TruthMines.BMC

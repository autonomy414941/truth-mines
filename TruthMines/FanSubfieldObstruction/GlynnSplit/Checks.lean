import TruthMines.FanSubfieldObstruction.GlynnFastWords
import TruthMines.FanSubfieldObstruction.GlynnSplitWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

open GlynnFast GlynnSplitWords

/-- The three simultaneous matrix products in a split-row witness. -/
structure Products (a b q : Nat → Nat × Nat) (p undo l r : Nat → Nat) : Prop where
  left_eq : ∀ j : Fin 77, checkRow 210 (p j.val) (wide a) (l j.val) (wide q j.val)
  right_eq : ∀ j : Fin 77, checkRow 210 (p j.val) (wide b) (r j.val) (wide q j.val)
  inverse_eq : ∀ j : Fin 77, checkRow 77 (undo j.val) (wide q) 1 (unitWord j)
  nonzero : ∀ j : Fin 77, coeff (l j.val) ≠ 0 ∨ coeff (r j.val) ≠ 0

/-- Cover a finite row index by blocks of eight. The final block wraps. -/
theorem of_blocks {n : Nat} [NeZero n] {P : Fin n → Prop}
    (h : ∀ b : Fin ((n+7)/8), ∀ c : Fin 8, P (Fin.ofNat n (8*b.val+c.val))) :
    ∀ i, P i := by
  intro i
  let b : Fin ((n+7)/8) := ⟨i.val/8, by have := i.isLt; omega⟩
  let c : Fin 8 := ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  have he : Fin.ofNat n (8*b.val+c.val) = i := Fin.ext (by
    change (8*(i.val/8)+i.val%8)%n = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt])
  exact he ▸ h b c

macro "check_rows" : tactic =>
  `(tactic| (apply of_blocks; intro b; fin_cases b <;> decide +kernel))

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # The order of the special linear group in dimension two -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups

namespace TruthMines.ZetaMultiplicity

theorem card_SL₂ (F : Type) [Field F] [Fintype F] :
    Nat.card SL(2,F) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Fˣ))
  rw [card_SL_mul_card_units, card_GL_field, Fin.prod_univ_two, Nat.card_units,
    Nat.card_eq_fintype_card]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Fintype.card F from Fintype.card_pos)
  rw [hk, show (1+k)^2 - 1 = k * (k+2) by
        rw [show (1+k)^2 = k * (k+2)+1 by ring, Nat.add_sub_cancel],
      show (1+k)^2 - (1+k) = k * (1+k) by
        rw [show (1+k)^2 = k * (1+k)+(1+k) by ring, Nat.add_sub_cancel],
      Nat.add_sub_cancel_left]
  ring

end TruthMines.ZetaMultiplicity

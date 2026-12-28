module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveSubgroups
import Mathlib.Tactic.LinearCombination

/-! # The order of the split projective torus in odd characteristic -/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F]

theorem inv_i {i : Fˣ} (hi : (i : F)^2 = -1) : (↑i⁻¹ : F) = -i := by
  apply mul_left_cancel₀ i.ne_zero
  rw [Units.mul_inv, mul_neg, ← sq, hi, neg_neg]

variable [Fintype F]

theorem two_ne (hq : Fintype.card F % 2 = 1) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (fun he => by rw [FiniteField.even_card_of_char_two he] at hq; omega)

theorem minus_one_ne (hq : Fintype.card F % 2 = 1) : (-1 : F) ≠ 1 :=
  fun he => two_ne hq (by linear_combination -he)

theorem card_T (hq : Fintype.card F % 2 = 1) :
    2 * Nat.card (T F) + 1 = Fintype.card F := by
  have he := proj_card_double (minus_one_ne hq) (Split.torus F) ⟨-1, upper_neg_one⟩
  rw [T, he, Split.card_torus]
  exact (Split.card_field F).symm

end TruthMines.ZetaMultiplicity.Odd

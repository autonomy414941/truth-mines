module

public import TruthMines.Results.ZetaMultiplicity.Statement
public import TruthMines.Results.ZetaMultiplicity.TraceZero
public import TruthMines.Results.ZetaMultiplicity.Affine
public import TruthMines.Results.ZetaMultiplicity.ProjectiveTorus

/-! # The projective Borel and the normalizer of the split torus -/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

variable (F) in
def B := (borel F).map (proj F)

variable [Fintype F]

theorem card_B (hq : Fintype.card F % 4 = 3) :
    2 * Nat.card (B F) = Fintype.card Fˣ * Fintype.card F :=
  (proj_card_double (signs_ne hq) (borel F) ⟨-1, 0, upper_neg_one⟩).trans (card_borel F)

theorem card_D (hq : Fintype.card F % 4 = 3) : Nat.card (D F) = Fintype.card Fˣ := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  exact (proj_card_double (signs_ne hq) (dihedral F) (.inl ⟨-1, upper_neg_one⟩)).trans (card_dihedral F)

end TruthMines.ZetaMultiplicity.Odd

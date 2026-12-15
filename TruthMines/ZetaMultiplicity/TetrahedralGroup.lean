module

public import TruthMines.ZetaMultiplicity.Rotation

/-! # Construction of the tetrahedral stabilizer and its seven cyclic pieces -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F]

/-- A tetrahedron in coordinates where its two chosen axes are the
Weyl involution and the diagonal involution. -/
def Tetrahedral (H : Subgroup PSL(2,F)) : Prop :=
  ∃ (i : Fˣ) (r : PSL(2,F)), (i : F)^2 = -1 ∧
    Frame (proj F (J F)) (diagHom F i) r ∧ (∃ w ∈ T F, IsConj r w) ∧
    H = tetra (proj F (J F)) (diagHom F i) r

theorem tetrahedral_exists (hq : Fintype.card F % 12 = 1) : ∃ H : Subgroup PSL(2,F), Tetrahedral H := by
  obtain ⟨i, r, hi, h, hr⟩ := split_frame hq
  exact ⟨_, i, r, hi, h, hr, rfl⟩

namespace Tetrahedral

variable {H : Subgroup PSL(2,F)} (h : Tetrahedral H)

include h

theorem card : Nat.card H = 12 := by
  obtain ⟨i, r, _, he, _, rfl⟩ := h
  exact he.class_sum.1

theorem pieces : ToralPieces H 7 := by
  obtain ⟨i, r, _, he, ⟨w, hw, hr⟩, rfl⟩ := h
  exact he.toral (by rw [← diag_range]; exact ⟨i, rfl⟩) hw hr

end Tetrahedral
end TruthMines.ZetaMultiplicity.Odd

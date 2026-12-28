module

public import TruthMines.Results.ZetaMultiplicity.Statement
public import TruthMines.Results.ZetaMultiplicity.Rotation

/-! # Construction of the tetrahedral stabilizer and its seven cyclic pieces -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F]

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

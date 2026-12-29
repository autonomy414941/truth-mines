module

public import TruthMines.Results.LefschetzDiagonal.Statement
import TruthMines.Results.LefschetzDiagonal.Synthesis

/-! A single equation in an endomorphism algebra detects all Lefschetz inverses. -/

public section

namespace TruthMines.Results.LefschetzDiagonal

theorem matrixUnits : Claim.matrixUnits := by
  intro V _ _ n G L A h hL hd
  exact (hd.partial h).units h hL

theorem diagonalCriterion : Claim.diagonalCriterion := by
  intro V _ _ n G L A h hL
  exact ⟨fun hd => ((hd.partial h).units h hL).inverses h,
    fun hi => (hi.partial.units h hL).diagonal h⟩

theorem unique : Claim.unique := by
  intro V _ _ n G L T U h ht et hu eu
  exact h.ext fun _ _ i _ _ hv => (action h ht et hv i).trans (action h hu eu hv i).symm

end TruthMines.Results.LefschetzDiagonal

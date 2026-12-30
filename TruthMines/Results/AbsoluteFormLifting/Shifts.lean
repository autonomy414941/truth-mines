module

public import TruthMines.Results.AbsoluteFormLifting.Statement


/-! Complementary exterior and Koszul degrees. -/

public section

namespace TruthMines.Results.AbsoluteFormLifting

theorem complementary : Claim.shifts := by
  intro v h d t P Q x
  dsimp
  exact ⟨by ring, by ring, by ring⟩

theorem cylinder : Claim.gap := by
  intro d N c e n t a hN hn
  rw [hN, hn]
  ring

end TruthMines.Results.AbsoluteFormLifting

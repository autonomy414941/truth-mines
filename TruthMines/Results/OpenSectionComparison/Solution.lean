module

public import TruthMines.Results.OpenSectionComparison.Statement
import TruthMines.Results.OpenSectionComparison.Diagonal
import TruthMines.Results.OpenSectionComparison.Width
import TruthMines.Results.OpenSectionComparison.Truncation

/-! The width, diagonal and truncation criteria. -/

public section

namespace TruthMines.Results.OpenSectionComparison

theorem width : Claim.width := by
  intro w s F l h x
  exact F.annihilate l h x

theorem comparison : Claim.comparison := by
  intro A g R x h
  exact R.bottom x h

theorem step : Claim.step := by
  intro T p L x h
  exact L.raise h

theorem vanishing : Claim.vanishing := by
  intro T r L ht x hx
  obtain ⟨y, _, he⟩ := T.iterate r L hx
  exact he.symm.trans (ht y)

end TruthMines.Results.OpenSectionComparison

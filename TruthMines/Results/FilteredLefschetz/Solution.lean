module

public import TruthMines.Results.FilteredLefschetz.Statement
import TruthMines.Results.FilteredLefschetz.Powers
import TruthMines.Results.FilteredLefschetz.Lowering
import TruthMines.Results.FilteredLefschetz.Homology
import TruthMines.Results.FilteredLefschetz.Stability
import TruthMines.Results.FilteredLefschetz.Construction

/-! Hard Lefschetz and degeneration on representative pages. -/

public section

namespace TruthMines.Results.FilteredLefschetz

theorem construct : Claim.construct := by
  intro A _ P r d h
  exact Next.construction h

theorem short : Claim.short := by
  intro A _ P h n k hk x hx he
  exact h.short hk hx he

theorem primitive : Claim.primitive := by
  intro A _ P h n x hx
  exact h.primitive n hx

theorem vanish : Claim.vanish := by
  intro A B _ _ P Q r f hb hp hq hr h j x hx
  exact h.vanish hb hp hq hr hx

theorem homology : Claim.homology := by
  intro A _ P Q d hp h
  exact h.homology hp

theorem propagation : Claim.propagation := by
  intro A _ T hb hp
  exact T.hard hb hp

theorem degeneration : Claim.degeneration := by
  intro A _ T hb hp r hr j x hx
  exact T.vanish hb hp r hr hx

theorem stability : Claim.stability := by
  intro A _ T hb hp
  exact T.stable hb hp

end TruthMines.Results.FilteredLefschetz

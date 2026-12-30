module

public import TruthMines.Results.AbsoluteFormLifting.Statement
import TruthMines.Results.AbsoluteFormLifting.Cartan
import TruthMines.Results.AbsoluteFormLifting.Quotient
import TruthMines.Results.AbsoluteFormLifting.Shifts

/-! Horizontal descent and degree conversion. -/

public section

namespace TruthMines.Results.AbsoluteFormLifting

theorem lifting : Claim.lifting := by
  intro A _ C k w x hx
  exact C.lift hx

theorem cycles : Claim.cycles := by
  intro A _ C k w
  exact ⟨C.cycleEquiv k w, C.cycle_apply k w, C.map_exact k w⟩

theorem quotient : Claim.quotient := by
  intro A _ C k w
  exact ⟨C.quotientEquiv k w⟩

theorem descent : Claim.descent := by
  intro A _ C k w h x hx
  exact C.normalize h hx

theorem initial : Claim.initial := by
  intro A _ C k h0 h x hx
  exact C.first h0 h hx

theorem shifts : Claim.shifts := by
  exact complementary

theorem gap : Claim.gap := by
  exact cylinder

end TruthMines.Results.AbsoluteFormLifting

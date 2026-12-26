module

public import TruthMines.Results.StationaryPrehorizonClosure.Statement
import TruthMines.Results.StationaryPrehorizonClosure.Limit

namespace TruthMines.Results.StationaryPrehorizonClosure

/-- Local stationary Killing prehorizons form a relatively closed set in
a smooth four-dimensional vacuum chart transverse to the null normal. -/
public theorem local_prehorizon_closed : Claim.local_prehorizon_closed := by
  intro g U hv ht p hp hc hlim
  exact (Stationary.mk hv ht).closed_prehorizon hp hc hlim

end TruthMines.Results.StationaryPrehorizonClosure

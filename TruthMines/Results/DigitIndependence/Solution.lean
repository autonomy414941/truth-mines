module

public import TruthMines.Results.DigitIndependence.Statement
import TruthMines.Results.DigitIndependence.Main

/-!
# Solution: Algebraic independence of low-complexity numbers in independent bases
-/

noncomputable section

namespace TruthMines.Results.DigitIndependence

open TruthMines.DigitIndependence

public theorem one_exception : Claim.one_exception :=
  fun hK ha hi hx j hj hn hw => TruthMines.DigitIndependence.one_exception hK ha hi hx j hj hn hw

public theorem over_other_bases : Claim.over_other_bases :=
  fun hK ha hi hx hn hw => TruthMines.DigitIndependence.over_other_bases hK ha hi hx hn hw

public theorem over_periods : Claim.over_periods :=
  fun ha hi hx hn hw => TruthMines.DigitIndependence.over_periods ha hi hx hn hw

public theorem over_e_values : Claim.over_e_values :=
  fun ha hi hx hn hw => TruthMines.DigitIndependence.over_e_values ha hi hx hn hw

end TruthMines.Results.DigitIndependence

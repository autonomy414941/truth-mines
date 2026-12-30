module

public import TruthMines.Results.ContinuedFractions.Statement
import TruthMines.Results.ContinuedFractions.Main
import TruthMines.Results.ContinuedFractions.Disjoint

/-!
# Solution: Superlinear complexity and linear disjointness for continued fractions
-/

noncomputable section

namespace TruthMines.Results.ContinuedFractions

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.ContinuedFractions

public theorem complexity_growth : Claim.complexity_growth :=
  fun hK hd hn ha => TruthMines.ContinuedFractions.complexity_growth hK hd hn ha

public theorem curve_complexity : Claim.curve_complexity :=
  fun hd hn ha => TruthMines.ContinuedFractions.curve_complexity hd hn ha

public theorem e_complexity : Claim.e_complexity :=
  fun hd hn ha => TruthMines.ContinuedFractions.e_complexity hd hn ha

public theorem transcendental : Claim.transcendental :=
  fun hK hd hn hc => TruthMines.ContinuedFractions.transcendental hK hd hn hc

public theorem automatic : Claim.automatic :=
  fun hq hd ha hn => TruthMines.ContinuedFractions.automatic hq hd ha hn

public theorem disjoint : Claim.disjoint :=
  fun hK => TruthMines.ContinuedFractions.disjoint hK

public theorem curve_disjoint : Claim.curve_disjoint :=
  TruthMines.ContinuedFractions.curve_disjoint

public theorem e_disjoint : Claim.e_disjoint :=
  TruthMines.ContinuedFractions.e_disjoint

public theorem algebraic_of_not_growth : Claim.algebraic_of_not_growth :=
  TruthMines.ContinuedFractions.algebraic_of_not_growth

end TruthMines.Results.ContinuedFractions

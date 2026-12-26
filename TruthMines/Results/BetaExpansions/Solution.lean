module

public import TruthMines.Results.BetaExpansions.Statement
import TruthMines.Results.BetaExpansions.Main

/-!
# Solution: Block complexity in real algebraic bases
-/

noncomputable section

namespace TruthMines.Results.BetaExpansions

open TruthMines.BetaExpansions

public theorem greedy_growth : Claim.greedy_growth :=
  fun ha hβ hx hz hp => TruthMines.BetaExpansions.greedy_growth ha hβ hx hz hp

public theorem algebraic_growth : Claim.algebraic_growth :=
  fun ha hβ hx hz hp => TruthMines.BetaExpansions.algebraic_growth ha hβ hx hz hp

public theorem automatic_transcendence : Claim.automatic_transcendence :=
  fun ha hβ hx hq h hp => TruthMines.BetaExpansions.automatic_transcendence ha hβ hx hq h hp

public theorem unity_growth : Claim.unity_growth :=
  fun ha hβ hp => TruthMines.BetaExpansions.unity_growth ha hβ hp

public theorem automatic_unity : Claim.automatic_unity :=
  fun hβ hq h hp => TruthMines.BetaExpansions.automatic_unity hβ hq h hp

public theorem nonintegral_growth : Claim.nonintegral_growth :=
  fun ha hβ hi hx hx' => TruthMines.BetaExpansions.nonintegral_growth ha hβ hi hx hx'

public theorem rational_unity_growth : Claim.rational_unity_growth :=
  fun b hb hd => TruthMines.BetaExpansions.rational_unity_growth b hb hd

end TruthMines.Results.BetaExpansions

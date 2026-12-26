module

public import TruthMines.Results.VanDerWaerden17.Statement
import TruthMines.Results.VanDerWaerden17.Blocks

/-!
# Solutions for van der Waerden numbers of length 17
-/

namespace TruthMines.Results.VanDerWaerden17

open TruthMines.Core.Combinatorics.VanDerWaerden

public theorem cubic_inflation : Claim.cubic_inflation :=
  fun {r _} hr base =>
    cubic_block.inflate base ((r + 2) / 3) (by decide) (by omega) (by omega) (by omega)

public theorem cubic_recurrence : Claim.cubic_recurrence := by
  intro r hr
  let s := 2 * r / 3
  have hs : 0 < s := by unfold s; omega
  have pos : 0 < W s :=
    lt_W_iff.mpr ⟨fun _ => ⟨0, hs⟩, fun _ _ _ he => by omega⟩
  exact lt_W_iff.mpr (cubic_inflation (by omega)
    (lt_W_iff.mp (show W s - 1 < W s by omega)))

public theorem three_colours : Claim.three_colours :=
  lt_W_iff.mpr (cubic_inflation (r := 3) (by decide) binary_interval)

public theorem four_colours : Claim.four_colours :=
  quartic_block.mul_lt_W (by decide) three_colours

public theorem five_colours : Claim.five_colours :=
  quintic_block.mul_lt_W (by decide) four_colours

public theorem six_colours : Claim.six_colours :=
  lt_W_iff.mpr (cubic_inflation (r := 6) (by decide) (lt_W_iff.mp four_colours))

end TruthMines.Results.VanDerWaerden17

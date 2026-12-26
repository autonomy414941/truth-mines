module

public import TruthMines.Results.Sandglass.Statement
import TruthMines.Results.Sandglass.Bound

/-!
# An upper bound for recovering pairs

On every finite ground set the product of the sizes of two recovering
families is at most 2.209 raised to the size of the ground set.
The integer version has no rounding or asymptotic loss.
-/

noncomputable section

namespace TruthMines.Results.Sandglass

open Finset Real TruthMines.Sandglass

public theorem recovering_pair_bound : Claim.recovering_pair_bound := by
  intro I _ A B h
  exact h.of_scaled (by norm_num) (fun hs ↦ hs.log_bound)

/-- The same bound cleared of denominators, on the standard n-element set. -/
public theorem recovering_pair_bound_nat : Claim.recovering_pair_bound_nat := by
  intro n A B h
  have hh := recovering_pair_bound h
  rw [Fintype.card_fin,show (2.209 : ℝ) = 2209 / 1000 by norm_num,div_pow,
    le_div_iff₀ (by positivity)] at hh
  exact_mod_cast hh

end TruthMines.Results.Sandglass

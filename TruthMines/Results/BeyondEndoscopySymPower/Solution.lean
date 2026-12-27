/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.Statement
import TruthMines.Results.BeyondEndoscopySymPower.PoleAssembly
import TruthMines.Results.BeyondEndoscopySymPower.ResidueFiniteBounds

namespace TruthMines.Results.BeyondEndoscopySymPower

/-- The exact pole-cancellation dichotomy for the unit-split zero-frequency
geometric partial sum, with no assumptions on the degree or weight beyond
the bounds in the statement. -/
public theorem symPower_beyondEndoscopy_pole_dichotomy :
    Claim.symPower_beyondEndoscopy_pole_dichotomy :=
  unitPoleDichotomy_of_square_residue_neg unit_square_residue_neg

end TruthMines.Results.BeyondEndoscopySymPower

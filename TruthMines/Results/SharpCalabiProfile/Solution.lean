/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpCalabiProfile.Statement
import TruthMines.Results.SharpCalabiProfile.Bound
import TruthMines.Results.SharpCalabiProfile.Sharpness

namespace TruthMines.Results.SharpCalabiProfile

public theorem sharp_calabi_profile : Claim.sharp_calabi_profile := by
  intro r a b hr ha hab hb
  let w : Window := ⟨r, a, b, hr, ha, hab, hb⟩
  exact ⟨fun _ hK => w.upper hK, fun _ hc => w.sharp hc⟩

end TruthMines.Results.SharpCalabiProfile

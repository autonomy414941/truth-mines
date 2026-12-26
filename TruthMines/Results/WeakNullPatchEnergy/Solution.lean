module

public import TruthMines.Results.WeakNullPatchEnergy.Statement
import TruthMines.Results.WeakNullPatchEnergy.Tidal
import TruthMines.Results.WeakNullPatchEnergy.ContinuousPulse

namespace TruthMines.Results.WeakNullPatchEnergy

open Concentration

public theorem weak_null_patch_energy : Claim.weak_null_patch_energy :=
  ⟨fun g Y hg h => necessary_conditions g Y hg
    (h.elim (Chart.finiteConnection_of_metric hg.1) id),
    pulse, chart, Concentration.admissible, first_power,
    fun _ _ => ⟨rfl,rfl⟩, finite_rays, infinite_patch⟩

end TruthMines.Results.WeakNullPatchEnergy

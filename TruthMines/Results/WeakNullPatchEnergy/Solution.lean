module

public import TruthMines.Results.WeakNullPatchEnergy.Statement
import TruthMines.Results.WeakNullPatchEnergy.Tidal
import TruthMines.Results.WeakNullPatchEnergy.FirstPower

namespace TruthMines.Results.WeakNullPatchEnergy

open Concentration

public theorem weak_null_patch_energy : Claim.weak_null_patch_energy :=
  ⟨necessary_conditions, pulse, chart, Concentration.admissible, integrable_connection,
    fun _ _ => ⟨rfl,rfl⟩, finite_rays, infinite_patch⟩

end TruthMines.Results.WeakNullPatchEnergy

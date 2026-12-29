module

public import TruthMines.Results.VacuumTrappedSurfaces.Statement
import TruthMines.Results.VacuumTrappedSurfaces.Main

/-!
# Proofs for Trapped 2-Spheres in Smooth 3D Einstein Vacuum Initial Data
-/

set_option autoImplicit false

namespace TruthMines.Results.VacuumTrappedSurfaces

public theorem exists_smooth_vacuum_trapped_surface_small_H32_H12 :
    Claim.exists_smooth_vacuum_trapped_surface_small_H32_H12 :=
  @TruthMines.VacuumTrappedSurfaces.exists_smooth_vacuum_trapped_surface_small_H32_H12

public theorem exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12 :
    Claim.exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12 :=
  @TruthMines.VacuumTrappedSurfaces.exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12

end TruthMines.Results.VacuumTrappedSurfaces

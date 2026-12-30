module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement
import TruthMines.Results.VacuumBlackLensNonexistence.LensTopology
import TruthMines.Results.VacuumBlackLensNonexistence.WitnessReductions

/-!
# Smooth Five-Dimensional Pure-Vacuum Black Lens Non-Existence: Exported Theorems

Exports the verified `Claim.*` theorems for `VacuumBlackLensNonexistence`:
* `weylLensExclusion`: proves `Claim.weylLensExclusion` (`B3` cohomogeneity-one `T²`
  solid-torus gluing and Weyl lens-exclusion bridge).
* `nonvacuousWitnesses`: proves `Claim.nonvacuousWitnesses` (joint non-vacuity of both
  `SmoothVacuumBlackHoleExterior` and the geometrically faithful `WeylReduction` across
  both nondegenerate `κ > 0` Tangherlini and degenerate `κ = 0` extremal Myers–Perry).
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

theorem weylLensExclusion : Claim.weylLensExclusion :=
  weylLensExclusion_proof

theorem nonvacuousWitnesses : Claim.nonvacuousWitnesses :=
  nonvacuousWitnesses_proof

end TruthMines.Results.VacuumBlackLensNonexistence

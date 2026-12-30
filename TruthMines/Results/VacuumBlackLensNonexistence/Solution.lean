module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement
import TruthMines.Results.VacuumBlackLensNonexistence.LensTopology
import TruthMines.Results.VacuumBlackLensNonexistence.Witnesses

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

theorem weylLensExclusion : Claim.weylLensExclusion :=
  weylLensExclusion_proof

theorem nonvacuousWitnesses : Claim.nonvacuousWitnesses :=
  nonvacuousWitnesses_proof

end TruthMines.Results.VacuumBlackLensNonexistence

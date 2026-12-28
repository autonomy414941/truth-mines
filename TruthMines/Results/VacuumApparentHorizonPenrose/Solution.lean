module

public import TruthMines.Results.VacuumApparentHorizonPenrose.Statement
import TruthMines.Results.VacuumApparentHorizonPenrose.Main

/-!
# Proofs for Outermost MOTS Violating the Penrose Inequality in Pure Vacuum
-/

set_option autoImplicit false

namespace TruthMines.Results.VacuumApparentHorizonPenrose

public theorem exists_vacuum_counterexample_with_local_frontier :
    Claim.exists_vacuum_counterexample_with_local_frontier :=
  @TruthMines.VacuumApparentHorizonPenrose.exists_vacuum_counterexample_with_local_frontier

public theorem exists_pure_vacuum_outermost_mots_violating_penrose_inequality :
    Claim.exists_pure_vacuum_outermost_mots_violating_penrose_inequality :=
  @TruthMines.VacuumApparentHorizonPenrose.exists_pure_vacuum_outermost_mots_violating_penrose_inequality

public theorem pure_vacuum_apparent_horizon_penrose_conjecture_false :
    Claim.pure_vacuum_apparent_horizon_penrose_conjecture_false :=
  @TruthMines.VacuumApparentHorizonPenrose.pure_vacuum_apparent_horizon_penrose_conjecture_false

end TruthMines.Results.VacuumApparentHorizonPenrose

module

public import TruthMines.Results.VacuumShrinkingEndContinuation.Statement
import TruthMines.Results.VacuumShrinkingEndContinuation.Main

/-!
# Proof for Shrinking-Cone Vacuum End Continuation
-/

set_option autoImplicit false

namespace TruthMines.Results.VacuumShrinkingEndContinuation

public theorem shrinking_vacuum_end_continuation.{u} :
    Claim.shrinking_vacuum_end_continuation.{u} :=
  @TruthMines.VacuumShrinkingEndContinuation.shrinking_vacuum_end_continuation.{u}

end TruthMines.Results.VacuumShrinkingEndContinuation

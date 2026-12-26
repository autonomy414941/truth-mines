module

public import TruthMines.Results.CaccettaHaggkvistGirth.Statement
import TruthMines.Results.CaccettaHaggkvistGirth.HarmonicFeedbackArcBound
import TruthMines.Results.CaccettaHaggkvistGirth.DirectedTriangleThreshold

/-!
# Proofs for Feedback Arc Sets and Directed Triangle Thresholds
-/

set_option autoImplicit false

namespace TruthMines.Results.CaccettaHaggkvistGirth

/-- Proof of `HarmonicFeedbackArcNonedgeBound`. -/
public theorem harmonicFeedbackArcNonedgeBound_proved :
    Claim.harmonicFeedbackArcNonedgeBound_proved := by
  intro V _ _ D _ h3f
  exact
    ⟨D.exists_acyclic_deleteEdges_2500_mul_card_le_2063_mul_nonedgeCount h3f,
     D.exists_acyclic_deleteEdges_2500_mul_card_lt_2063_mul_nonedgeCount h3f⟩

/-- Proof of `HarmonicMinOutDegreeNonedgeBound`. -/
public theorem harmonicMinOutDegreeNonedgeBound_proved :
    Claim.harmonicMinOutDegreeNonedgeBound_proved := by
  intro V _ _ _ D _ _ h3f hmin
  exact
    D.minOutDegree_mul_succ_bound_2063_div_2500 h3f hmin

end TruthMines.Results.CaccettaHaggkvistGirth

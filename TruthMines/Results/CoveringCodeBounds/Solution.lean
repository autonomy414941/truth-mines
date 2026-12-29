module

public import TruthMines.Results.CoveringCodeBounds.Statement
import TruthMines.Results.CoveringCodeBounds.CompositeSplitRadixRecords
import TruthMines.Results.CoveringCodeBounds.Record15_6_3

set_option autoImplicit false

/-!
# Proofs for Composite `q`-ary Covering Codes `K_q(n, R)`
-/

namespace TruthMines.Results.CoveringCodeBounds

public theorem coveringBound6_6_2_proved : Claim.coveringBound6_6_2_proved :=
  hasCoveringBound_6_6_2

public theorem coveringBound6_7_3_proved : Claim.coveringBound6_7_3_proved :=
  hasCoveringBound_6_7_3

public theorem coveringBound6_8_3_proved : Claim.coveringBound6_8_3_proved :=
  hasCoveringBound_6_8_3

public theorem coveringBound6_9_3_proved : Claim.coveringBound6_9_3_proved :=
  hasCoveringBound_6_9_3

public theorem coveringBound6_10_3_proved : Claim.coveringBound6_10_3_proved :=
  hasCoveringBound_6_10_3

public theorem coveringBound14_7_2_proved : Claim.coveringBound14_7_2_proved :=
  hasCoveringBound_14_7_2

public theorem coveringBound15_6_2_proved : Claim.coveringBound15_6_2_proved :=
  hasCoveringBound_15_6_2

public theorem coveringBound15_6_3_proved : Claim.coveringBound15_6_3_proved :=
  hasCoveringBound_15_6_3

public theorem kernelAnsatz6_7_2BinaryRank5_refuted : Claim.kernelAnsatz6_7_2BinaryRank5_refuted := by
  rintro ⟨πL, hSurj, C, hZeroL, hCov⟩
  exact no_6_7_2_rank5_splitKernel πL hSurj C hZeroL hCov

end TruthMines.Results.CoveringCodeBounds

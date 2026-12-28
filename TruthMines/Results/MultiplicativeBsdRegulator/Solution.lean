module

public import TruthMines.Results.MultiplicativeBsdRegulator.Statement
import TruthMines.Results.MultiplicativeBsdRegulator.NeronTateRegulatorTranscendence

/-!
# Proof Entry Point for `TruthMines.Results.MultiplicativeBsdRegulator`

Exports the `Claim.*` bijection for `TruthMines.Results.MultiplicativeBsdRegulator`.
-/

namespace TruthMines.Results.MultiplicativeBsdRegulator

public theorem transcendental_bsdRegulator_of_multiplicativeReduction :
    Claim.transcendental_bsdRegulator_of_multiplicativeReduction :=
  fun W _ p _ hW_mult _ hr _ hP =>
    transcendental_bsdRegulator_of_multiplicativeReduction_proof W p hW_mult hr hP

public theorem transcendental_neronTateHeight_of_multiplicativeReduction :
    Claim.transcendental_neronTateHeight_of_multiplicativeReduction :=
  fun W _ p _ hW_mult _ hP =>
    transcendental_neronTateHeight_of_multiplicativeReduction_proof W p hW_mult hP

public theorem curve37a1_neronTateHeight_and_bsdRegulator_transcendental :
    Claim.curve37a1_neronTateHeight_and_bsdRegulator_transcendental :=
  curve37a1_neronTateHeight_and_bsdRegulator_transcendental_proof

end TruthMines.Results.MultiplicativeBsdRegulator

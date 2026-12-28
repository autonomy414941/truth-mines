module

public import TruthMines.Results.UniversalBsdRegulatorAndPeriods.Statement
import TruthMines.Results.UniversalBsdRegulatorAndPeriods.UniversalRegulatorAndHeightTranscendence

/-!
# Proof Entry Point for `TruthMines.Results.UniversalBsdRegulatorAndPeriods`

Exports the `Claim.*` bijection for `TruthMines.Results.UniversalBsdRegulatorAndPeriods`.
-/

namespace TruthMines.Results.UniversalBsdRegulatorAndPeriods

public theorem algebraicIndependent_realPeriod_pi_bsdRegulator :
    Claim.algebraicIndependent_realPeriod_pi_bsdRegulator :=
  fun W _ _ hr _ hP => algebraicIndependent_realPeriod_pi_bsdRegulator_proof W hr hP

public theorem transcendental_bsdRegulator :
    Claim.transcendental_bsdRegulator :=
  fun W _ _ hr _ hP => transcendental_bsdRegulator_proof W hr hP

public theorem transcendental_neronTateHeight :
    Claim.transcendental_neronTateHeight :=
  fun W _ _ hP => transcendental_neronTateHeight_proof W hP

public theorem transcendental_realPeriod_mul_bsdRegulator :
    Claim.transcendental_realPeriod_mul_bsdRegulator :=
  fun W _ _ hr _ hP => transcendental_realPeriod_mul_bsdRegulator_proof W hr hP

end TruthMines.Results.UniversalBsdRegulatorAndPeriods

module

public import TruthMines.Results.NumberFieldBsdRegulatorAndPeriods.Statement
import TruthMines.Results.NumberFieldBsdRegulatorAndPeriods.Main

/-!
# Proof Entry Point for `TruthMines.Results.NumberFieldBsdRegulatorAndPeriods`

Exports the `Claim.*` bijection for `TruthMines.Results.NumberFieldBsdRegulatorAndPeriods`.
-/

namespace TruthMines.Results.NumberFieldBsdRegulatorAndPeriods

public theorem algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange.{u} :
    Claim.algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange.{u} :=
  fun W _ p _ hW_mult K _ _ _ C _ hr _ hP =>
    algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange_proof
      W p hW_mult K C hr hP

public theorem algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator.{u} :
    Claim.algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator.{u} :=
  fun W _ p _ hW_mult K _ _ _ _ hr _ hP =>
    algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_proof
      W p hW_mult K hr hP

public theorem transcendental_numberFieldBsdRegulator_of_rat_j_multiplicative.{u} :
    Claim.transcendental_numberFieldBsdRegulator_of_rat_j_multiplicative.{u} :=
  fun E _ j₀ hj p _ hp _ hr _ hP =>
    transcendental_numberFieldBsdRegulator_of_rat_j_multiplicative_proof E j₀ hj p hp hr hP

public theorem transcendental_numberFieldNeronTateHeight_of_rat_j_multiplicative.{u} :
    Claim.transcendental_numberFieldNeronTateHeight_of_rat_j_multiplicative.{u} :=
  fun E _ j₀ hj p _ hp _ hP =>
    transcendental_numberFieldNeronTateHeight_of_rat_j_multiplicative_proof E j₀ hj p hp hP

public theorem cremona37a1_imagQuadratic_rank2_periods_and_regulator_independent :
    Claim.cremona37a1_imagQuadratic_rank2_periods_and_regulator_independent :=
  cremona37a1_imagQuadratic_rank2_periods_and_regulator_independent_proof

end TruthMines.Results.NumberFieldBsdRegulatorAndPeriods

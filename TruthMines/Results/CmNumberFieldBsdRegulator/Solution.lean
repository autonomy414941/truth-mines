module

public import TruthMines.Results.CmNumberFieldBsdRegulator.Statement
import TruthMines.Results.CmNumberFieldBsdRegulator.Main

/-!
# Proof Entry Point for `TruthMines.Results.CmNumberFieldBsdRegulator`

Exports the `Claim.*` bijection for `TruthMines.Results.CmNumberFieldBsdRegulator`.
-/

namespace TruthMines.Results.CmNumberFieldBsdRegulator

public theorem algebraicIndependent_cm_shortIntegral_periods_and_regulator :
    Claim.algebraicIndependent_cm_shortIntegral_periods_and_regulator :=
  fun L _ _ hI_L _ hω₃ isJ0 A B _ hAB _ hr _ hP₀ =>
    algebraicIndependent_cm_shortIntegral_periods_and_regulator_proof
      L hI_L hω₃ isJ0 A B hAB hr hP₀

public theorem algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange.{u} :
    Claim.algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange.{u} :=
  fun W _ hWj K _ _ _ C _ hr _ hP =>
    algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange_proof
      W hWj K C hr hP

public theorem algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm.{u} :
    Claim.algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm.{u} :=
  fun W _ hWj K _ _ _ _ hr _ hP =>
    algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_proof
      W hWj K hr hP

public theorem algebraicIndependent_realPeriod_pi_mordellWeilRegulator_cm.{u} :
    Claim.algebraicIndependent_realPeriod_pi_mordellWeilRegulator_cm.{u} :=
  fun W _ hWj K _ _ _ C hrk =>
    algebraicIndependent_realPeriod_pi_mordellWeilRegulator_cm_proof W hWj K C hrk

public theorem algebraicIndependent_realPeriod_pi_mordellWeilRegulator_baseChange_cm.{u} :
    Claim.algebraicIndependent_realPeriod_pi_mordellWeilRegulator_baseChange_cm.{u} :=
  fun W _ hWj K _ _ _ hrk =>
    algebraicIndependent_realPeriod_pi_mordellWeilRegulator_baseChange_cm_proof W hWj K hrk

public theorem transcendental_numberFieldBsdRegulator_of_j_zero_or_1728.{u} :
    Claim.transcendental_numberFieldBsdRegulator_of_j_zero_or_1728.{u} :=
  fun E _ hj _ hr _ hP =>
    transcendental_numberFieldBsdRegulator_of_j_zero_or_1728_proof E hj hr hP

public theorem transcendental_mordellWeilRegulator_of_j_zero_or_1728.{u} :
    Claim.transcendental_mordellWeilRegulator_of_j_zero_or_1728.{u} :=
  fun E _ hj hrk =>
    transcendental_mordellWeilRegulator_of_j_zero_or_1728_proof E hj hrk

public theorem transcendental_numberFieldNeronTateHeight_of_j_zero_or_1728.{u} :
    Claim.transcendental_numberFieldNeronTateHeight_of_j_zero_or_1728.{u} :=
  fun E _ hj _ hP =>
    transcendental_numberFieldNeronTateHeight_of_j_zero_or_1728_proof E hj hP

public theorem curve1728Neg2_gaussQI_periods_and_regulator_independent :
    Claim.curve1728Neg2_gaussQI_periods_and_regulator_independent :=
  curve1728Neg2_gaussQI_periods_and_regulator_independent_proof

public theorem cubicSexticTwist_height_and_regulator_transcendental :
    Claim.cubicSexticTwist_height_and_regulator_transcendental :=
  cubicSexticTwist_height_and_regulator_transcendental_proof

end TruthMines.Results.CmNumberFieldBsdRegulator

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement
import TruthMines.Results.KerrDeSitterUniqueness.NativeActualColdAreaEndgame
import TruthMines.Results.KerrDeSitterUniqueness.B1GlobalEndgame
import Mathlib.Tactic

open Set
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness

public theorem stationaryAxisymmetricTwoHorizonKerrDeSitterUniqueness :
    Claim.stationaryAxisymmetricTwoHorizonKerrDeSitterUniqueness := by
  apply complete_classification_of_model_existence
  intro S
  obtain ⟨T⟩:=globalTwist_exists S
  apply model_of_actual_limit_family_cold_area S T
  intro K hFamily
  have ha:0<smallerArea S:=lt_min (horizonArea_pos S 0) (horizonArea_pos S Real.pi)
  exact actualTranslatedCylinderLimitFamily_cold_area K (δ₀:=Real.pi/4)
    (by positivity) (by linarith [Real.pi_pos]) (η:=1) (by norm_num)
    (by linarith [Real.pi_gt_three]) ha hFamily

end TruthMines.Results.KerrDeSitterUniqueness

import TruthMines.RadoBoundedness.FourteenLower.Replay
import TruthMines.RadoBoundedness.MainBound

/-!
# Four colours force a positive solution to x + 14y = 2z

The LRAT refutation gives a finite augmented witness. Colour focusing then
gives a monochromatic solution with every coordinate positive.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem noFourteenModel : FourteenLower.Model → False :=
  replay_fourteen "../../../experiments/rado-three-variable-lower/one-fourteen-two/four-colour-refutation.lrat"

theorem not_rado_one_fourteen_neg_two : ¬ RadoCondition (![1, 14, -2] : Fin 3 → ℤ) := by
  unfold RadoCondition
  decide +kernel

/-- Every four-colouring of the positive integers has a monochromatic positive
solution to this non-Rado equation. -/
theorem minColours_one_fourteen_neg_two_ge_five : 5 ≤ minColours ![1, 14, -2] := by
  exact PositiveTransfer.lt_minColours_of_augmented (a := 1) (b := 14) (c := 2)
    (by decide) (by decide) (by decide) (FourteenLower.augmented_of_no_model noFourteenModel)
    (avoidsColoring_twelve _ not_rado_one_fourteen_neg_two)

end TruthMines.RadoBoundedness

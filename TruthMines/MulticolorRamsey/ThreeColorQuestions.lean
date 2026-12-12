import TruthMines.Frontier
import TruthMines.MulticolorRamsey.ThreeColorSixCliques

/-!
# Three-color Ramsey bounds under the existing frontier hypotheses

The individual proofs also work under the smaller `ThreeColorCliqueHypotheses`.
-/

set_option autoImplicit false

namespace TruthMines.MulticolorRamsey

@[open_question, search_keys "multicolor Ramsey" "R(4,5,5)" "1197" "Mouhib" "Dauth"]
def FourFiveFiveMixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![4, 5, 5] 1197

theorem fourFiveFiveMixedBound_proved : FourFiveFiveMixedBound :=
  fun h => ramsey_four_five_five_mixed h.threeColorInputs

@[open_question, search_keys "multicolor Ramsey" "R(3,6,6)" "1314" "Mouhib" "Dauth"]
def ThreeSixSixMixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 6, 6] 1314

theorem threeSixSixMixedBound_proved : ThreeSixSixMixedBound :=
  fun h => ramsey_three_six_six_mixed h.threeColorInputs

@[open_question, search_keys "multicolor Ramsey" "R(5,5,5)" "3590" "Ramsey Atlas"]
def DiagonalFiveCliqueMixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![5, 5, 5] 3590

theorem diagonalFiveCliqueMixedBound_proved : DiagonalFiveCliqueMixedBound :=
  fun h => ramsey_five_five_five_mixed h.threeColorInputs

@[open_question, search_keys "multicolor Ramsey" "R(6,6,6)" "70885" "Ramsey Atlas"]
def DiagonalSixCliqueMixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![6, 6, 6] 70885

theorem diagonalSixCliqueMixedBound_proved : DiagonalSixCliqueMixedBound :=
  fun h => ramsey_six_six_six_mixed h.threeColorInputs

end TruthMines.MulticolorRamsey

import TruthMines.MulticolorRamsey.ThreeColorSixCliques

/-!
# Three-color Ramsey bounds under the existing frontier hypotheses

The individual proofs also work under the smaller `ThreeColorCliqueHypotheses`.
-/

set_option autoImplicit false

namespace TruthMines.MulticolorRamsey

def Ramsey4_5_5MixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![4, 5, 5] 1197

theorem ramsey4_5_5MixedBound_proved : Ramsey4_5_5MixedBound :=
  fun h => ramsey_4_5_5_mixed h.threeColorInputs

def Ramsey3_6_6MixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 6, 6] 1314

theorem ramsey3_6_6MixedBound_proved : Ramsey3_6_6MixedBound :=
  fun h => ramsey_3_6_6_mixed h.threeColorInputs

def DiagonalFiveCliqueMixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![5, 5, 5] 3590

theorem diagonalFiveCliqueMixedBound_proved : DiagonalFiveCliqueMixedBound :=
  fun h => ramsey_5_5_5_mixed h.threeColorInputs

def DiagonalSixCliqueMixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![6, 6, 6] 70885

theorem diagonalSixCliqueMixedBound_proved : DiagonalSixCliqueMixedBound :=
  fun h => ramsey_6_6_6_mixed h.threeColorInputs

end TruthMines.MulticolorRamsey

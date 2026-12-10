import TruthMines.Frontier
import TruthMines.MulticolorRamsey.FrontierThreeColor
import TruthMines.MulticolorRamsey.FrontierFourColorSixClique
import TruthMines.MulticolorRamsey.SurveyFourColorFiveClique
import TruthMines.MulticolorRamsey.SurveyFourColorSixClique

/-!
# Named Questions and Frontier for Multicolor Classical Ramsey Upper Bounds

The registered implications name their Ramsey hypotheses. The two open propositions ask for the next smaller orders.
-/

set_option autoImplicit false

namespace TruthMines.MulticolorRamsey

/-! ## Settled questions -/

/-- `R(3, 3, 4, 4) ≤ 429` follows from `R(3, 3, 4) ≤ 30`. -/
@[open_question, search_keys "multicolor Ramsey" "R(3,3,4,4)" "429" "Small Ramsey Numbers" "Radziszowski DS1" "star weights"]
def FourColorTwoTrianglesTwoFoursUpperBound : Prop :=
  RamseyUpperBound ![3, 3, 4] 30 → RamseyUpperBound ![3, 3, 4, 4] 429

theorem fourColorTwoTrianglesTwoFoursUpperBound_proved : FourColorTwoTrianglesTwoFoursUpperBound :=
  ramsey_two_triangles_two_four_cliques

/-- `R(4, 4, 4, 4) ≤ 6053` under the survey hypotheses. -/
@[open_question, search_keys "multicolor Ramsey" "R(4,4,4,4)" "6053" "R(3,4,4,4)" "1514" "Radziszowski DS1"]
def SurveyFourColorDiagonalFourCliquesBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![4, 4, 4, 4] 6053

theorem surveyFourColorDiagonalFourCliquesBound_proved :
    SurveyFourColorDiagonalFourCliquesBound :=
  ramsey_four_four_cliques_survey

/-- `R(3, 3, 3, 4, 4) ≤ 3083` under the survey hypotheses. -/
@[open_question, search_keys "multicolor Ramsey" "R(3,3,3,4,4)" "3083" "five-color Ramsey" "Radziszowski DS1"]
def SurveyFiveColorThreeTrianglesTwoFoursBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 3, 3, 4, 4] 3083

theorem surveyFiveColorThreeTrianglesTwoFoursBound_proved :
    SurveyFiveColorThreeTrianglesTwoFoursBound :=
  ramsey_three_triangles_two_four_cliques_survey

/-- `R(4, 5, 5) ≤ 1321` under the survey hypotheses. -/
@[open_question, search_keys "multicolor Ramsey" "R(4,5,5)" "1321" "R(3,5,5)" "R(4,4,5)" "Radziszowski DS1"]
def SurveyThreeColorFourFiveFiveBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![4, 5, 5] 1321

theorem surveyThreeColorFourFiveFiveBound_proved :
    SurveyThreeColorFourFiveFiveBound :=
  ramsey_four_clique_two_five_cliques_survey

/-- `R(3, 6, 6) ≤ 1456` under the survey hypotheses. -/
@[open_question, search_keys "multicolor Ramsey" "R(3,6,6)" "1456" "R(3,4,6)" "R(3,5,6)" "Radziszowski DS1"]
def SurveyThreeColorThreeSixSixBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 6, 6] 1456

theorem surveyThreeColorThreeSixSixBound_proved :
    SurveyThreeColorThreeSixSixBound :=
  ramsey_triangle_two_six_cliques_survey

/-- `R(3, 3, 4, 6) ≤ 2131` under the survey hypotheses. -/
@[open_question, search_keys "multicolor Ramsey" "R(3,3,4,6)" "2131" "R(3,3,3,6)" "564" "Radziszowski DS1"]
def SurveyFourColorTwoTrianglesFourSixBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 3, 4, 6] 2131

theorem surveyFourColorTwoTrianglesFourSixBound_proved :
    SurveyFourColorTwoTrianglesFourSixBound :=
  ramsey_two_triangles_four_clique_six_clique_survey

/-- `R(3, 4, 4, 5) ≤ 4105` under the survey hypotheses. -/
@[open_question, search_keys "multicolor Ramsey" "R(3,4,4,5)" "4105" "R(3,3,4,5)" "1053" "Radziszowski DS1"]
def SurveyFourColorTriangleTwoFoursFiveBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 4, 4, 5] 4105

theorem surveyFourColorTriangleTwoFoursFiveBound_proved :
    SurveyFourColorTriangleTwoFoursFiveBound :=
  ramsey_triangle_two_four_cliques_five_clique_survey

/-- `R(4, 5, 5) ≤ 1201` under the frontier hypotheses. -/
@[open_question, search_keys "multicolor Ramsey" "R(4,5,5)" "1201" "Dauth" "Mouhib" "flag algebras"]
def FrontierThreeColorFourFiveFiveBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![4, 5, 5] 1201

theorem frontierThreeColorFourFiveFiveBound_proved :
    FrontierThreeColorFourFiveFiveBound :=
  ramsey_four_clique_two_five_cliques_frontier

/-- `R(3, 6, 6) ≤ 1330` under the frontier hypotheses. -/
@[open_question, search_keys "multicolor Ramsey" "R(3,6,6)" "1330" "Dauth" "Mouhib" "flag algebras"]
def FrontierThreeColorThreeSixSixBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 6, 6] 1330

theorem frontierThreeColorThreeSixSixBound_proved :
    FrontierThreeColorThreeSixSixBound :=
  ramsey_triangle_two_six_cliques_frontier

/-- `R(3, 4, 4, 5) ≤ 3979` under the frontier hypotheses. -/
@[open_question, search_keys "multicolor Ramsey" "R(3,4,4,5)" "3979" "R(3,3,4,5)" "1014" "Mouhib"]
def FrontierFourColorTriangleTwoFoursFiveBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 4, 4, 5] 3979

theorem frontierFourColorTriangleTwoFoursFiveBound_proved :
    FrontierFourColorTriangleTwoFoursFiveBound :=
  ramsey_triangle_two_four_cliques_five_clique_frontier

/-- `R(3, 3, 4, 6) ≤ 2037` under the frontier hypotheses. -/
@[open_question, search_keys "multicolor Ramsey" "R(3,3,4,6)" "2037" "R(3,3,3,6)" "557" "Mouhib"]
def FrontierFourColorTwoTrianglesFourSixBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 3, 4, 6] 2037

theorem frontierFourColorTwoTrianglesFourSixBound_proved :
    FrontierFourColorTwoTrianglesFourSixBound :=
  ramsey_two_triangles_four_clique_six_clique_frontier

/-- Five-color consequence of the three-color bound 30 and the four-color bound 60. -/
@[open_question, search_keys "multicolor Ramsey" "R(3,3,3,4,4)" "3047" "Tatarevic"]
def FiveColorThreeTrianglesTwoFoursBound : Prop :=
  RamseyUpperBound ![3, 3, 4] 30 → RamseyUpperBound ![3, 3, 3, 3] 60 →
    RamseyUpperBound ![3, 3, 3, 4, 4] 3047

theorem fiveColorThreeTrianglesTwoFoursBound_proved : FiveColorThreeTrianglesTwoFoursBound :=
  ramsey_three_triangles_two_four_cliques_of_thirty_sixty

/-! ## Open thresholds -/

/-- **Next Four-Color Threshold (`R(3, 3, 4, 4) ≤ 428`)**:
Does every symmetric `4`-coloring of `K_{428}` contain a monochromatic `K_3` in one of the first
two colors or a monochromatic `K_4` in one of the last two colors? -/
@[open_question, search_keys "multicolor Ramsey" "R(3,3,4,4)" "428" "Small Ramsey Numbers" "Radziszowski DS1"]
def FourColorTwoTrianglesTwoFoursNextThreshold : Prop :=
  RamseyUpperBound ![3, 3, 4, 4] 428

/-- **Four-Color Diagonal Triangle Next Threshold (`R(3, 3, 3, 3) ≤ 59`)**:
Can the upper bound `R(3, 3, 3, 3) ≤ 60` (Tatarević 2026) be improved to `59`, narrowing the gap
toward Chung's lower bound `51 ≤ R(3, 3, 3, 3)`? -/
@[open_question, search_keys "multicolor Ramsey" "R(3,3,3,3)" "R_4(3)" "59" "60" "Tatarevic" "Radziszowski DS1"]
def FourColorDiagonalTrianglesBelowSixty : Prop :=
  RamseyUpperBound ![3, 3, 3, 3] 59

end TruthMines.MulticolorRamsey

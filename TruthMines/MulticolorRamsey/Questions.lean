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
def FourColorTwoTrianglesTwoFoursUpperBound : Prop :=
  RamseyUpperBound ![3, 3, 4] 30 → RamseyUpperBound ![3, 3, 4, 4] 429

theorem fourColorTwoTrianglesTwoFoursUpperBound_proved : FourColorTwoTrianglesTwoFoursUpperBound :=
  ramsey_two_triangles_two_four_cliques

/-- `R(4, 4, 4, 4) ≤ 6053` under the survey hypotheses. -/
def SurveyFourColorDiagonalFourCliquesBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![4, 4, 4, 4] 6053

theorem surveyFourColorDiagonalFourCliquesBound_proved :
    SurveyFourColorDiagonalFourCliquesBound :=
  ramsey_four_four_cliques_survey

/-- `R(3, 3, 3, 4, 4) ≤ 3083` under the survey hypotheses. -/
def SurveyFiveColorThreeTrianglesTwoFoursBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 3, 3, 4, 4] 3083

theorem surveyFiveColorThreeTrianglesTwoFoursBound_proved :
    SurveyFiveColorThreeTrianglesTwoFoursBound :=
  ramsey_three_triangles_two_four_cliques_survey

/-- `R(4, 5, 5) ≤ 1321` under the survey hypotheses. -/
def SurveyThreeColorFourFiveFiveBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![4, 5, 5] 1321

theorem surveyThreeColor4_5_5Bound_proved :
    SurveyThreeColorFourFiveFiveBound :=
  ramsey_four_clique_two_five_cliques_survey

/-- `R(3, 6, 6) ≤ 1456` under the survey hypotheses. -/
def SurveyThreeColorThreeSixSixBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 6, 6] 1456

theorem surveyThreeColor3_6_6Bound_proved :
    SurveyThreeColorThreeSixSixBound :=
  ramsey_triangle_two_six_cliques_survey

/-- `R(3, 3, 4, 6) ≤ 2131` under the survey hypotheses. -/
def SurveyFourColorTwoTrianglesFourSixBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 3, 4, 6] 2131

theorem surveyFourColorTwoTriangles4_6Bound_proved :
    SurveyFourColorTwoTrianglesFourSixBound :=
  ramsey_two_triangles_four_clique_six_clique_survey

/-- `R(3, 4, 4, 5) ≤ 4105` under the survey hypotheses. -/
def SurveyFourColorTriangleTwoFoursFiveBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 4, 4, 5] 4105

theorem surveyFourColorTriangleTwoFoursFiveBound_proved :
    SurveyFourColorTriangleTwoFoursFiveBound :=
  ramsey_triangle_two_four_cliques_five_clique_survey

/-- `R(4, 5, 5) ≤ 1201` under the frontier hypotheses. -/
def FrontierThreeColorFourFiveFiveBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![4, 5, 5] 1201

theorem frontierThreeColor4_5_5Bound_proved :
    FrontierThreeColorFourFiveFiveBound :=
  ramsey_four_clique_two_five_cliques_frontier

/-- `R(3, 6, 6) ≤ 1330` under the frontier hypotheses. -/
def FrontierThreeColorThreeSixSixBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 6, 6] 1330

theorem frontierThreeColor3_6_6Bound_proved :
    FrontierThreeColorThreeSixSixBound :=
  ramsey_triangle_two_six_cliques_frontier

/-- `R(3, 4, 4, 5) ≤ 3979` under the frontier hypotheses. -/
def FrontierFourColorTriangleTwoFoursFiveBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 4, 4, 5] 3979

theorem frontierFourColorTriangleTwoFoursFiveBound_proved :
    FrontierFourColorTriangleTwoFoursFiveBound :=
  ramsey_triangle_two_four_cliques_five_clique_frontier

/-- `R(3, 3, 4, 6) ≤ 2037` under the frontier hypotheses. -/
def FrontierFourColorTwoTrianglesFourSixBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 3, 4, 6] 2037

theorem frontierFourColorTwoTriangles4_6Bound_proved :
    FrontierFourColorTwoTrianglesFourSixBound :=
  ramsey_two_triangles_four_clique_six_clique_frontier

/-- Five-color consequence of the three-color bound 30 and the four-color bound 60. -/
def FiveColorThreeTrianglesTwoFoursBound : Prop :=
  RamseyUpperBound ![3, 3, 4] 30 → RamseyUpperBound ![3, 3, 3, 3] 60 →
    RamseyUpperBound ![3, 3, 3, 4, 4] 3047

theorem fiveColorThreeTrianglesTwoFoursBound_proved : FiveColorThreeTrianglesTwoFoursBound :=
  ramsey_three_triangles_two_four_cliques_of_30_60

/-! ## Open thresholds -/

/-- **Next Four-Color Threshold (`R(3, 3, 4, 4) ≤ 428`)**:
Does every symmetric `4`-coloring of `K_{428}` contain a monochromatic `K_3` in one of the first
two colors or a monochromatic `K_4` in one of the last two colors? -/
def FourColorTwoTrianglesTwoFoursNextThreshold : Prop :=
  RamseyUpperBound ![3, 3, 4, 4] 428

/-- **Four-Color Diagonal Triangle Next Threshold (`R(3, 3, 3, 3) ≤ 59`)**:
Can the upper bound `R(3, 3, 3, 3) ≤ 60` (Tatarević 2026) be improved to `59`, narrowing the gap
toward Chung's lower bound `51 ≤ R(3, 3, 3, 3)`? -/
def FourColorDiagonalTrianglesBelowSixty : Prop :=
  RamseyUpperBound ![3, 3, 3, 3] 59

end TruthMines.MulticolorRamsey

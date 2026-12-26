module

public import TruthMines.Results.MulticolorRamsey.Statement
import TruthMines.Results.MulticolorRamsey.FrontierThreeColor
import TruthMines.Results.MulticolorRamsey.FrontierFourColorSixClique
import TruthMines.Results.MulticolorRamsey.SurveyFourColorFiveClique
import TruthMines.Results.MulticolorRamsey.SurveyFourColorSixClique
import TruthMines.Results.MulticolorRamsey.ThreeColorSixCliques

/-!
# Proofs for Multicolor Classical Ramsey Upper Bounds
-/

set_option autoImplicit false

namespace TruthMines.Results.MulticolorRamsey

public theorem fourColorTwoTrianglesTwoFoursUpperBound_proved :
    Claim.fourColorTwoTrianglesTwoFoursUpperBound_proved :=
  ramsey_two_triangles_two_four_cliques

public theorem surveyFourColorDiagonalFourCliquesBound_proved :
    Claim.surveyFourColorDiagonalFourCliquesBound_proved :=
  ramsey_four_four_cliques_survey

public theorem surveyFiveColorThreeTrianglesTwoFoursBound_proved :
    Claim.surveyFiveColorThreeTrianglesTwoFoursBound_proved :=
  ramsey_three_triangles_two_four_cliques_survey

public theorem surveyThreeColor4_5_5Bound_proved :
    Claim.surveyThreeColor4_5_5Bound_proved :=
  ramsey_four_clique_two_five_cliques_survey

public theorem surveyThreeColor3_6_6Bound_proved :
    Claim.surveyThreeColor3_6_6Bound_proved :=
  ramsey_triangle_two_six_cliques_survey

public theorem surveyFourColorTwoTriangles4_6Bound_proved :
    Claim.surveyFourColorTwoTriangles4_6Bound_proved :=
  ramsey_two_triangles_four_clique_six_clique_survey

public theorem surveyFourColorTriangleTwoFoursFiveBound_proved :
    Claim.surveyFourColorTriangleTwoFoursFiveBound_proved :=
  ramsey_triangle_two_four_cliques_five_clique_survey

public theorem frontierThreeColor4_5_5Bound_proved :
    Claim.frontierThreeColor4_5_5Bound_proved :=
  ramsey_four_clique_two_five_cliques_frontier

public theorem frontierThreeColor3_6_6Bound_proved :
    Claim.frontierThreeColor3_6_6Bound_proved :=
  ramsey_triangle_two_six_cliques_frontier

public theorem frontierFourColorTriangleTwoFoursFiveBound_proved :
    Claim.frontierFourColorTriangleTwoFoursFiveBound_proved :=
  ramsey_triangle_two_four_cliques_five_clique_frontier

public theorem frontierFourColorTwoTriangles4_6Bound_proved :
    Claim.frontierFourColorTwoTriangles4_6Bound_proved :=
  ramsey_two_triangles_four_clique_six_clique_frontier

public theorem fiveColorThreeTrianglesTwoFoursBound_proved :
    Claim.fiveColorThreeTrianglesTwoFoursBound_proved :=
  ramsey_three_triangles_two_four_cliques_of_30_60

public theorem ramsey4_5_5MixedBound_proved :
    Claim.ramsey4_5_5MixedBound_proved :=
  fun h => ramsey_4_5_5_mixed h.threeColorInputs

public theorem ramsey3_6_6MixedBound_proved :
    Claim.ramsey3_6_6MixedBound_proved :=
  fun h => ramsey_3_6_6_mixed h.threeColorInputs

public theorem diagonalFiveCliqueMixedBound_proved :
    Claim.diagonalFiveCliqueMixedBound_proved :=
  fun h => ramsey_5_5_5_mixed h.threeColorInputs

public theorem diagonalSixCliqueMixedBound_proved :
    Claim.diagonalSixCliqueMixedBound_proved :=
  fun h => ramsey_6_6_6_mixed h.threeColorInputs

end TruthMines.Results.MulticolorRamsey

module

public import TruthMines.Results.MultipartiteQuadrilateralRamsey.Statement
import TruthMines.Results.MultipartiteQuadrilateralRamsey.MultipartiteBounds
import TruthMines.Results.MultipartiteQuadrilateralRamsey.QuadrilateralEdgeBounds
import TruthMines.Results.MultipartiteQuadrilateralRamsey.QuadrilateralSecondOrder

set_option autoImplicit false

namespace TruthMines.Results.MultipartiteQuadrilateralRamsey

public theorem universalMultipartiteQuadrilateralClosedFormBound_proved :
    Claim.universalMultipartiteQuadrilateralClosedFormBound_proved :=
  @upper_closedForm_allParts

public theorem primePowerRamseyC4Exact2_proved : Claim.primePowerRamseyC4Exact2_proved :=
  exact_2_primePower

public theorem ramseyC4Exact_5_3_4_proved : Claim.ramseyC4Exact_5_3_4_proved :=
  exact_5_3_4

public theorem ramseyC4Exact_6_3_3_proved : Claim.ramseyC4Exact_6_3_3_proved :=
  exact_6_3_3

public theorem ramseyC4Exact_7_to_10_3_2_proved : Claim.ramseyC4Exact_7_to_10_3_2_proved :=
  @exact_3_2_range

public theorem ramseyC4Exact_8_4_3_proved : Claim.ramseyC4Exact_8_4_3_proved :=
  exact_8_4_3

public theorem ramseyC4Exact_9_4_3_proved : Claim.ramseyC4Exact_9_4_3_proved :=
  exact_9_4_3

public theorem ramseyC4Exact_12_5_3_proved : Claim.ramseyC4Exact_12_5_3_proved :=
  exact_12_5_3

public theorem ramseyC4Upper_5_4_6_proved : Claim.ramseyC4Upper_5_4_6_proved :=
  upper_5_4_6

public theorem ramseyC4Upper_6_4_5_proved : Claim.ramseyC4Upper_6_4_5_proved :=
  upper_6_4_5

public theorem ramseyC4Upper_5_5_9_proved : Claim.ramseyC4Upper_5_5_9_proved :=
  upper_5_5_9

public theorem ramseyC4Upper_6_5_7_proved : Claim.ramseyC4Upper_6_5_7_proved :=
  upper_6_5_7

public theorem ramseyC4PartThresholds_3Colors_proved :
    Claim.ramseyC4PartThresholds_3Colors_proved :=
  ramseyC4PartThresholds_3Colors_aux

public theorem ramseyC4Upper_4_5_12_proved : Claim.ramseyC4Upper_4_5_12_proved :=
  upper_4_5_12_aux

public theorem turan_quadrilateral_45 : Claim.turan_quadrilateral_45 :=
  turan_quadrilateral_45_aux

public theorem turan_quadrilateral_46 : Claim.turan_quadrilateral_46 :=
  turan_quadrilateral_46_aux

public theorem turan_quadrilateral_47 : Claim.turan_quadrilateral_47 :=
  turan_quadrilateral_47_aux

public theorem turan_quadrilateral_48 : Claim.turan_quadrilateral_48 :=
  turan_quadrilateral_48_aux

public theorem turan_quadrilateral_49 : Claim.turan_quadrilateral_49 :=
  turan_quadrilateral_49_aux

public theorem turan_quadrilateral_50 : Claim.turan_quadrilateral_50 :=
  turan_quadrilateral_50_aux

public theorem turan_quadrilateral_126 : Claim.turan_quadrilateral_126 :=
  turan_quadrilateral_126_aux

public theorem turan_quadrilateral_165 : Claim.turan_quadrilateral_165 :=
  turan_quadrilateral_165_aux

public theorem upper_6_9_21 : Claim.upper_6_9_21 :=
  upper_6_9_21_aux

public theorem upper_5_10_33 : Claim.upper_5_10_33 :=
  upper_5_10_33_aux

public theorem secondOrder_near_square : Claim.secondOrder_near_square :=
  @SecondOrder.near_square_aux

public theorem secondOrder_below_square : Claim.secondOrder_below_square :=
  @SecondOrder.below_square_aux

public theorem secondOrder_positive_density : Claim.secondOrder_positive_density :=
  fun N hN => SecondOrder.positive_density_aux N hN

end TruthMines.Results.MultipartiteQuadrilateralRamsey

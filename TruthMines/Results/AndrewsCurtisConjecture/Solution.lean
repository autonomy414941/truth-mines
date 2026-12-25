module

public import TruthMines.Results.AndrewsCurtisConjecture.Statement
import TruthMines.Results.AndrewsCurtisConjecture.SolitarBurnsMacedonskaTower
import TruthMines.Results.AndrewsCurtisConjecture.HybridTowersAndUniversalMillerSchuppOne
import TruthMines.Results.AndrewsCurtisConjecture.LengthFourteenAndBenchmarkCollapses
import TruthMines.Results.AndrewsCurtisConjecture.TwistedBaumslagSolitarAndLength14Census

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.AndrewsCurtisConjecture

public theorem acTrivial_solitarBurnsMacedonska_zero_right : Claim.acTrivial_solitarBurnsMacedonska_zero_right :=
  acTrivial_solitarBurnsMacedonska_zero_right_aux

public theorem acTrivial_solitarBurnsMacedonska_neg_one_right : Claim.acTrivial_solitarBurnsMacedonska_neg_one_right :=
  acTrivial_solitarBurnsMacedonska_neg_one_right_aux

public theorem millerSchuppP1_acEquiv_solitarBurnsMacedonska : Claim.millerSchuppP1_acEquiv_solitarBurnsMacedonska :=
  millerSchuppP1_acEquiv_solitarBurnsMacedonska_aux

public theorem millerSchuppP1_acEquiv_millerSchuppP6 : Claim.millerSchuppP1_acEquiv_millerSchuppP6 :=
  millerSchuppP1_acEquiv_millerSchuppP6_aux

public theorem acEquiv_autF2_solitarBurnsMacedonska_diag : Claim.acEquiv_autF2_solitarBurnsMacedonska_diag :=
  acEquiv_autF2_solitarBurnsMacedonska_diag_aux

public theorem acEquiv_autF2_solitarBurnsMacedonska_antidiag : Claim.acEquiv_autF2_solitarBurnsMacedonska_antidiag :=
  acEquiv_autF2_solitarBurnsMacedonska_antidiag_aux

public theorem acEquiv_autF2_solitarBurnsMacedonska_two : Claim.acEquiv_autF2_solitarBurnsMacedonska_two :=
  acEquiv_autF2_solitarBurnsMacedonska_two_aux

public theorem acEquiv_autF2_millerSchuppP1 : Claim.acEquiv_autF2_millerSchuppP1 :=
  acEquiv_autF2_millerSchuppP1_aux

public theorem acEquiv_autF2_hybridTower : Claim.acEquiv_autF2_hybridTower :=
  acEquiv_autF2_hybridTower_aux

public theorem acEquiv_hybridTower_reflect_left : Claim.acEquiv_hybridTower_reflect_left :=
  acEquiv_hybridTower_reflect_left_aux

public theorem acEquiv_hybridTower_reflect_right : Claim.acEquiv_hybridTower_reflect_right :=
  acEquiv_hybridTower_reflect_right_aux

public theorem millerSchuppGenP2_acEquiv_hybridTower : Claim.millerSchuppGenP2_acEquiv_hybridTower :=
  millerSchuppGenP2_acEquiv_hybridTower_aux

public theorem acEquiv_autF2_millerSchuppGenP2 : Claim.acEquiv_autF2_millerSchuppGenP2 :=
  acEquiv_autF2_millerSchuppGenP2_aux

public theorem millerSchuppGenP2_acEquiv_millerSchuppGenP5 : Claim.millerSchuppGenP2_acEquiv_millerSchuppGenP5 :=
  millerSchuppGenP2_acEquiv_millerSchuppGenP5_aux

public theorem millerSchuppP2_acEquiv_millerSchuppP5 : Claim.millerSchuppP2_acEquiv_millerSchuppP5 :=
  millerSchuppP2_acEquiv_millerSchuppP5_aux

public theorem acEquiv_autF2_millerSchuppP2 : Claim.acEquiv_autF2_millerSchuppP2 :=
  acEquiv_autF2_millerSchuppP2_aux

public theorem acEquiv_autF2_millerSchuppP5 : Claim.acEquiv_autF2_millerSchuppP5 :=
  acEquiv_autF2_millerSchuppP5_aux

public theorem collapse_18_3_to_18_1 : Claim.collapse_18_3_to_18_1 :=
  collapse_18_3_to_18_1_aux

public theorem collapse_20_3_to_20_1 : Claim.collapse_20_3_to_20_1 :=
  collapse_20_3_to_20_1_aux

public theorem collapse_22_4_to_22_1 : Claim.collapse_22_4_to_22_1 :=
  collapse_22_4_to_22_1_aux

public theorem collapse_24_4_to_24_1 : Claim.collapse_24_4_to_24_1 :=
  collapse_24_4_to_24_1_aux

public theorem akbulutKirby_acEquiv_hybridTower_one : Claim.akbulutKirby_acEquiv_hybridTower_one :=
  akbulutKirby_acEquiv_hybridTower_one_aux

public theorem acEquiv_autF2_akbulutKirby : Claim.acEquiv_autF2_akbulutKirby :=
  acEquiv_autF2_akbulutKirby_aux

public theorem acEquiv_akbulutKirby_reflect : Claim.acEquiv_akbulutKirby_reflect :=
  acEquiv_akbulutKirby_reflect_aux

public theorem collapse_15_14_to_15_12 : Claim.collapse_15_14_to_15_12 :=
  collapse_15_14_to_15_12_aux

public theorem collapse_15_12_to_21_34 : Claim.collapse_15_12_to_21_34 :=
  collapse_15_12_to_21_34_aux

public theorem collapse_15_13_to_15_15 : Claim.collapse_15_13_to_15_15 :=
  collapse_15_13_to_15_15_aux

public theorem collapse_21_37_to_15_13 : Claim.collapse_21_37_to_15_13 :=
  collapse_21_37_to_15_13_aux

public theorem collapse_16_6_to_16_10 : Claim.collapse_16_6_to_16_10 :=
  collapse_16_6_to_16_10_aux

public theorem collapse_17_1_to_20_9 : Claim.collapse_17_1_to_20_9 :=
  collapse_17_1_to_20_9_aux

public theorem collapse_17_1_to_20_8 : Claim.collapse_17_1_to_20_8 :=
  collapse_17_1_to_20_8_aux

public theorem collapse_20_9_to_17_35 : Claim.collapse_20_9_to_17_35 :=
  collapse_20_9_to_17_35_aux

public theorem collapse_17_41_to_19_37 : Claim.collapse_17_41_to_19_37 :=
  collapse_17_41_to_19_37_aux

public theorem collapse_19_38_to_17_42 : Claim.collapse_19_38_to_17_42 :=
  collapse_19_38_to_17_42_aux

public theorem collapse_20_12_to_19_38 : Claim.collapse_20_12_to_19_38 :=
  collapse_20_12_to_19_38_aux

public theorem collapse_21_36_to_18_6 : Claim.collapse_21_36_to_18_6 :=
  collapse_21_36_to_18_6_aux

public theorem collapse_18_7_to_21_1 : Claim.collapse_18_7_to_21_1 :=
  collapse_18_7_to_21_1_aux

public theorem collapse_18_7_to_23_24 : Claim.collapse_18_7_to_23_24 :=
  collapse_18_7_to_23_24_aux

public theorem collapse_21_1_to_22_13 : Claim.collapse_21_1_to_22_13 :=
  collapse_21_1_to_22_13_aux

public theorem collapse_22_14_to_21_36 : Claim.collapse_22_14_to_21_36 :=
  collapse_22_14_to_21_36_aux

public theorem collapse_22_13_to_23_21 : Claim.collapse_22_13_to_23_21 :=
  collapse_22_13_to_23_21_aux

public theorem collapse_23_24_to_22_14 : Claim.collapse_23_24_to_22_14 :=
  collapse_23_24_to_22_14_aux

public theorem collapse_19_43_to_23_22 : Claim.collapse_19_43_to_23_22 :=
  collapse_19_43_to_23_22_aux

public theorem collapse_23_23_to_19_48 : Claim.collapse_23_23_to_19_48 :=
  collapse_23_23_to_19_48_aux

public theorem collapse_22_3_to_22_2 : Claim.collapse_22_3_to_22_2 :=
  collapse_22_3_to_22_2_aux

public theorem collapse_24_3_to_24_2 : Claim.collapse_24_3_to_24_2 :=
  collapse_24_3_to_24_2_aux

public theorem collapse_table3_22_3_to_22_2 : Claim.collapse_table3_22_3_to_22_2 :=
  collapse_table3_22_3_to_22_2_aux

public theorem collapse_table3_24_3_to_24_2 : Claim.collapse_table3_24_3_to_24_2 :=
  collapse_table3_24_3_to_24_2_aux

public theorem acEquiv_autF2_solitarBurnsMacedonska_right_two : Claim.acEquiv_autF2_solitarBurnsMacedonska_right_two :=
  acEquiv_autF2_solitarBurnsMacedonska_right_two_aux

public theorem acEquiv_autF2_length14CensusX1 : Claim.acEquiv_autF2_length14CensusX1 :=
  acEquiv_autF2_length14CensusX1_aux

public theorem collapse_X1_block2_autF2 : Claim.collapse_X1_block2_autF2 :=
  collapse_X1_block2_autF2_aux

public theorem collapse_X1_block3_autF2 : Claim.collapse_X1_block3_autF2 :=
  collapse_X1_block3_autF2_aux

public theorem collapse_X1_block4_autF2 : Claim.collapse_X1_block4_autF2 :=
  collapse_X1_block4_autF2_aux

public theorem acEquiv_twistedBSTower_two_one_length14CensusX1 : Claim.acEquiv_twistedBSTower_two_one_length14CensusX1 :=
  acEquiv_twistedBSTower_two_one_length14CensusX1_aux

public theorem acEquiv_autF2_twistedBSTower_two_one : Claim.acEquiv_autF2_twistedBSTower_two_one :=
  acEquiv_autF2_twistedBSTower_two_one_aux

public theorem collapse_X4_nonMS_block_autF2 : Claim.collapse_X4_nonMS_block_autF2 :=
  collapse_X4_nonMS_block_autF2_aux

public theorem collapse_X3_nonMS_block_autF2 : Claim.collapse_X3_nonMS_block_autF2 :=
  collapse_X3_nonMS_block_autF2_aux

end TruthMines.Results.AndrewsCurtisConjecture

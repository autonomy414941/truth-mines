module

public import TruthMines.Results.NoThreeInLine.Statement
import TruthMines.Results.NoThreeInLine.ReflectionExtrema
import TruthMines.Results.NoThreeInLine.Witness27
import TruthMines.Results.NoThreeInLine.Witness29
import TruthMines.Results.NoThreeInLine.Witness31
import TruthMines.Results.NoThreeInLine.Witness33
import TruthMines.Results.NoThreeInLine.Witness35

/-!
# Proofs for Dudeney's No-Three-In-Line Symmetry Obstructions and Extrema
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NoThreeInLine

public theorem card_le_two_mul_of_isNoThreeInLine : Claim.card_le_two_mul_of_isNoThreeInLine :=
  fun hS => card_le_two_mul_of_isNoThreeInLine_proof hS

public theorem center_not_mem_of_halfTurnInvariant : Claim.center_not_mem_of_halfTurnInvariant :=
  @center_not_mem_of_halfTurnInvariant_proof

public theorem not_odd_card_gt_one_of_halfTurnInvariant :
    Claim.not_odd_card_gt_one_of_halfTurnInvariant :=
  fun hS hinv hgt => not_odd_card_gt_one_of_halfTurnInvariant_proof hS hinv hgt

public theorem card_le_four_mul_of_quarterTurnInvariant :
    Claim.card_le_four_mul_of_quarterTurnInvariant :=
  @card_le_four_mul_of_quarterTurnInvariant_proof

public theorem card_le_four_mul_add_one_of_horizReflectInvariant :
    Claim.card_le_four_mul_add_one_of_horizReflectInvariant :=
  fun hS hinv => card_le_four_mul_add_one_of_horizReflectInvariant_proof hS hinv

public theorem card_le_four_mul_of_doubleOrthoInvariant :
    Claim.card_le_four_mul_of_doubleOrthoInvariant :=
  @card_le_four_mul_of_doubleOrthoInvariant_proof

public theorem fullSymmetry_defect : Claim.fullSymmetry_defect :=
  fun hn hs hsize => fullSymmetry_defect_proof hn hs hsize

public theorem fullSymmetry_at_most_one_omission : Claim.fullSymmetry_at_most_one_omission :=
  fun hn hs hsize => fullSymmetry_at_most_one_omission_proof hn hs hsize

public theorem strictDoubleOrthoOrder27DefectTwo_proved :
    Claim.strictDoubleOrthoOrder27DefectTwo_proved :=
  strictDoubleOrtho_order27_exact

public theorem strictDoubleOrthoOrder29DefectTwo_proved :
    Claim.strictDoubleOrthoOrder29DefectTwo_proved :=
  strictDoubleOrtho_order29_exact

public theorem strictDoubleOrthoOrder31DefectTwo_proved :
    Claim.strictDoubleOrthoOrder31DefectTwo_proved :=
  strictDoubleOrtho_order31_exact

public theorem strictDoubleOrthoOrder33DefectTwo_proved :
    Claim.strictDoubleOrthoOrder33DefectTwo_proved :=
  strictDoubleOrtho_order33_exact

public theorem strictDoubleOrthoOrder35DefectTwo_proved :
    Claim.strictDoubleOrthoOrder35DefectTwo_proved :=
  strictDoubleOrtho_order35_exact

public theorem strictDoubleOrthoOrder37DefectTwo_proved :
    Claim.strictDoubleOrthoOrder37DefectTwo_proved :=
  strictReflectionMaximum_37_proof.1

public theorem strictReflectionMaximum_37 : Claim.strictReflectionMaximum_37 :=
  strictReflectionMaximum_37_proof

public theorem strictReflectionMaximum_39 : Claim.strictReflectionMaximum_39 :=
  strictReflectionMaximum_39_proof

public theorem strictReflectionMaximum_41 : Claim.strictReflectionMaximum_41 :=
  strictReflectionMaximum_41_proof

public theorem fullySymmetricMaximum_47 : Claim.fullySymmetricMaximum_47 :=
  fullySymmetricMaximum_47_proof

end TruthMines.Results.NoThreeInLine

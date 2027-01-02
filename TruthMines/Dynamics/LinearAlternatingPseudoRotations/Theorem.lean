module

public import TruthMines.Dynamics.LinearAlternatingPseudoRotations.Statement
import TruthMines.Dynamics.LinearAlternatingPseudoRotations.Proof.Main

/-!
# Proofs for Linear Alternating Label Counts in Ultra-Formal Pseudo-Rotations
-/

set_option autoImplicit false

namespace TruthMines.Dynamics.LinearAlternatingPseudoRotations

public theorem linearlyManyNonAlternatingLabelsSuffice :
    Claim.linearlyManyNonAlternatingLabelsSuffice :=
  linearlyManyNonAlternatingLabelsSuffice_proof

public theorem ultraFormalPseudoRotation_add_three_le :
    Claim.ultraFormalPseudoRotation_add_three_le :=
  fun huf hq => ultraFormalPseudoRotation_add_three_le_proof huf hq

public theorem ultraFormalPseudoRotation_card_le :
    Claim.ultraFormalPseudoRotation_card_le :=
  fun huf => ultraFormalPseudoRotation_card_le_proof huf

public theorem exists_normalized_rankTwo_ultraFormalPseudoRotation :
    Claim.exists_normalized_rankTwo_ultraFormalPseudoRotation :=
  fun n q hq hn => exists_normalized_rankTwo_ultraFormalPseudoRotation_proof n q hq hn

public theorem maxAlternatingCount_bounds :
    Claim.maxAlternatingCount_bounds :=
  fun hn => maxAlternatingCount_bounds_proof hn

end TruthMines.Dynamics.LinearAlternatingPseudoRotations

module

public import TruthMines.Results.PazMatrixAlgebraLength.Statement
import TruthMines.Results.PazMatrixAlgebraLength.SpechtTersenessTransfer

/-!
# Solution for Paz's Matrix-Algebra Length and Specht Unitary-Similarity Terseness
-/

set_option autoImplicit false

namespace TruthMines.Results.PazMatrixAlgebraLength

public theorem uniformAndAsymptoticShortcutMatrixAlgebraLengthBounds.{u} :
    Claim.uniformAndAsymptoticShortcutMatrixAlgebraLengthBounds.{u} :=
  ⟨fun F _ _ hn S => subsetLength_le_uniformShortcutLengthBound F hn S,
   fun F _ _ hn S => subsetLength_le_asymptoticShortcutLengthBound F hn S,
   fun _ hn => uniformShortcutLengthBound_lt_sprungLengthBound hn⟩

public theorem spechtUnitarySimilarityTheoremAndShortcutTersenessBounds :
    Claim.spechtUnitarySimilarityTheoremAndShortcutTersenessBounds :=
  ⟨fun _ A B => specht_unitarilySimilar_iff_allStarTracesAgree A B,
   fun _ _ hB => spechtTerseness_le_two_mul_add_one hB,
   fun _ hn => spechtTerseness_le_uniformShortcutTersenessBound hn,
   fun _ hn => spechtTerseness_le_asymptoticShortcutTersenessBound hn,
   fun _ hn => uniformShortcutTersenessBound_lt_sprungTersenessBound hn⟩

public theorem twoBranchSquareZeroRankDescentGameBarriers :
    Claim.twoBranchSquareZeroRankDescentGameBarriers :=
  ⟨exists_adversary_shitov_cutoff_gt_3_n,
   exists_adversary_gt_3_div_2_n_unsharpened,
   exists_adversary_gt_1_n_sharpened⟩

end TruthMines.Results.PazMatrixAlgebraLength

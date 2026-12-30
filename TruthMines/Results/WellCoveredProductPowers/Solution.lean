module

public import TruthMines.Results.WellCoveredProductPowers.Statement
import TruthMines.Results.WellCoveredProductPowers.Question1_1

/-!
# Proofs for Heterogeneous Well-Covered Product Powers
-/

set_option autoImplicit false

namespace TruthMines.Results.WellCoveredProductPowers

open TruthMines.Core.Combinatorics.WellCoveredGraphs

public theorem hartnellRallWellCoveredBoxProdFactor_proved :
    Claim.hartnellRallWellCoveredBoxProdFactor_proved :=
  fun _ _ _ _ _ _ hwc => isWellCovered_or_of_isWellCovered_boxProd hwc

public theorem penultimatePowerBoxProdSpectrumAndFactor_proved :
    Claim.penultimatePowerBoxProdSpectrumAndFactor_proved :=
  fun _ _ _ _ _ _ _ _ hG hH =>
    ⟨penultimatePower_maxIndep_card_iff hG hH, isWellCovered_penultimatePower_or hG hH⟩

public theorem maVuZhangQuestion1_1TriangleFreeAndDiameter5_proved :
    Claim.maVuZhangQuestion1_1TriangleFreeAndDiameter5_proved := by
  intro V W _ _ _ _ G H hG hH hwcp hcond
  rcases hcond with ⟨htfG, htfH⟩ | hd5
  · exact hasWellCoveredPowers_or_of_triangleFree hG hH htfG htfH hwcp
  · exact hasWellCoveredPowers_or_of_diam_boxProd_le_5 hG hH hd5 hwcp

public theorem unboundedDiameterWcpAndQuestion1_1Reduction_proved :
    Claim.unboundedDiameterWcpAndQuestion1_1Reduction_proved :=
  ⟨exists_connected_hasWellCoveredPowers_of_diam, maVuZhangQuestion1_1_iff_reduced⟩

end TruthMines.Results.WellCoveredProductPowers

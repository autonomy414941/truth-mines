module

public import TruthMines.Results.ToeplitzSpectralValueJumps.Statement
import TruthMines.Results.ToeplitzSpectralValueJumps.Main

/-!
# Solution: Sharp Bandwidth Threshold and Hole Selection for Toeplitz Spectral Value Jumps
-/

set_option autoImplicit false

public section

namespace TruthMines.Results.ToeplitzSpectralValueJumps

theorem bgConjecture23CubicCounterexample : Claim.bgConjecture23CubicCounterexample := by
  rcases cubic_bgConjecture23_counterexample with
    ⟨hband, hB, hC, htr, hnot, htab, hhaus, hK, hKD⟩
  rcases cubic_orthogonalProjection_counterexample with
    ⟨hvne, hvorth, _, hCproj, hBstar, hCstar, _, hnotp, hopen, hclosed⟩
  exact ⟨hband, hB, hC, htr, hnot, htab, hhaus, hK, hKD,
    ⟨hvne, hvorth, hCproj, hBstar, hCstar, hnotp, hopen, hclosed⟩⟩

theorem toeplitzBandSpan3Threshold : Claim.toeplitzBandSpan3Threshold :=
  sharp_bandSpan_3_threshold

theorem analyticToeplitzHoleSelectionCriterion : Claim.analyticToeplitzHoleSelectionCriterion :=
  analytic_toeplitz_hole_selection_criterion

end TruthMines.Results.ToeplitzSpectralValueJumps

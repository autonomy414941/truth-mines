module

public import TruthMines.Results.PolyaEigenvalueConjecture.Statement
import TruthMines.Results.PolyaEigenvalueConjecture.ConvexNeumannRatioAndCountingBounds

/-!
# Proofs for Pólya's Eigenvalue Conjecture and Convex Neumann Bounds

Proves all three headline claims in
`TruthMines.Results.PolyaEigenvalueConjecture.Statement`.
-/

set_option autoImplicit false

namespace TruthMines.Results.PolyaEigenvalueConjecture

public theorem sharpenedConvexNeumannRatioBounds_proved :
    Claim.sharpenedConvexNeumannRatioBounds_proved := by
  intro d D
  obtain ⟨hhalf, hup⟩ := convex_neumann_sharpened_upper_ratio_bounds D
  exact ⟨hhalf, fun hl hlk => ⟨convex_neumann_lower_ratio_bound D hl hlk, hup hl hlk⟩⟩

public theorem multiScaleConvexNeumannCountingBound_proved :
    Claim.multiScaleConvexNeumannCountingBound_proved :=
  fun D => ⟨convex_neumann_forest_counting_bound D,
    (forestNeumannCountingFactor_gt_singleCut_and_kroger D).2⟩

public theorem threeDimConvexNeumannCountingRecord_proved :
    Claim.threeDimConvexNeumannCountingRecord_proved := by
  obtain ⟨hb, _, _, _, h141, _⟩ := threeDim_forestNeumannCountingFactor_bounds
  exact ⟨hb, h141, fun D hpi => hpi ▸ convex_neumann_forest_counting_bound D⟩

end TruthMines.Results.PolyaEigenvalueConjecture

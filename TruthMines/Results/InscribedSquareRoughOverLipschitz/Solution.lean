module

public import TruthMines.Results.InscribedSquareRoughOverLipschitz.Statement
import TruthMines.Results.InscribedSquareRoughOverLipschitz.SharpThresholdsAndNonLipschitzWitness

/-!
# Proofs for Opposite-Arc Placement for Semigraphical Inscribed Squares and Rectangular Pegs

Proves all five headline claims in
`TruthMines.Results.InscribedSquareRoughOverLipschitz.Statement`.
-/

namespace TruthMines.Results.InscribedSquareRoughOverLipschitz

public theorem semigraphical_rectangular_peg_rough_over_lipschitz :
    Claim.semigraphical_rectangular_peg_rough_over_lipschitz :=
  fun hab hκ hf_lip hL_lt hfa hfb hf_nonneg hg_cont hga hgb hfg =>
    rough_over_lipschitz_inscribes_aspect_rectangle hab hκ hf_lip hL_lt hfa hfb hf_nonneg hg_cont
      hga hgb hfg

public theorem semigraphical_square_peg_rough_over_lipschitz :
    Claim.semigraphical_square_peg_rough_over_lipschitz :=
  fun hab hf_lip hL_lt hfa hfb hf_nonneg hg_cont hga hgb hfg =>
    rough_over_lipschitz_inscribes_square hab hf_lip hL_lt hfa hfb hf_nonneg hg_cont hga hgb hfg

public theorem chord_closed_continuous_all_aspect_rectangles :
    Claim.chord_closed_continuous_all_aspect_rectangles :=
  by
  intro A B hAB g hg_cont hg0 hg1 hg_pos κ hκ
  exact arbitrary_chord_closed_curve_inscribes_all_rectangles hAB hg_cont hg0 hg1 hg_pos κ hκ

public theorem cusp_non_lipschitz_square_peg_witness :
    Claim.cusp_non_lipschitz_square_peg_witness :=
  fun hf_lip hL_lt hf0 hf1 hf_nonneg =>
    ⟨fun M => not_lipschitzOnWith_cuspUpperBranch hf_lip M,
      cuspUpperBranch_inscribes_square hf_lip hL_lt hf0 hf1 hf_nonneg⟩

public theorem critical_lipschitz_corner_transport_breakdown :
    Claim.critical_lipschitz_corner_transport_breakdown :=
  fun hκ =>
    ⟨lipschitzWith_criticalTwoPeakTent hκ,
      sourceCornerMap_not_injective_at_critical_threshold hκ,
      critical_single_graph_admits_three_square_vertices⟩

end TruthMines.Results.InscribedSquareRoughOverLipschitz

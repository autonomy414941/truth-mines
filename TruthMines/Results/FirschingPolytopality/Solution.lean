module

public import TruthMines.Results.FirschingPolytopality.Statement
import TruthMines.Results.FirschingPolytopality.Realization

/-!
# Proof of Polytopality of Firsching's Sphere `F374225`
-/

namespace TruthMines.Results.FirschingPolytopality

public theorem firschingF374225Polytopality : Claim.firschingF374225Polytopality := by
  refine ⟨⟨f374225IntPoint_abs_le, f374225Point_injective, f374225_affineIndependent_five,
      f374225_affineIndependent_four, f374225_hyperplane_card_le_four, f374225_full_dimensional⟩,
    ⟨fun F hF ↦ ?_, f374225_extremePoints_eq_range⟩,
    ⟨f374225_fourSubset_oneSided_iff, f374225_supportingHyperplane_face_eq_convexHull,
      f374225_supportingHyperplane_four_vertices_unique_facet⟩,
    ⟨f374225Facets_card, fun _ hF ↦ card_eq_four_of_mem_f374225Facets hF,
      f374225_two_neighborly, f374225Edges_card, ridge_in_exactly_two_facets,
      f374225Ridges_card, f374225_facet_graph_connected⟩⟩
  obtain ⟨φ, c, hsup, _, _, hInter, hInd⟩ := f374225_facet_realized hF
  exact ⟨φ, c, hsup, hInter, hInd⟩

end TruthMines.Results.FirschingPolytopality

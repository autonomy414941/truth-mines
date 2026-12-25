module

public import TruthMines.Results.ErdosGyarfasPowerTwoCycles.Statement
import TruthMines.Results.ErdosGyarfasPowerTwoCycles.DyadicSubdivisionDensity

namespace TruthMines.Results.ErdosGyarfasPowerTwoCycles

public theorem erdosGyarfas_holds_for_order_lt_10 : Claim.erdosGyarfas_holds_for_order_lt_10 := by
  intro n hpos hlt G _ hmin
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  by_contra hno
  have hno4 : ¬ Has4Cycle G := fun h4 => hno (has4Cycle_imp_hasPowerOfTwoCycle h4)
  have h10 := c4Free_minDegree_3_card_ge_10 hno4 hmin
  rw [Fintype.card_fin] at h10
  omega

public theorem erdosGyarfasConjecture_iff_no_sub_double_counterexample :
    Claim.erdosGyarfasConjecture_iff_no_sub_double_counterexample :=
  erdosGyarfas_iff_no_sub_double_counterexample

public theorem minimalCounterexampleEdgeDensitySubDouble :
    Claim.minimalCounterexampleEdgeDensitySubDouble :=
  fun hminG => minimal_counterexample_edge_density_sub_double hminG

public theorem minimalCounterexampleBipartiteEdgeDensity :
    Claim.minimalCounterexampleBipartiteEdgeDensity :=
  fun hminG hbip => minimal_counterexample_bipartite_edge_density hminG hbip

end TruthMines.Results.ErdosGyarfasPowerTwoCycles

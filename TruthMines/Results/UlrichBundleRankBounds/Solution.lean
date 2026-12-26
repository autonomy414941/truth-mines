module

public import TruthMines.Results.UlrichBundleRankBounds.Statement
import TruthMines.Results.UlrichBundleRankBounds.WhitneyChernIdentity
import TruthMines.Results.UlrichBundleRankBounds.KroneckerChernEngine
import TruthMines.Results.UlrichBundleRankBounds.SuperlinearRankBounds
import TruthMines.Results.UlrichBundleRankBounds.AsymptoticRankDivergence

/-!
# Solution for Numerical Ulrich Chern-Data Rank Bounds on Projective Hypersurfaces
-/

set_option autoImplicit false

namespace TruthMines.Results.UlrichBundleRankBounds

public theorem characteristicFreeWhitneyUlrichChernIdentity :
    Claim.characteristicFreeWhitneyUlrichChernIdentity :=
  ⟨fun hD j => ulrichPowerSum_eq_bernoulli_diff hD j,
   fun d hD j hj => d.gamma_eq_ulrichChern hD j hj,
   fun ⟨d⟩ hr hD => d.linear_degree_rank_bound hr hD⟩

public theorem allDegreeLinearUlrichRankGapClosure :
    Claim.allDegreeLinearUlrichRankGapClosure :=
  fun hm3 hm44 hD hr ⟨d⟩ => ulrich_rank_linear_bound_all_deg_ge_2_dim_le_44 d hm3 hm44 hD hr

public theorem superlinearDegreeGe3UlrichRankBounds :
    Claim.superlinearDegreeGe3UlrichRankBounds :=
  ⟨fun hm hD hr ⟨d⟩ => ulrich_rank_ge_15_of_dim_ge_13 d hm hD hr,
   fun hm hD hr ⟨d⟩ => ulrich_rank_ge_34_of_dim_ge_22 d hm hD hr,
   fun hm hD hr ⟨d⟩ => ulrich_rank_ge_60_of_dim_ge_31 d hm hD hr,
   fun hm hD hr ⟨d⟩ => ulrich_rank_ge_102_of_dim_ge_43 d hm hD hr,
   fun hm hD hr ⟨d⟩ => ulrich_rank_ge_114_of_dim_ge_47 d hm hD hr⟩

public theorem positiveCharacteristicUlrichChowDivisibilityAndBGSInstances :
    Claim.positiveCharacteristicUlrichChowDivisibilityAndBGSInstances :=
  ⟨fun ⟨d⟩ hm h2 h8 => d.rank_divisible_by_4_of_even_not_8_dvd hm h2 h8,
   fun ⟨d⟩ hm h3 h9 => d.rank_divisible_by_3_of_3_dvd_not_9_dvd hm h3 h9,
   fun ⟨d⟩ hm h6 h8 h9 => d.rank_divisible_by_12_of_6_dvd hm h6 h8 h9,
   fun ⟨d⟩ hm hr => ulrich_cubic_rank_ge_6_of_dim_ge_5 d hm hr,
   fun ⟨d⟩ hm hr => ulrich_cubic_rank_ge_297_of_dim_ge_61 d hm hr,
   fun ⟨d⟩ hm hr => ulrich_quintic_rank_ge_4_of_dim_ge_5 d hm hr,
   fun ⟨d⟩ hm hr => ulrich_quintic_rank_ge_250_of_dim_ge_61 d hm hr,
   fun ⟨d⟩ hm hr => ulrich_quadric_rank_ge_16_of_dim_ge_10 d hm hr,
   fun ⟨d⟩ hm hr => ulrich_sextic_rank_ge_72_of_dim_ge_13 d hm hr⟩

public theorem uniformAllDegreeAllCharacteristicUlrichRankDivergence :
    Claim.uniformAllDegreeAllCharacteristicUlrichRankDivergence :=
  ⟨whitney_rank_unbounded_uniform_all_deg_all_char,
   ulrich_rank_unbounded_uniform_all_deg_all_char⟩

public theorem quinticNinefoldChernAndKTheoryBGSBarrier :
    Claim.quinticNinefoldChernAndKTheoryBGSBarrier :=
  ⟨quinticNinefoldRank15Model,
   fun j _ => ⟨quinticNinefoldRank15Gamma j, rfl⟩,
   by decide,
   by decide⟩

end TruthMines.Results.UlrichBundleRankBounds

-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.HigherRankBeyondEndoscopy.Statement
public import TruthMines.Results.HigherRankBeyondEndoscopy.GlobalConvergence

namespace TruthMines.Results.HigherRankBeyondEndoscopy

open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

public theorem all_rank_local_averaged_monogenic_ideal_zeta :
    Claim.all_rank_local_averaged_monogenic_ideal_zeta :=
  all_rank_local_averaged_monogenic_ideal_zeta_holds

public theorem all_rank_global_averaged_monogenic_ideal_zeta :
    Claim.all_rank_global_averaged_monogenic_ideal_zeta := by
  intro K _ _ n hn
  exact ⟨fun a c I hI => global_index_exists_unique I hI,
    fun {c} hc rep hrep z hz => globalSeries_hasSum hn (c := c) hc rep hrep hz⟩

end TruthMines.Results.HigherRankBeyondEndoscopy

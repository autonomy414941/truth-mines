-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.HigherRankBeyondEndoscopy.Statement
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.AveragedSeries

namespace TruthMines.Results.HigherRankBeyondEndoscopy

public theorem all_rank_local_averaged_monogenic_ideal_zeta :
    Claim.all_rank_local_averaged_monogenic_ideal_zeta :=
  TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.all_rank_local_averaged_monogenic_ideal_zeta_holds

public theorem all_rank_global_averaged_monogenic_ideal_zeta :
    Claim.all_rank_global_averaged_monogenic_ideal_zeta :=
  TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.all_rank_global_averaged_monogenic_ideal_zeta_holds

end TruthMines.Results.HigherRankBeyondEndoscopy

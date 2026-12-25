module

public import TruthMines.Results.TruncatedRank.Statement
import TruthMines.Results.TruncatedRank.Exact

namespace TruthMines.Results.TruncatedRank

public theorem weighted_rank_iff : Claim.weighted_rank_iff :=
  fun K _ _ _ _ _ _ _ hm hα ht => weighted_rank_iff_proof K hm hα ht

public theorem truncated_exact : Claim.truncated_exact :=
  fun K _ k D hk => truncated_exact_proof K k D hk

end TruthMines.Results.TruncatedRank

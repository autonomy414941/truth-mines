module

public import TruthMines.Results.VandiverBernoulliGroupDeterminants.Statement
import TruthMines.Results.VandiverBernoulliGroupDeterminants.HigherRankFullTailBounds
import TruthMines.Results.VandiverBernoulliGroupDeterminants.RaabePolynomialAndUniformBounds

set_option autoImplicit false

namespace TruthMines.Results.VandiverBernoulliGroupDeterminants

open TruthMines.VandiverBernoulliGroupDeterminants

public theorem panraksaCoupledRaabeThresholdRefinementTheorem :
    Claim.panraksaCoupledRaabeThresholdRefinementTheorem :=
  ⟨fun _ hp hp_el =>
    ⟨bernoulli_admissible_threshold_le_raabe hp hp_el,
      fun _ hsub => full_tail_exponent_le_coupled_raabe hp hp_el hsub⟩,
    fun _ hp hp_sev hmod =>
      raabe_strictly_beats_panraksa_lemma_on_odd_quarter hp hp_sev hmod⟩

public theorem panraksaRank3SubquadraticFullTailQuestion :
    Claim.panraksaRank3SubquadraticFullTailQuestion :=
  rank3_subquadratic_full_tail_all_primes_ge_5

public theorem higher_rank_full_tail_prime_5 : Claim.higher_rank_full_tail_prime_5 :=
  fun hn k => TruthMines.VandiverBernoulliGroupDeterminants.higher_rank_full_tail_prime_5 hn k

public theorem higher_rank_full_tail_ge_7 : Claim.higher_rank_full_tail_ge_7 :=
  fun hp hp7 hn k =>
    TruthMines.VandiverBernoulliGroupDeterminants.higher_rank_full_tail_ge_7 hp hp7 hn k

public theorem panraksaHigherRankExponent_lt_cyclotomicTransfer :
    Claim.panraksaHigherRankExponent_lt_cyclotomicTransfer :=
  fun hp hp7 hn =>
    TruthMines.VandiverBernoulliGroupDeterminants.panraksaHigherRankExponent_lt_cyclotomicTransfer
      hp hp7 hn

end TruthMines.Results.VandiverBernoulliGroupDeterminants

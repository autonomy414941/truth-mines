module

public import TruthMines.Results.EDSFixedAlphabet.Statement
import TruthMines.Results.EDSFixedAlphabet.Main
import TruthMines.Results.EDSFixedAlphabet.PartialBound

/-!
# Solutions for Fixed-Alphabet Rank Reduction in EDS
-/

namespace TruthMines.Results.EDSFixedAlphabet

universe u v

public theorem fixedAlphabetRankBound : Claim.fixedAlphabetRankBound.{u, v} :=
  fixedAlphabetRankBound_proof

public theorem exists_minimum_rank_word : Claim.exists_minimum_rank_word.{u, v} :=
  exists_minimum_rank_word_proof

public theorem resetThreshold_bound : Claim.resetThreshold_bound.{u, v} :=
  fun {_ _} _ _ _ _ A hEDS hSync => resetThreshold_bound_proof A hEDS hSync

public theorem partialInjectionBoundForty : Claim.partialInjectionBoundForty.{u, v} :=
  PartialBound.partialInjectionBoundForty

public theorem partialInjectionBound : Claim.partialInjectionBound.{u, v} :=
  PartialBound.partialInjectionBound

end TruthMines.Results.EDSFixedAlphabet

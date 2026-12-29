module

public import TruthMines.Results.NonOverlappingCodes.Statement
import TruthMines.Results.NonOverlappingCodes.SmallLengthClassifications
import TruthMines.Results.NonOverlappingCodes.BinaryUpperBounds
import TruthMines.Results.NonOverlappingCodes.Length10Classifications
import TruthMines.Results.NonOverlappingCodes.ExceptionalDensity

/-!
# Proofs for Non-Overlapping Codes
-/

namespace TruthMines.Results.NonOverlappingCodes

open TruthMines.NonOverlappingCodes

public theorem cheeExactBlackburnAlphabetThreshold_proved :
    Claim.cheeExactBlackburnAlphabetThreshold_proved :=
  fun _ hn => isLeast_blackburnThreshold hn

public theorem cheeSubThresholdMultiBandDichotomy_proved :
    Claim.cheeSubThresholdMultiBandDichotomy_proved :=
  ⟨fun _ _ hn hq2 hqn => maxNonOverlappingCard_gt_blackburnBound_of_le_sub_two hn hq2 hqn,
   fun _ _ _ hn hb2 hb_hi hlo hhi =>
     maxNonOverlappingCard_gt_blackburnBound_of_band hn hb2 hb_hi hlo hhi,
   fun _ _ _ hn hb1 hb_hi hlo hhi =>
     maxNonOverlappingCard_eq_blackburnBound_of_plateau hn hb1 hb_hi hlo hhi,
   fun _ hn => card_exceptionalAlphabets_bounds hn⟩

public theorem cheeLength7And8AllAlphabetClassification_proved :
    Claim.cheeLength7And8AllAlphabetClassification_proved :=
  ⟨fun _ hq => ⟨maxNonOverlappingCard_7_eq hq, maxNonOverlappingCard_7_gt_blackburnBound_iff hq⟩,
   fun _ hq => ⟨maxNonOverlappingCard_8_eq hq, maxNonOverlappingCard_8_gt_blackburnBound_iff hq⟩⟩

public theorem cheeLength9And10AllAlphabetClassification_proved :
    Claim.cheeLength9And10AllAlphabetClassification_proved :=
  ⟨fun _ hq => ⟨maxNonOverlappingCard_9_eq hq, maxNonOverlappingCard_9_gt_blackburnBound_iff hq⟩,
   exceptionalAlphabets_9_eq,
   fun _ hq => ⟨maxNonOverlappingCard_10_eq hq, maxNonOverlappingCard_10_gt_blackburnBound_iff hq⟩,
   exceptionalAlphabets_10_eq⟩

public theorem binaryNonOverlappingLength30To35UpperBounds_proved :
    Claim.binaryNonOverlappingLength30To35UpperBounds_proved :=
  ⟨maxBinaryNonOverlapping_30_le,
   maxBinaryNonOverlapping_31_le,
   maxBinaryNonOverlapping_32_le,
   maxBinaryNonOverlapping_33_le,
   maxBinaryNonOverlapping_34_le,
   maxBinaryNonOverlapping_35_le⟩

public theorem cheeExceptionalAlphabetDensityQuestion_proved :
    Claim.cheeExceptionalAlphabetDensityQuestion_proved :=
  ⟨(1 : ℝ) / 6, tendsto_exceptionalAlphabets_density⟩

end TruthMines.Results.NonOverlappingCodes

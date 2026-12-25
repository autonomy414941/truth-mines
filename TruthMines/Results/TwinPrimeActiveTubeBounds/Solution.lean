module

public import TruthMines.Results.TwinPrimeActiveTubeBounds.Statement
import TruthMines.Results.TwinPrimeActiveTubeBounds.EnlargedSimplexRecordsAndCeiling
import TruthMines.Results.TwinPrimeActiveTubeBounds.StandardSimplexUpperBound

/-!
# Solutions for Twin Prime Active-Tube and Simplex Bounds
-/

set_option autoImplicit false

namespace TruthMines.Results.TwinPrimeActiveTubeBounds

public theorem enlargedMaynardThreeUniversalCeiling :
    Claim.enlargedMaynardThreeUniversalCeiling := fun _ hlo hhi =>
  ⟨enlargedMaynardConstant_two_le_universal hlo hhi,
    enlargedMaynardConstant_two_lt_two hlo hhi⟩

public theorem enlargedMaynardThreeRecordLowerBound :
    Claim.enlargedMaynardThreeRecordLowerBound :=
  ⟨fun _ hlo hhi => (enlargedMaynardConstant_two_ge_activeTube hlo hhi).2,
    enlargedMaynardConstant_two_record.1,
    enlargedMaynardConstant_two_record.2⟩

public theorem enlargedMaynardFourParityCrossingAndRecord :
    Claim.enlargedMaynardFourParityCrossingAndRecord :=
  ⟨fun _ hlo hhi =>
    ⟨(enlargedMaynardConstant_three_ge_activeTube hlo hhi).2,
      (enlargedMaynardConstant_parity_threshold_crossing hlo hhi).1,
      (enlargedMaynardConstant_parity_threshold_crossing hlo hhi).2⟩,
    enlargedMaynardConstant_three_record.1,
    enlargedMaynardConstant_three_record.2⟩

public theorem activeTubeVariationalReduction :
    Claim.activeTubeVariationalReduction := by
  intro m eps hlo hhi φ hcont hsym
  rcases activeTubeLift_numerator_and_denominator_eq hlo hhi hcont hsym with
    ⟨_, _, hnum, hden⟩
  exact ⟨hnum, hden⟩

public theorem standardMaynardThreeImprovedUpperBound :
    Claim.standardMaynardThreeImprovedUpperBound :=
  standardMaynardConstant_two_lt_polymath_bound

end TruthMines.Results.TwinPrimeActiveTubeBounds

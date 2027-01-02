module

public import TruthMines.NumberTheory.GrimmConjecture.Statement
import TruthMines.NumberTheory.GrimmConjecture.Proof.Defs
import TruthMines.NumberTheory.GrimmConjecture.Proof.SmoothKernelSharpThreshold
import TruthMines.NumberTheory.GrimmConjecture.Proof.ErdosSelfridgePrimeGapBounds

/-!
# Proofs for Grimm's Conjecture (1969)
-/

set_option autoImplicit false

namespace TruthMines.NumberTheory.GrimmConjecture

public theorem grimmSmoothKernelHallEquivalenceQuestion_holds :
    Claim.grimmSmoothKernelHallEquivalenceQuestion_holds :=
  ⟨fun _ _ hn => hasDistinctPrimeDivisors_iff_smoothKernel_hall hn,
   fun _ _ hk hcomp => grimm_of_length_le_5 hk hcomp⟩

public theorem sharpTripleSmoothGrimmThresholdQuestion_holds :
    Claim.sharpTripleSmoothGrimmThresholdQuestion_holds :=
  ⟨fun _ _ hn hk hcard => hasDistinctPrimeDivisors_of_smoothKernel_card_le_3 hn hk hcard,
   smoothKernel_8_5_card_and_failure,
   fun _ _ hcomp hcard => grimm_of_smoothKernel_card_le_3 hcomp hcard⟩

public theorem erdosSelfridgeSubRecordPrimeGapQuestion_holds :
    Claim.erdosSelfridgeSubRecordPrimeGapQuestion_holds :=
  ⟨factorial_mul_largePrimeSupport_prod_dvd_blockProduct,
   fun _ _ hn hk hw => weakGrimm_factorial_mul_pow_le hn hk hw,
   weakGrimm_forces_sub_baker_harman_pintz_composite_runs⟩

end TruthMines.NumberTheory.GrimmConjecture

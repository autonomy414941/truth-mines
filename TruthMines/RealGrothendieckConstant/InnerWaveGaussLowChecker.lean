import TruthMines.RealGrothendieckConstant.InnerWaveHermiteEngine
import TruthMines.RealGrothendieckConstant.InnerWaveGaussTables

/-!
# Low-Mode Inner Wave Gaussian Table Pure-Kernel Certificate (`1 ≤ m ≤ 256`)
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

theorem innerGaussSubharmonicLowest_ok :
    (buildCertifiedGaussSlice64CPS 1 32 fun ok e o =>
      ok && (e == innerGaussEvenSubharmonic68.take 32) && (o == innerGaussOddSubharmonic68.take 32)) = true := by
  decide +kernel

theorem innerGaussSubharmonicLowerBase_ok :
    (buildCertifiedGaussSlice64CPS 33 32 fun ok e o =>
      ok && (e == (innerGaussEvenSubharmonic68.drop 32).take 32) && (o == (innerGaussOddSubharmonic68.drop 32).take 32)) = true := by
  decide +kernel

theorem innerGaussSubharmonicMidBase_ok :
    (buildCertifiedGaussSlice64CPS 65 32 fun ok e o =>
      ok && (e == (innerGaussEvenSubharmonic68.drop 64).take 32) && (o == (innerGaussOddSubharmonic68.drop 64).take 32)) = true := by
  decide +kernel

theorem innerGaussSubharmonicUpperBase_ok :
    (buildCertifiedGaussSlice64CPS 97 32 fun ok e o =>
      ok && (e == (innerGaussEvenSubharmonic68.drop 96).take 32) && (o == (innerGaussOddSubharmonic68.drop 96).take 32)) = true := by
  decide +kernel

theorem innerGaussLowerCarrierLowest_ok :
    (buildCertifiedGaussSlice64CPS 129 31 fun ok e o =>
      ok && (e == innerGaussEvenLowerCarrier68.take 31) && (o == innerGaussOddLowerCarrier68.take 31)) = true := by
  decide +kernel

theorem innerGaussLowerCarrierLowerBase_ok :
    (buildCertifiedGaussSlice64CPS 160 23 fun ok e o =>
      ok && (e == (innerGaussEvenLowerCarrier68.drop 31).take 23) && (o == (innerGaussOddLowerCarrier68.drop 31).take 23)) = true := by
  decide +kernel

theorem innerGaussLowerCarrierMidBase_ok :
    (buildCertifiedGaussSlice64CPS 183 18 fun ok e o =>
      ok && (e == (innerGaussEvenLowerCarrier68.drop 54).take 18) && (o == (innerGaussOddLowerCarrier68.drop 54).take 18)) = true := by
  decide +kernel

theorem innerGaussLowerCarrierUpperBase_ok :
    (buildCertifiedGaussSlice64CPS 201 16 fun ok e o =>
      ok && (e == (innerGaussEvenLowerCarrier68.drop 72).take 16) && (o == (innerGaussOddLowerCarrier68.drop 72).take 16)) = true := by
  decide +kernel

theorem innerGaussLowerCarrierSubLow_ok :
    (buildCertifiedGaussSlice64CPS 217 14 fun ok e o =>
      ok && (e == (innerGaussEvenLowerCarrier68.drop 88).take 14) && (o == (innerGaussOddLowerCarrier68.drop 88).take 14)) = true := by
  decide +kernel

theorem innerGaussLowerCarrierLow_ok :
    (buildCertifiedGaussSlice64CPS 231 12 fun ok e o =>
      ok && (e == (innerGaussEvenLowerCarrier68.drop 102).take 12) && (o == (innerGaussOddLowerCarrier68.drop 102).take 12)) = true := by
  decide +kernel

theorem innerGaussLowerCarrierUpperLow_ok :
    (buildCertifiedGaussSlice64CPS 243 11 fun ok e o =>
      ok && (e == (innerGaussEvenLowerCarrier68.drop 114).take 11) && (o == (innerGaussOddLowerCarrier68.drop 114).take 11)) = true := by
  decide +kernel

theorem innerGaussLowerCarrierPreCentral_ok :
    (buildCertifiedGaussSlice64CPS 254 3 fun ok e o =>
      ok && (e == (innerGaussEvenLowerCarrier68.drop 125).take 3) && (o == (innerGaussOddLowerCarrier68.drop 125).take 3)) = true := by
  decide +kernel

end TruthMines.RealGrothendieckConstant

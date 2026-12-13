import TruthMines.RealGrothendieckConstant.InnerWaveCarrierNormChecker
import TruthMines.RealGrothendieckConstant.InnerWaveGaussLowChecker

/-!
# High-Mode Inner Wave Gaussian Table Pure-Kernel Certificate (`257 ≤ m ≤ 511`)
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

theorem innerGaussMidCarrierLowest_ok :
    (buildCertifiedGaussSlice64CPS 257 10 fun ok e o =>
      ok && (e == innerGaussEvenMidCarrier68.take 10) && (o == innerGaussOddMidCarrier68.take 10)) = true := by
  decide +kernel

theorem innerGaussMidCarrierLowerBase_ok :
    (buildCertifiedGaussSlice64CPS 267 10 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 10).take 10) && (o == (innerGaussOddMidCarrier68.drop 10).take 10)) = true := by
  decide +kernel

theorem innerGaussMidCarrierMidBase_ok :
    (buildCertifiedGaussSlice64CPS 277 9 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 20).take 9) && (o == (innerGaussOddMidCarrier68.drop 20).take 9)) = true := by
  decide +kernel

theorem innerGaussMidCarrierUpperBase_ok :
    (buildCertifiedGaussSlice64CPS 286 8 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 29).take 8) && (o == (innerGaussOddMidCarrier68.drop 29).take 8)) = true := by
  decide +kernel

theorem innerGaussMidCarrierSubLow_ok :
    (buildCertifiedGaussSlice64CPS 294 8 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 37).take 8) && (o == (innerGaussOddMidCarrier68.drop 37).take 8)) = true := by
  decide +kernel

theorem innerGaussMidCarrierLow_ok :
    (buildCertifiedGaussSlice64CPS 302 8 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 45).take 8) && (o == (innerGaussOddMidCarrier68.drop 45).take 8)) = true := by
  decide +kernel

theorem innerGaussMidCarrierUpperLow_ok :
    (buildCertifiedGaussSlice64CPS 310 7 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 53).take 7) && (o == (innerGaussOddMidCarrier68.drop 53).take 7)) = true := by
  decide +kernel

theorem innerGaussMidCarrierPreCentral_ok :
    (buildCertifiedGaussSlice64CPS 317 7 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 60).take 7) && (o == (innerGaussOddMidCarrier68.drop 60).take 7)) = true := by
  decide +kernel

theorem innerGaussMidCarrierCentral_ok :
    (buildCertifiedGaussSlice64CPS 324 7 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 67).take 7) && (o == (innerGaussOddMidCarrier68.drop 67).take 7)) = true := by
  decide +kernel

theorem innerGaussMidCarrierPostCentral_ok :
    (buildCertifiedGaussSlice64CPS 331 6 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 74).take 6) && (o == (innerGaussOddMidCarrier68.drop 74).take 6)) = true := by
  decide +kernel

theorem innerGaussMidCarrierLowerMid_ok :
    (buildCertifiedGaussSlice64CPS 337 6 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 80).take 6) && (o == (innerGaussOddMidCarrier68.drop 80).take 6)) = true := by
  decide +kernel

theorem innerGaussMidCarrierMid_ok :
    (buildCertifiedGaussSlice64CPS 343 6 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 86).take 6) && (o == (innerGaussOddMidCarrier68.drop 86).take 6)) = true := by
  decide +kernel

theorem innerGaussMidCarrierUpperMid_ok :
    (buildCertifiedGaussSlice64CPS 349 6 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 92).take 6) && (o == (innerGaussOddMidCarrier68.drop 92).take 6)) = true := by
  decide +kernel

theorem innerGaussMidCarrierLowerHigh_ok :
    (buildCertifiedGaussSlice64CPS 355 6 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 98).take 6) && (o == (innerGaussOddMidCarrier68.drop 98).take 6)) = true := by
  decide +kernel

theorem innerGaussMidCarrierMidHigh_ok :
    (buildCertifiedGaussSlice64CPS 361 5 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 104).take 5) && (o == (innerGaussOddMidCarrier68.drop 104).take 5)) = true := by
  decide +kernel

theorem innerGaussMidCarrierUpperHigh_ok :
    (buildCertifiedGaussSlice64CPS 366 5 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 109).take 5) && (o == (innerGaussOddMidCarrier68.drop 109).take 5)) = true := by
  decide +kernel

theorem innerGaussMidCarrierNearTop_ok :
    (buildCertifiedGaussSlice64CPS 371 5 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 114).take 5) && (o == (innerGaussOddMidCarrier68.drop 114).take 5)) = true := by
  decide +kernel

theorem innerGaussMidCarrierSubTop_ok :
    (buildCertifiedGaussSlice64CPS 376 5 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 119).take 5) && (o == (innerGaussOddMidCarrier68.drop 119).take 5)) = true := by
  decide +kernel

theorem innerGaussMidCarrierTop_ok :
    (buildCertifiedGaussSlice64CPS 381 4 fun ok e o =>
      ok && (e == (innerGaussEvenMidCarrier68.drop 124).take 4) && (o == (innerGaussOddMidCarrier68.drop 124).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierLowest_ok :
    (buildCertifiedGaussSlice64CPS 385 5 fun ok e o =>
      ok && (e == innerGaussEvenUpperCarrier68.take 5) && (o == innerGaussOddUpperCarrier68.take 5)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierLowerBase_ok :
    (buildCertifiedGaussSlice64CPS 390 5 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 5).take 5) && (o == (innerGaussOddUpperCarrier68.drop 5).take 5)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierMidBase_ok :
    (buildCertifiedGaussSlice64CPS 395 5 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 10).take 5) && (o == (innerGaussOddUpperCarrier68.drop 10).take 5)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierUpperBase_ok :
    (buildCertifiedGaussSlice64CPS 400 5 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 15).take 5) && (o == (innerGaussOddUpperCarrier68.drop 15).take 5)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierSubLow_ok :
    (buildCertifiedGaussSlice64CPS 405 5 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 20).take 5) && (o == (innerGaussOddUpperCarrier68.drop 20).take 5)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierLow_ok :
    (buildCertifiedGaussSlice64CPS 410 5 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 25).take 5) && (o == (innerGaussOddUpperCarrier68.drop 25).take 5)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierUpperLow_ok :
    (buildCertifiedGaussSlice64CPS 415 5 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 30).take 5) && (o == (innerGaussOddUpperCarrier68.drop 30).take 5)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierPreCentral_ok :
    (buildCertifiedGaussSlice64CPS 420 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 35).take 4) && (o == (innerGaussOddUpperCarrier68.drop 35).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierCentral_ok :
    (buildCertifiedGaussSlice64CPS 424 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 39).take 4) && (o == (innerGaussOddUpperCarrier68.drop 39).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierPostCentral_ok :
    (buildCertifiedGaussSlice64CPS 428 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 43).take 4) && (o == (innerGaussOddUpperCarrier68.drop 43).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierLowerMid_ok :
    (buildCertifiedGaussSlice64CPS 432 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 47).take 4) && (o == (innerGaussOddUpperCarrier68.drop 47).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierMid_ok :
    (buildCertifiedGaussSlice64CPS 436 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 51).take 4) && (o == (innerGaussOddUpperCarrier68.drop 51).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierUpperMid_ok :
    (buildCertifiedGaussSlice64CPS 440 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 55).take 4) && (o == (innerGaussOddUpperCarrier68.drop 55).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierLowerHigh_ok :
    (buildCertifiedGaussSlice64CPS 444 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 59).take 4) && (o == (innerGaussOddUpperCarrier68.drop 59).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierMidHigh_ok :
    (buildCertifiedGaussSlice64CPS 448 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 63).take 4) && (o == (innerGaussOddUpperCarrier68.drop 63).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierUpperHigh_ok :
    (buildCertifiedGaussSlice64CPS 452 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 67).take 4) && (o == (innerGaussOddUpperCarrier68.drop 67).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierNearTop_ok :
    (buildCertifiedGaussSlice64CPS 456 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 71).take 4) && (o == (innerGaussOddUpperCarrier68.drop 71).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierSubTop_ok :
    (buildCertifiedGaussSlice64CPS 460 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 75).take 4) && (o == (innerGaussOddUpperCarrier68.drop 75).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierTop_ok :
    (buildCertifiedGaussSlice64CPS 464 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 79).take 4) && (o == (innerGaussOddUpperCarrier68.drop 79).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierApex_ok :
    (buildCertifiedGaussSlice64CPS 468 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 83).take 4) && (o == (innerGaussOddUpperCarrier68.drop 83).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierCrown_ok :
    (buildCertifiedGaussSlice64CPS 472 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 87).take 4) && (o == (innerGaussOddUpperCarrier68.drop 87).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierZenith_ok :
    (buildCertifiedGaussSlice64CPS 476 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 91).take 4) && (o == (innerGaussOddUpperCarrier68.drop 91).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierCrest_ok :
    (buildCertifiedGaussSlice64CPS 480 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 95).take 4) && (o == (innerGaussOddUpperCarrier68.drop 95).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierPeak_ok :
    (buildCertifiedGaussSlice64CPS 484 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 99).take 4) && (o == (innerGaussOddUpperCarrier68.drop 99).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierAlpha_ok :
    (buildCertifiedGaussSlice64CPS 488 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 103).take 4) && (o == (innerGaussOddUpperCarrier68.drop 103).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierBeta_ok :
    (buildCertifiedGaussSlice64CPS 492 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 107).take 4) && (o == (innerGaussOddUpperCarrier68.drop 107).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierGamma_ok :
    (buildCertifiedGaussSlice64CPS 496 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 111).take 4) && (o == (innerGaussOddUpperCarrier68.drop 111).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierDelta_ok :
    (buildCertifiedGaussSlice64CPS 500 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 115).take 4) && (o == (innerGaussOddUpperCarrier68.drop 115).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierEpsilon_ok :
    (buildCertifiedGaussSlice64CPS 504 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 119).take 4) && (o == (innerGaussOddUpperCarrier68.drop 119).take 4)) = true := by
  decide +kernel

theorem innerGaussUpperCarrierZeta_ok :
    (buildCertifiedGaussSlice64CPS 508 4 fun ok e o =>
      ok && (e == (innerGaussEvenUpperCarrier68.drop 123).take 4) && (o == (innerGaussOddUpperCarrier68.drop 123).take 4)) = true := by
  decide +kernel

end TruthMines.RealGrothendieckConstant

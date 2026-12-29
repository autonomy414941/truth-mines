module

public import TruthMines.Results.LittlewoodConjecture.Statement
import TruthMines.Results.LittlewoodConjecture.OddFibonacciStep3AndSpectrumBound

/-!
# Solution: Littlewood's Conjecture, the Uniform Littlewood Constant, and the Multiplicative Dirichlet Spectrum
-/

namespace TruthMines.Results.LittlewoodConjecture

open TruthMines.LittlewoodConjecture

public theorem uniformLittlewoodExactTwoFifthsSupremum :
    Claim.uniformLittlewoodExactTwoFifthsSupremum :=
  ⟨fun _ hQ x y =>
      ⟨uniformLittlewoodScale_le_two_fifths hQ x y,
        uniformLittlewoodScale_lt_two_fifths hQ x y⟩,
    fun _ hε => exists_uniformLittlewoodScale_gt_two_fifths_sub hε,
    uniformLittlewoodConstant_le_two_fifths,
    fun _ hc => uniformLittlewood_superlevel_empty hc⟩

public theorem uniformLittlewoodGoldenRatioBoundOnDivergentRatios :
    Claim.uniformLittlewoodGoldenRatioBoundOnDivergentRatios :=
  fun _ _ h => ⟨uniformLittlewoodConstant_le_golden_of_divergent h, goldenLittlewoodConstant_eq⟩

public theorem multiplicativeDirichletSpectrumGoldenInterval :
    Claim.multiplicativeDirichletSpectrumGoldenInterval :=
  ⟨Icc_golden_subset_multiplicativeDirichletSpectrum,
    multiplicativeDirichletSpectrum_subset_Icc,
    goldenLittlewoodConstant_mem_multiplicativeDirichletSpectrum,
    half_notMem_multiplicativeDirichletSpectrum,
    fun _ _ _ _ _ hc0 hc_hi h1 h2 =>
      exists_cantor_embedding_exact_level_and_littlewood hc0 hc_hi h1 h2⟩

public theorem uniformLittlewoodStep3AndSpectrumBound :
    Claim.uniformLittlewoodStep3AndSpectrumBound :=
  ⟨fun _ hQ x y =>
      ⟨uniformLittlewoodScale_le_5_div_13 hQ x y,
        uniformLittlewoodScale_lt_5_div_13 hQ x y⟩,
    fun _ hε => exists_uniformLittlewoodScale_gt_5_div_13_sub hε,
    fun _ hr1 hr3 _ hQ x y => uniformLittlewoodFibonacciStaircase_le_3 hr1 hr3 hQ x y,
    uniformLittlewoodConstant_le_5_div_13,
    multiplicativeDirichletSpectrum_subset_Icc_5_div_13,
    two_fifths_notMem_multiplicativeDirichletSpectrum⟩

end TruthMines.Results.LittlewoodConjecture

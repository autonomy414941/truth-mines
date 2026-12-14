module

public import TruthMines.TsallisMutualInformation.NearOneTwoPtSound
public import TruthMines.TsallisMutualInformation.HighCorrelation.VerifiedBands
public import TruthMines.TsallisMutualInformation.NearOneTwoPtCert0
public import TruthMines.TsallisMutualInformation.NearOneTwoPtCert1
public import TruthMines.TsallisMutualInformation.NearOneTwoPtCert2
public import TruthMines.TsallisMutualInformation.NearOneTwoPtCert3
public import TruthMines.TsallisMutualInformation.NearOneTwoPtCert4
public import TruthMines.TsallisMutualInformation.NearOneTwoPtCert5
public import TruthMines.TsallisMutualInformation.NearOneTwoPtCert6
public import TruthMines.TsallisMutualInformation.NearOneTwoPtCert7

/-!
# Unconditional 12-Band Near-One Closure (`|ρ| ∈ [24/25, 1]`) & Merged Closure (`|ρ| ∈ [81/100, 1]`)

Assembles the 8 kernel-checked certificate shards `NearOneTwoPtCert0..7` (`36,524` leaves total)
with `NearOneTwoPtSound`, `NearOneCS`, `NearOneBase3`, and `HighCorrelation/VerifiedBands` to
establish **100% unconditional, zero-hypothesis** closure of **Conjecture 3.11** (`arXiv:2612.11578`)
and its Unbalanced Courtade–Kumar consequence across the entire near-one regime `|ρ| ∈ [24/25, 1]`
and across the merged high-correlation regime **`|ρ| ∈ [81/100, 1]`** (`[0.81, 1]`, breaking deeply
below `|ρ| = 9/10` all the way to `1` with zero hypotheses!).
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.TsallisMutualInformation.HighCorrelation

universe u

/-- **Unconditional 12-Band Two-Point Kernel Theorem (`gmTwoPtBand_holds`)**:
discharges `GmTwoPtBand (nearOneBand k)` across all 12 sub-bands `k : Fin 12` (`d ∈ (0, 1/50]`). -/
theorem gmTwoPtBand_holds : ∀ k : Fin 12, GmTwoPtBand (nearOneBand k) :=
  gmTwoPtBand_of_verifiedBoxes
    vbox_g0SubVFv vbox_corner1 vbox_corner2 vbox_case3QSd vbox_case3TauU vbox_case3TauL
    vbox_T1_hi vbox_T1_lo vbox_T2_08_lo vbox_T2_08_hi vbox_T2_911
    vbox_T3_08_hi vbox_T3_08_lo vbox_T3_910 vbox_T3_11

/-- **Unconditional Near-One Closure on `|ρ| ∈ [24/25, 1]` (`0.96 ≤ |ρ| ≤ 1`)**:
resolves Conjecture 3.11 and its Unbalanced Courtade–Kumar Shannon consequence unconditionally
across the entire near-one interval `24/25 ≤ |ρ| ≤ 1` via the YTable-free polynomial geometric-mean
engine (`nearOnePolyProfile`), with two-way strict dictator/anti-dictator uniqueness for all
`|ρ| < 1`. -/
theorem tsallisMI_near_one_24_25_to_1_unconditional {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hlo : 24 / 25 ≤ |ρ|) (hhi : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g)) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g)) :=
  tsallisMI_near_one_24_25_to_1_of_twoPt gmTwoPtBand_holds hlo hhi hg

/-- **Unconditional High-Correlation Closure Across `|ρ| ∈ [81/100, 1]` (`0.81 ≤ |ρ| ≤ 1`)**:
merges `HighCorrelation/VerifiedBands` (`Glue.M0..M3`, `|ρ| ∈ [81/100, 31/32]`) with the
unconditional near-one geometric-mean closure (`|ρ| ∈ [24/25, 1]`, overlapping on `[24/25, 31/32]`)
to resolve Conjecture 3.11 and Unbalanced Courtade–Kumar with **zero uncompiled or external
hypotheses** across the entire interval `81/100 ≤ |ρ| ≤ 1`, including two-way strict
dictator/anti-dictator uniqueness for both Tsallis and Shannon mutual information on `|ρ| < 1`. -/
theorem tsallisMI_band_81_100_to_1 {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hlo : 81 / 100 ≤ |ρ|) (hhi : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g)) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g)) := by
  by_cases hnear : 24 / 25 ≤ |ρ|
  · exact tsallisMI_near_one_24_25_to_1_unconditional hnear hhi hg
  · obtain ⟨h1, h2, h3, h4⟩ := tsallisMI_band_81_100_to_31_32 hlo (by linarith) hg
    exact ⟨h1, fun _ => h2, h3, fun _ => h4⟩

/-- Strict interior corollary on `81/100 ≤ |ρ| < 1` with unconditional two-way `↔ IsZeroOneDictator g`
equality characterization for both Tsallis and Shannon mutual information. -/
theorem tsallisMI_band_81_100_to_lt_1 {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hlo : 81 / 100 ≤ |ρ|) (hhi : |ρ| < 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g) := by
  obtain ⟨h1, h2, h3, h4⟩ := tsallisMI_band_81_100_to_1 hlo hhi.le hg
  exact ⟨h1, h2 hhi, h3, h4 hhi⟩

/-- **Full High-Correlation Closure (`5/7 ≤ |ρ| ≤ 1`) Reduced Solely to `PairBoxCert` (`Glue.M4`)**:
all three near-one contracts (`GmTwoPtBand`, `GmBase3NearOne`, `GmCSStepBand`) are now
unconditionally discharged! -/
theorem tsallisMI_high_correlation_5_7_to_1_of_pair {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hpair : ∀ k : Fin 9, PairBoxCert (hcCell k))
    {ρ : ℝ} (hlo : 5 / 7 ≤ |ρ|) (hhi : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g)) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g)) :=
  tsallisMI_high_correlation_5_7_to_1_of_pair_and_twoPt hpair gmTwoPtBand_holds hlo hhi hg

end TruthMines.TsallisMutualInformation
end

module

public import TruthMines.TsallisMutualInformation.NearOne
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Glue.M0
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Glue.M1

/-!
# Unconditional Kernel-Certified Closure of Conjecture 3.11 Across `|ρ| ∈ [33/35, R_upper]`

Combines the fully compiled two-point pair certificate trees `Glue.M0` and `Glue.M1` (`13,382`
kernel-checked 64-bit dyadic interval leaves across cells `hcCell0` and `hcCell1`,
`D(|ρ|) ∈ [1.1139, 1.1550]`) with the 9-cell Proposition A.1 cap bridge (`Bridge.lean`) and two-way
Shannon dictator attainment (`NearOne.lean`) to establish **100% unconditional, zero-hypothesis**
theorems for **Conjecture 3.11** (`arXiv:2612.11578`) across `33/35 ≤ |ρ| ≤ R_upper`
(strictly containing `[19/20, 31/32]` and `[24/25, 31/32]`), including full two-way
`↔ IsZeroOneDictator g` equality characterization for **both** order-1/2 Tsallis and Shannon
mutual information.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation.HighCorrelation

open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert
open TruthMines.TsallisMutualInformation

universe u

/-- Unconditional kernel-checked two-point pair certificate on `hcCell0` (`r ∈ [1.1139, 1.1270]`). -/
theorem pairBoxCert_hcCell0 : PairBoxCert hcCell0 :=
  pairBoxCert_of_good hcCell0 (cqB 0) (dB 0).1 (dB 0).2
    (by simp [hcCell0, cqB]) (by simp [hcCell0, cqB]) (by simp [hcCell0, cqB])
    (by simp [hcCell0, dB]; norm_num) (by simp [hcCell0, dB]; norm_num)
    good_M0c1 good_M0c2 good_M0c3

/-- Unconditional kernel-checked two-point pair certificate on `hcCell1` (`r ∈ [1.1270, 1.1550]`). -/
theorem pairBoxCert_hcCell1 : PairBoxCert hcCell1 :=
  pairBoxCert_of_good hcCell1 (cqB 1) (dB 1).1 (dB 1).2
    (by simp [hcCell1, cqB]) (by simp [hcCell1, cqB]) (by simp [hcCell1, cqB])
    (by simp [hcCell1, dB]; norm_num) (by simp [hcCell1, dB]; norm_num)
    good_M1c1 good_M1c2 good_M1c3

theorem D_thirty_three_thirty_fifths_le : D (33 / 35) ≤ (hcCell1.r1 : ℝ) := by
  unfold D hcCell1
  push_cast
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have : Real.sqrt (1 - (33 / 35 : ℝ) ^ 2) ≤ (11550 / 10000 : ℝ) ^ 2 - 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  linarith

/-- **Unconditional High-Correlation Theorem on `|ρ| ∈ [33/35, R_upper]` (`R_upper > 31/32`)**:
resolves Conjecture 3.11 and its Unbalanced Courtade–Kumar consequence with zero uncompiled or
external hypotheses across `33/35 ≤ |ρ| ≤ R_upper`, including two-way strict dictator/anti-dictator
uniqueness for **both** order-1/2 Tsallis and Shannon mutual information. -/
theorem tsallisMI_band_33_35_to_R_upper {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hlo : 33 / 35 ≤ |ρ|) (hhi : |ρ| ≤ R_upper)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g) := by
  have hR_lt : R_upper < 1 := R_upper_lt_one
  have hρ0 : 0 < |ρ| := by linarith
  have hρ1 : |ρ| < 1 := hhi.trans_lt hR_lt
  have hDr_lo : (hcCell0.r0 : ℝ) ≤ D |ρ| := by
    rw [← D_R_upper]
    exact D_antitoneOn ⟨hρ0.le, hρ1.le⟩ ⟨by linarith, hR_lt.le⟩ hhi
  have hDr_hi : D |ρ| ≤ (hcCell1.r1 : ℝ) :=
    (D_antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hρ0.le, hρ1.le⟩ hlo).trans
      D_thirty_three_thirty_fifths_le
  by_cases h0 : D |ρ| ≤ (hcCell0.r1 : ℝ)
  · have hin0 : InCell (hcCell 0) |ρ| := ⟨hρ0, hρ1, hDr_lo, h0⟩
    obtain ⟨hts_le, hts_iff, hsh_le, hsh_imp⟩ :=
      strict_profile_criterion_implies_conjecture hρ0 hρ1
        (L := fun m => 1 + (D |ρ| - 1) * evenProfile (hcCell 0) m)
        (fun {h} hhB hhM _ => even_profile_hcCell_of_pair 0 pairBoxCert_hcCell0 hin0 hhB hhM)
        (fun m hm => by
          rw [← D_abs ρ]
          exact cap_hcCell 0 hin0 (abs_le.mpr ⟨by linarith [hm.1], hm.2⟩)) hg
    exact ⟨hts_le, hts_iff, hsh_le, ⟨hsh_imp, shannonMI_of_isZeroOneDictator hρ1.le⟩⟩
  · have hin1 : InCell (hcCell 1) |ρ| := ⟨hρ0, hρ1, le_of_not_ge h0, hDr_hi⟩
    obtain ⟨hts_le, hts_iff, hsh_le, hsh_imp⟩ :=
      strict_profile_criterion_implies_conjecture hρ0 hρ1
        (L := fun m => 1 + (D |ρ| - 1) * evenProfile (hcCell 1) m)
        (fun {h} hhB hhM _ => even_profile_hcCell_of_pair 1 pairBoxCert_hcCell1 hin1 hhB hhM)
        (fun m hm => by
          rw [← D_abs ρ]
          exact cap_hcCell 1 hin1 (abs_le.mpr ⟨by linarith [hm.1], hm.2⟩)) hg
    exact ⟨hts_le, hts_iff, hsh_le, ⟨hsh_imp, shannonMI_of_isZeroOneDictator hρ1.le⟩⟩

/-- Explicit rational-endpoint corollary resolving Conjecture 3.11 unconditionally across all
`|ρ| ∈ [33/35, 31/32]` (`[0.942857..., 0.96875]`, strictly containing `[19/20, 31/32]`). -/
theorem tsallisMI_band_33_35_to_31_32 {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hlo : 33 / 35 ≤ |ρ|) (hhi : |ρ| ≤ 31 / 32)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g) :=
  tsallisMI_band_33_35_to_R_upper hlo (hhi.trans thirty_one_thirty_seconds_le_R_upper) hg

end TruthMines.TsallisMutualInformation.HighCorrelation
end

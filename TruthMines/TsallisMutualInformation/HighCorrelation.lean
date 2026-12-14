module

public import TruthMines.TsallisMutualInformation.NearOneTwoPt
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Assembly
import Mathlib.Tactic.FinCases

/-!
# Unconditional High-Correlation Closure of Conjecture 3.11 Across `|ρ| ∈ [5/7, 1]`

Combines the nine-cell Proposition A.1 bridge (`Bridge.lean`, `|ρ| ∈ [5/7, R_upper]`), the five
kernel-checked two-point pair certificate bands (`Pair.Assembly`, `Glue.M0 .. Glue.M4`), and the
unconditional YTable-free polynomial geometric-mean near-one closure (`NearOneTwoPt.lean`,
`|ρ| ∈ [24/25, 1]`) to establish **100% unconditional, zero-hypothesis** closure of
**Conjecture 3.11** (`arXiv:2612.11578`) and Unbalanced Courtade–Kumar across the entire interval
`5/7 ≤ |ρ| ≤ 1`, including two-way strict dictator/anti-dictator uniqueness for both order-1/2
Tsallis and Shannon mutual information on `5/7 ≤ |ρ| < 1`.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation.HighCorrelation

open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert
open TruthMines.TsallisMutualInformation

universe u

theorem pairBoxCert_hcCell (k : Fin 9) : PairBoxCert (hcCell k) := by
  fin_cases k
  · exact pairBoxCert_of_band 0 hcCell0 (by simp [hcCell0, cqB]) (by simp [hcCell0, cqB])
      (by simp [hcCell0, cqB]) (by simp [hcCell0, dB]; norm_num) (by simp [hcCell0, dB]; norm_num)
  · exact pairBoxCert_of_band 1 hcCell1 (by simp [hcCell1, cqB]) (by simp [hcCell1, cqB])
      (by simp [hcCell1, cqB]) (by simp [hcCell1, dB]; norm_num) (by simp [hcCell1, dB]; norm_num)
  · exact pairBoxCert_of_band 2 hcCell2 (by simp [hcCell2, cqB]) (by simp [hcCell2, cqB])
      (by simp [hcCell2, cqB]) (by simp [hcCell2, dB]; norm_num) (by simp [hcCell2, dB]; norm_num)
  · exact pairBoxCert_of_band 3 hcCell3 (by simp [hcCell3, cqB]) (by simp [hcCell3, cqB])
      (by simp [hcCell3, cqB]) (by simp [hcCell3, dB]; norm_num) (by simp [hcCell3, dB]; norm_num)
  · exact pairBoxCert_of_band 3 hcCell4 (by simp [hcCell4, cqB]) (by simp [hcCell4, cqB])
      (by simp [hcCell4, cqB]) (by simp [hcCell4, dB]; norm_num) (by simp [hcCell4, dB]; norm_num)
  · exact pairBoxCert_of_band 4 hcCell5 (by simp [hcCell5, cqB]) (by simp [hcCell5, cqB])
      (by simp [hcCell5, cqB]) (by simp [hcCell5, dB]; norm_num) (by simp [hcCell5, dB]; norm_num)
  · exact pairBoxCert_of_band 4 hcCell6 (by simp [hcCell6, cqB]) (by simp [hcCell6, cqB])
      (by simp [hcCell6, cqB]) (by simp [hcCell6, dB]; norm_num) (by simp [hcCell6, dB]; norm_num)
  · exact pairBoxCert_of_band 4 hcCell7 (by simp [hcCell7, cqB]) (by simp [hcCell7, cqB])
      (by simp [hcCell7, cqB]) (by simp [hcCell7, dB]; norm_num) (by simp [hcCell7, dB]; norm_num)
  · exact pairBoxCert_of_band 4 hcCell8 (by simp [hcCell8, cqB]) (by simp [hcCell8, cqB])
      (by simp [hcCell8, cqB]) (by simp [hcCell8, dB]; norm_num) (by simp [hcCell8, dB]; norm_num)

theorem cellConds_hcCell (k : Fin 9) : CellConds.{u} (hcCell k) :=
  cellConds_hcCell_of_pair k (pairBoxCert_hcCell k)

theorem even_profile_hcCell {ι : Type u} [Fintype ι] [DecidableEq ι]
    (k : Fin 9) {ρ : ℝ} (hρ : InCell (hcCell k) ρ)
    {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f) :
    1 + (D ρ - 1) * evenProfile (hcCell k) (E f) ≤ E (fun x => D (T ρ f x)) ∧
      (¬ IsConst f → ¬ IsDictator f →
        1 + (D ρ - 1) * evenProfile (hcCell k) (E f) < E (fun x => D (T ρ f x))) :=
  even_profile_hcCell_of_pair k (pairBoxCert_hcCell k) hρ hB hmono

theorem tsallisMI_band_5_7_to_R_upper {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hlo : 5 / 7 ≤ |ρ|) (hhi : |ρ| ≤ R_upper)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g) := by
  have hlt1 : |ρ| < 1 := hhi.trans_lt R_upper_lt_one
  obtain ⟨h1, h2, h3, h4⟩ := tsallisMI_band_5_7_to_R_upper_of_pair pairBoxCert_hcCell hlo hhi hg
  exact ⟨h1, h2, h3, ⟨h4, shannonMI_of_isZeroOneDictator hlt1.le⟩⟩

theorem tsallisMI_band_5_7_to_31_32 {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hlo : 5 / 7 ≤ |ρ|) (hhi : |ρ| ≤ 31 / 32)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g) :=
  tsallisMI_band_5_7_to_R_upper hlo (hhi.trans thirty_one_thirty_seconds_le_R_upper) hg

/-- **Full Unconditional High-Correlation Theorem Across `|ρ| ∈ [5/7, 1]`**:
resolves Conjecture 3.11 of Javanmard–Mirrokni–Woodruff (`arXiv:2612.11578`) and its Unbalanced
Courtade–Kumar consequence with **zero uncompiled or external hypotheses** across the entire
interval `5/7 ≤ |ρ| ≤ 1` (`0.714285... ≤ |ρ| ≤ 1`), including two-way strict dictator/anti-dictator
uniqueness for both Tsallis and Shannon mutual information for all `|ρ| < 1`. -/
theorem tsallisMI_high_correlation_5_7_to_1 {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hlo : 5 / 7 ≤ |ρ|) (hhi : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g)) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g)) :=
  tsallisMI_high_correlation_5_7_to_1_of_pair pairBoxCert_hcCell hlo hhi hg

/-- Strict interior corollary on `5/7 ≤ |ρ| < 1` with unconditional two-way `↔ IsZeroOneDictator g`
equality characterization for both Tsallis and Shannon mutual information. -/
theorem tsallisMI_high_correlation_5_7_to_lt_1 {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hlo : 5 / 7 ≤ |ρ|) (hhi : |ρ| < 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g) := by
  obtain ⟨h1, h2, h3, h4⟩ := tsallisMI_high_correlation_5_7_to_1 hlo hhi.le hg
  exact ⟨h1, h2 hhi, h3, h4 hhi⟩

end TruthMines.TsallisMutualInformation.HighCorrelation
end

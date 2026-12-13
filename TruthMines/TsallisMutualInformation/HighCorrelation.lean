module

public import TruthMines.TsallisMutualInformation.HighCorrelation.Bridge
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Assembly

/-!
# Unconditional High-Correlation Closure of Conjecture 3.11 Across `|ρ| ∈ [5/7, 31/32]`

Connects `TruthMines.TsallisMutualInformation.HighCorrelation.Bridge` with the kernel-checked
two-point pair certificates (`PairBoxCert`) across bands `0..4`.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation.HighCorrelation

open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert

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
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) → IsZeroOneDictator g) :=
  tsallisMI_band_5_7_to_R_upper_of_pair pairBoxCert_hcCell hlo hhi hg

theorem tsallisMI_band_5_7_to_31_32 {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hlo : 5 / 7 ≤ |ρ|) (hhi : |ρ| ≤ 31 / 32)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) → IsZeroOneDictator g) :=
  tsallisMI_band_5_7_to_31_32_of_pair pairBoxCert_hcCell hlo hhi hg

end TruthMines.TsallisMutualInformation.HighCorrelation
end

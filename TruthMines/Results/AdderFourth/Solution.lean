module

public import TruthMines.Results.AdderFourth.Statement
import TruthMines.Results.AdderFourth.Regime1
import TruthMines.Results.AdderFourth.Regime2a
import TruthMines.Results.AdderFourth.Regime2b
import TruthMines.Results.AdderFourth.Regime2c
import TruthMines.Results.AdderFourth.Regime3

/-!
# Proofs for Gu's Conjecture 5.4 for four i.i.d. binary vector summands (`1 < a ≤ 2`)
-/

noncomputable section

namespace TruthMines.Results.AdderFourth

open Finset Function Real
open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

private theorem power_sum_lower_regime2a {n : ℕ} {a : ℝ}
    (ha_lo : (61 / 50 : ℝ) ≤ a) (ha_hi : a ≤ (4 / 3 : ℝ)) (p : Law (Word n)) :
    binPowers 4 a (1 / 2) ^ n ≤ ∑ s, mass (weights (copies p)) s ^ a := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  obtain ⟨hb, hm4, hp0⟩ := Regime2a.kernel3_bounded_regime2a v (by simp [v]; linarith) (by simp [v]; linarith)
  rw [← hva]
  exact v.kernel3.power_sum_lower_of_kernel v.a_gt_one v.a_le_two v.C_pos hb
    (v.kernel3_attains hm4 hp0) p

private theorem power_sum_lower_regime2b {n : ℕ} {a : ℝ}
    (ha_lo : (4 / 3 : ℝ) ≤ a) (ha_hi : a ≤ (3 / 2 : ℝ)) (p : Law (Word n)) :
    binPowers 4 a (1 / 2) ^ n ≤ ∑ s, mass (weights (copies p)) s ^ a := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  obtain ⟨hb, hm4, hp0⟩ := Regime2b.kernel3_bounded_regime2b v (by simp [v]; linarith) (by simp [v]; linarith)
  rw [← hva]
  exact v.kernel3.power_sum_lower_of_kernel v.a_gt_one v.a_le_two v.C_pos hb
    (v.kernel3_attains hm4 hp0) p

private theorem power_sum_lower_regime2c {n : ℕ} {a : ℝ}
    (ha_lo : (3 / 2 : ℝ) ≤ a) (ha_hi : a ≤ (17 / 10 : ℝ)) (p : Law (Word n)) :
    binPowers 4 a (1 / 2) ^ n ≤ ∑ s, mass (weights (copies p)) s ^ a := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  obtain ⟨hb, hm4, hp0⟩ := Regime2c.kernel3_bounded_regime2c v (by simp [v]; linarith) (by simp [v]; linarith)
  rw [← hva]
  exact v.kernel3.power_sum_lower_of_kernel v.a_gt_one v.a_le_two v.C_pos hb
    (v.kernel3_attains hm4 hp0) p

/-- **Sharp binomial power-sum lower bound for 4-fold integer convolution (`1 < a ≤ 2`)**. -/
public theorem power_sum_lower : Claim.power_sum_lower := by
  intro n a p ha hu
  rcases le_total a (61 / 50 : ℝ) with h1 | h1
  · exact Regime1.power_sum_lower_regime1 ha h1 p
  · rcases le_total a (4 / 3 : ℝ) with h2 | h2
    · exact power_sum_lower_regime2a h1 h2 p
    · rcases le_total a (3 / 2 : ℝ) with h3 | h3
      · exact power_sum_lower_regime2b h2 h3 p
      · rcases le_total a (17 / 10 : ℝ) with h4 | h4
        · exact power_sum_lower_regime2c h3 h4 p
        · exact Regime3.power_sum_lower_regime3 h4 hu p

/-- **Gu, Conjecture 5.4 for four i.i.d. binary vector summands (`h = 4`, `n ≥ 0`, `1 < a ≤ 2`)**. -/
public theorem uniform_maximizes : Claim.uniform_maximizes :=
  fun p ha hu => sumEntropy_le_fair_of_power_sum_lower ha (power_sum_lower p ha hu)

end TruthMines.Results.AdderFourth

end

module

public import TruthMines.AdderSquare.Square
public import TruthMines.ManyAdder.Theorem

/-!
# Gu's conjecture above order one for the sum of two identical binary word laws
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderSquare

open Finset Function Real
open scoped Classical

open ManyAdder TruthMines.Core.InformationTheory

private theorem fair_factor (a : ℝ) :
    binPowers 2 a (1/2) = (1/2:ℝ)^a + 2 * (1/4:ℝ)^a := by
  norm_num [binPowers, Fin.sum_univ_succ, bin, ways, term, Nat.choose]
  ring

theorem Param.factor (v : Param) : (v.d / v.C)^v.a = binPowers 2 v.a (1/2) := by
  have hc := v.c_pos
  have ht := v.t_pos
  have h : v.q⁻¹ * v.a = v.b := by
    have := v.pos
    unfold q a
    field_simp
  have hd : v.C ^ v.a = (1+v.c)^v.b := by
    rw [Param.C, ← rpow_mul (by positivity), h]
  have hf : (2:ℝ)^v.a = 2*v.t := by
    rw [Param.a, rpow_add (by norm_num), rpow_one, Param.t]
  have he : (1/2:ℝ)^v.a = v.c/2 := by
    rw [div_rpow (by norm_num) (by norm_num), one_rpow, hf, Param.c]
    ring
  have he' : (1/4:ℝ)^v.a = (v.c/2)^2 := by
    rw [← he, ← rpow_mul_natCast (by norm_num), mul_comm, rpow_natCast_mul (by norm_num)]
    norm_num
  rw [div_rpow v.d_pos.le v.C_pos.le, hd, Param.d,
    div_rpow (by positivity) (by norm_num), hf, fair_factor, he, he',
    show (1+v.c)^v.a = (1+v.c)*(1+v.c)^v.b by
      rw [Param.a, rpow_add (by positivity), rpow_one]]
  have hn := v.tc
  field_simp
  nlinarith [congrArg (fun x ↦ v.c*x) hn]

variable {n : ℕ} {a : ℝ}

/-- The sharp power-sum inequality for self-convolutions. -/
theorem power_sum_lower (p : Law (Word n)) (ha : 1 < a) (hu : a ≤ 2) :
    binPowers 2 a (1/2) ^ n ≤ ∑ s, mass (weights (copies p)) s ^ a := by
  let v : Param := ⟨a-1, by linarith, by linarith⟩
  have he : v.a = a := by unfold Param.a; dsimp [v]; ring
  have hd := div_pos v.d_pos v.C_pos
  have hh := rpow_le_rpow (pow_pos hd n).le (v.size_lower p) v.a_pos.le
  rw [← rpow_natCast_mul hd.le, mul_comm, rpow_mul_natCast hd.le, v.factor, v.size_power] at hh
  simpa only [abs_of_nonneg (mass_nonneg (weights_valid (copies p)) _), he] using hh

/-- Gu, Conjecture 5.4, two summands and 1 < a ≤ 2.
Both inputs are independent draws from p, an arbitrary law on binary words. -/
theorem uniform_maximizes (p : Law (Word n)) (ha : 1 < a) (hu : a ≤ 2) :
    sumEntropy a (copies p) ≤ sumEntropy a (fair 2 n) := by
  have h0 : a ≠ 0 := by linarith
  have hp := binPowers_pos 2 a (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [sumEntropy, h0, ite_false, fair_power_sum]
  exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr ha.le)
    (log_le_log (pow_pos hp _) (power_sum_lower p ha hu))

end TruthMines.AdderSquare

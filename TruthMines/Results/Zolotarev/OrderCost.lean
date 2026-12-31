module

public import TruthMines.Results.Zolotarev.Witness

/-!
# Calibrating the projected discrepancy of the diagonal examples
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Examples

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.Core.Probability.ProbabilityMixtures

variable {p : ℕ} {q : ℝ}

lemma size_upper (hp : 0 < p) : p.factorial * size p ≤ 1 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hf : (p.factorial:ℝ) ≤ (p:ℝ)^p := by exact_mod_cast Nat.factorial_le_pow p
  have hh : (2:ℝ) ≤ 2^p := le_self_pow₀ (by norm_num) hp.ne'
  unfold size
  rw [inv_pow]
  calc
    _ ≤ (p:ℝ)^p * (1 * ((p:ℝ)^p)⁻¹) := by
      exact mul_le_mul hf
        (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hh) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by field_simp

lemma size_lower (hp : 0 < p) :
    2 * (1 / (2 * Real.exp 1))^p ≤ p.factorial * size p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he := Real.pow_div_factorial_le_exp (p:ℝ) hp'.le p
  rw [show Real.exp (p:ℝ) = Real.exp 1 ^ p by rw [← Real.exp_nat_mul,mul_one]] at he
  have hb := (div_le_iff₀ (by positivity)).mp he
  unfold size
  rw [div_pow,one_pow,mul_pow,inv_pow]
  field_simp
  nlinarith

lemma normalize (hp : 0 < p) (hq : 2*(p:ℝ) ≤ q) (d : ℕ) :
    (1 / (2 * Real.exp 1) * √d)^p / p.factorial *
      (p.factorial * size p * (q/(q-p))) ^ (2*p / (2*p + d : ℝ)) ≤
      (√d)^p * size p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : 0 < q-p := by linarith
  have hq'' : 0 < q := by linarith
  have hs := size_pos hp
  have hu : p.factorial * size p * (q/(q-p)) ≤ 2 :=
    (mul_le_mul (size_upper hp) ((div_le_iff₀ hq').mpr (by linarith : q ≤ 2*(q-p)))
      (by positivity) zero_le_one).trans_eq (one_mul _)
  rw [← exponent_eq d hp]
  have hl := (Real.rpow_le_rpow (by positivity) hu (exponent_pos d p).le).trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (exponent_le d p)).trans_eq (Real.rpow_one _))
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  rw [mul_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (size_lower hp) (by positivity : 0 ≤ (√d)^p)]

end Examples

end TruthMines.Zolotarev

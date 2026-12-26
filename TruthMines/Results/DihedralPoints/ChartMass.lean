module

public import TruthMines.Results.DihedralPoints.SampleCount

/-!
# Uniform lattice error for a single multiplier
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset Real

noncomputable section

namespace DihedralPoints

variable {f : Form} {k A : ℕ} {F : O f} {X : ℝ} {i : Chart k F}

def mass (k : ℕ) (F : O f) (A : ℕ) (i : Chart k F) :=
  density (modulus k F) * ((shape f).area * (scale k F A i.1 / modulus k F)^2)

def leading (k : ℕ) (F : O f) (A : ℕ) :=
  ∑ i ∈ charts k F, mass k F A i

lemma mass_pos (hF : Admissible k F A) (hi : i ∈ charts k F) :
    0 < mass k F A i := by
  have hh := scale_pos hF ((mem_charts hF.ne_zero).mp hi).pos
  have hm := modulus_pos k hF.ne_zero
  have ha := (shape f).area_pos
  have hd := density_pos (modulus k F)
  unfold mass
  positivity

lemma leading_nonneg (hF : Admissible k F A) : 0 ≤ leading k F A :=
  sum_nonneg fun _ hi => (mass_pos hF hi).le

lemma leading_pos (hF : Admissible k F A) (hc : (charts k F).Nonempty) :
    0 < leading k F A := sum_pos (fun _ hi => mass_pos hF hi) hc

lemma chart_error (hF : Admissible k F A) (hX : 0 < X) (hi : i ∈ charts k F) :
    |(#(samples k F A X i) : ℝ) - mass k F A i * X^2| ≤
      sieveCost * (denom f F : ℝ)^2 * X^(3/2 : ℝ) := by
  let : NeZero (modulus k F) := ⟨(modulus_pos k hF.ne_zero).ne'⟩
  have hc := (mem_charts hF.ne_zero).mp hi
  have hp := scale_pos hF hc.pos
  have he := (shape f).primitive_error i.2.2 (mul_pos hp hX) hc.coprime
  rw [Real.mul_rpow hp.le hX.le,← mul_assoc sieveCost] at he
  rw [samples,mass,show density (modulus k F) *
    ((shape f).area * (scale k F A i.1 / modulus k F)^2) * X^2 =
    density (modulus k F) * ((shape f).area *
      (scale k F A i.1 * X / modulus k F)^2) by ring]
  refine he.trans ?_
  have hd : (1 : ℝ) ≤ denom f F := by exact_mod_cast denom_pos _ hF.ne_zero
  have hs := sieveCost_nonneg
  have hr := Real.rpow_le_rpow hp.le (scale_le hF hc.pos) (by norm_num : (0 : ℝ) ≤ 3/2)
  have ht := Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (3/2 : ℝ) ≤ (2 : ℕ))
  rw [Real.rpow_natCast] at ht
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr.trans ht) hs) (by positivity)

lemma all_charts_error (hF : Admissible k F A) (hX : 0 < X) :
    |(∑ i ∈ charts k F, (#(samples k F A X i) : ℝ)) - leading k F A * X^2| ≤
      4 * sieveCost * (denom f F : ℝ)^(2*k+7) * X^(3/2 : ℝ) := by
  rw [leading,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun _ hi => chart_error hF hX hi)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_charts k hF.ne_zero)
  simp only [modulus,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  have hs := sieveCost_nonneg
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  ring

end DihedralPoints

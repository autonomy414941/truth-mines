module

public import TruthMines.Results.SubWeyl.Mellin

/-!
# Entire correction from the zero frequency

The geometric ratio Z is common to the two embeddings. Subtraction after
integration by parts replaces division by 1-Z with division by the
nonzero constant twice the angular parameter. No pole is left over.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set MeasureTheory
open scoped ContDiff

def ratio (u : ℝ) (j : ℤ) (s : ℂ) := absPower (1+second u j s) u

def correction {u : ℝ} (hu : 1 < u) (j : ℤ) (s : ℂ) :=
  (ratio u j s)⁻¹ *
    (mellinInt (damp hu) (first u j s) * mellinInt (band hu) (second u j s) -
      mellinInt (band hu) (first u j s) * mellinInt (damp hu) (second u j s)) /
    (2*beta u j)

variable {u : ℝ} (hu : 1 < u) {j : ℤ}

theorem ratio_ne (u : ℝ) (j : ℤ) (s : ℂ) : ratio u j s ≠ 0 := absPower_ne _ _

include hu in
theorem ratio_norm (j : ℤ) (s : ℂ) : ‖ratio u j s‖ = u^(1-s.re) := by
  have hp := zero_lt_one.trans hu
  simp [ratio,norm_absPower _ hp.ne',abs_of_pos hp,sub_eq_add_neg]

theorem cancel_geometric (hj : j ≠ 0) (s : ℂ) :
    (1-ratio u j s)*correction hu j s =
      mellinInt (band hu) (first u j s) * mellinInt (band hu) (second u j s) := by
  have e : absPower (1+first u j s) u = ratio u j s := by
    rw [ratio,split_power,split_power 1,same_ratio hu]
  have h := band_mellin hu (first u j s)
  rw [e] at h
  have h' := band_mellin hu (second u j s)
  change (1+second u j s)*_ = -(1-(ratio u j s)⁻¹)*_ at h'
  have hb : 2*beta u j ≠ 0 := mul_ne_zero (by norm_num) (beta_nonzero hu hj)
  have hd : 2*beta u j = first u j s - second u j s := by unfold first second; ring
  rw [correction,← mul_div_assoc,div_eq_iff hb,hd]
  have hr := ratio_ne u j s
  rw [mul_assoc,← mul_assoc (1 - ratio u j s),sub_mul,one_mul,mul_inv_cancel₀ hr]
  linear_combination -mellinInt (band hu) (second u j s) * h +
    mellinInt (band hu) (first u j s) * h'

theorem diff_first (u : ℝ) (j : ℤ) : Differentiable ℂ (first u j) :=
  (differentiable_const _).sub differentiable_id

theorem diff_second (u : ℝ) (j : ℤ) : Differentiable ℂ (second u j) :=
  (differentiable_const _).sub differentiable_id

theorem diff_absPower (x : ℝ) : Differentiable ℂ (fun z => absPower z x) :=
  (differentiable_id.mul_const _).cexp

theorem diff_correction (j : ℤ) : Differentiable ℂ (correction hu j) := by
  have hZ : Differentiable ℂ (ratio u j) :=
    (diff_absPower u).comp ((differentiable_const _).add (diff_second u j))
  have hf := (band_shape hu).entire
  have hg := (damp_shape hu).entire
  have hρ := diff_first u j
  have hσ := diff_second u j
  exact ((hZ.inv (ratio_ne u j)).mul
    (((hg.comp hρ).mul (hf.comp hσ)).sub ((hf.comp hρ).mul (hg.comp hσ)))).div_const _

theorem correction_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℤ, j ≠ 0 → ∀ t : ℝ, ‖correction hu j (vertical t)‖ ≤ C := by
  let B := ∫ x, ‖mellinWindow (band hu) (-(1:ℂ)/2) x‖
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  let c := u^((1:ℝ)/2)-1
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_rpow hu (by norm_num))
  refine ⟨B*B/c+1,by positivity,fun j hj t => ?_⟩
  have hZ : c ≤ ‖1-ratio u j (vertical t)‖ := by
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) (norm_sub_norm_le _ _)
    rw [ratio_norm hu,vertical_re,norm_one,show (1:ℝ)-1/2=1/2 by norm_num]
  have ha : ‖mellinInt (band hu) (first u j (vertical t))‖ ≤ B :=
    mellinInt_bound (σ := -(1:ℂ)/2) _ (by simp; ring)
  have hb : ‖mellinInt (band hu) (second u j (vertical t))‖ ≤ B :=
    mellinInt_bound (σ := -(1:ℂ)/2) _ (by simp; ring)
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  rw [le_div_iff₀ hc,mul_comm]
  refine (mul_le_mul_of_nonneg_right hZ (norm_nonneg _)).trans ?_
  rw [← norm_mul,cancel_geometric hu hj,norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) hB


end TruthMines.Results.SubWeyl

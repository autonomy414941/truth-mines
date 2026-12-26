module

public import TruthMines.Results.TwistDivisors.Selberg.Reciprocal

/-! # The reciprocal multiplier is entire, of finite order and regular on the right -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

lemma FiniteOrder.constant (c : ℂ) : FiniteOrder (fun _ => c) := by
  refine ⟨‖c‖+1,0,by positivity,fun _ => ?_⟩
  rw [pow_zero,mul_one]
  linarith [Real.add_one_le_exp (‖c‖+1)]

lemma reciprocal_order (p : Parameter) :
    FiniteOrder (fun s => (Gamma (p.w*s+p.μ))⁻¹) := by
  let B := 1 + p.w + ‖p.μ‖
  have hp := p.pos
  have h₀ := squareMass_pos
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(2+squareMass)*B^2,2,by positivity,fun s => (inv_gamma _).trans (Real.exp_le_exp.mpr ?_)⟩
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  have h := norm_add_le ((p.w:ℂ)*s) p.μ
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at h
  unfold B
  nlinarith [norm_nonneg s,mul_nonneg (norm_nonneg s) (norm_nonneg p.μ)]

variable {Q : ℝ}

lemma inverse_cons (p : Parameter) (P : List Parameter) (s : ℂ) :
    inverse Q (p::P) s = (Gamma (p.w*s+p.μ))⁻¹ * inverse Q P s := by
  simp [inverse,mul_left_comm]

lemma inverse_order (hQ : 0 < Q) (P : List Parameter) : FiniteOrder (inverse Q P) := by
  induction P with
  | nil =>
    refine ⟨|Real.log Q|+1,1,by positivity,fun s => ?_⟩
    simp only [inverse,List.map_nil,List.prod_nil,mul_one,pow_one]
    rw [norm_cpow_eq_rpow_re_of_pos hQ,Real.rpow_def_of_pos hQ,neg_re,Real.exp_le_exp]
    have h := (le_abs_self (Real.log Q * -s.re)).trans_eq (abs_mul _ _)
    rw [abs_neg] at h
    linarith [mul_le_mul_of_nonneg_left (abs_re_le_norm s) (abs_nonneg (Real.log Q)),
      norm_nonneg s,abs_nonneg (Real.log Q)]
  | cons p P ih =>
    rw [show inverse Q (p::P) = fun s => (Gamma (p.w*s+p.μ))⁻¹ * inverse Q P s
      from funext (inverse_cons p P)]
    exact (reciprocal_order p).mul ih

lemma inverse_entire (hQ : 0 < Q) (P : List Parameter) : Differentiable ℂ (inverse Q P) := by
  induction P with
  | nil =>
    unfold inverse
    simp only [List.map_nil,List.prod_nil,mul_one]
    exact differentiable_id.neg.const_cpow (.inl (ofReal_ne_zero.mpr hQ.ne'))
  | cons p P ih =>
    rw [show inverse Q (p::P) = fun s => (Gamma (p.w*s+p.μ))⁻¹ * inverse Q P s
      from funext (inverse_cons p P)]
    exact (differentiable_one_div_Gamma.comp
      ((differentiable_id.const_mul (p.w:ℂ)).add_const p.μ)).mul ih

lemma inverse_ne (hQ : 0 < Q) (P : List Parameter) {s : ℂ} (hs : 0 < s.re) :
    inverse Q P s ≠ 0 := by
  induction P with
  | nil =>
    simp only [inverse,List.map_nil,List.prod_nil,mul_one]
    exact cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hQ.ne'))
  | cons p P ih =>
    rw [inverse_cons]
    refine mul_ne_zero (inv_ne_zero (Gamma_ne_zero_of_re_pos ?_)) ih
    simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos p.pos hs) p.shift

end TruthMines.Results.TwistDivisors.Selberg

-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticAveragedZeroMode4
public import TruthMines.Results.GL4BeyondEndoscopy.MellinKernelDecay4
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RiemannZetaVerticalBounds
public import TruthMines.Core.Combinatorics.GaussianBinomial

/-! # The exact analytic arithmetic and Gamma factors at the dual central pole

The three inverse zeta factors vanish to total order three at zero.
The three real Gamma factors can cancel this order only in the split
signature, leaving the precise coefficient -6 times the principal
local trace.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy
open TruthMines.Core.NumberTheory.Analytic (differentiable_zetaMulSubOne riemannZeta_eq_zetaMulSubOne_div
  zetaMulSubOne zetaMulSubOne_one)

open TruthMines.Core.Combinatorics.GaussianBinomial

theorem qBinom_one_choose4 (e m : ℕ) :
    qBinom e m 1=(Nat.choose (e+m) m:ℂ) := by
  induction e generalizing m with
  | zero => simp [qBinom_zero_left]
  | succ e ih =>
    induction m with
    | zero => simp [qBinom_zero_right]
    | succ m hm =>
      rw [qBinom_succ_succ,one_pow,one_mul,ih,hm,←Nat.cast_add,
        show e+1+(m+1)=e+m+1+1 by omega,
        show e+(m+1)=e+m+1 by omega,
        show e+1+m=e+m+1 by omega]
      exact_mod_cast (Nat.choose_succ_succ (e+m+1) m).symm

def zeroFreqRegZero4 (p k : ℕ) (s : ℂ) : ℂ :=
  6*((riemannZeta (2*s)*riemannZeta (3*s)*riemannZeta (4*s))/
    (zetaMulSubOne (1+s)*zetaMulSubOne (1+2*s)*zetaMulSubOne (1+3*s)))*
      qBinom k 3 ((p:ℂ)^(-s))

/-- Exact threefold regularization at every point where the normalized
denominator is nonzero and s is not zero. -/
theorem zeroFreqZeta_regularZero4 (p k : ℕ) (s : ℂ) (hs : s≠0)
    (h₁ : zetaMulSubOne (1+s)≠0) (h₂ : zetaMulSubOne (1+2*s)≠0)
    (_h₃ : zetaMulSubOne (1+3*s)≠0) :
    zeroFreqZetaSeries4 p k s=s^3*zeroFreqRegZero4 p k s := by
  have hn₁ : 1+s≠1 := by intro h; apply hs; linear_combination h
  have hn₂ : 1+2*s≠1 := by intro h; apply hs; linear_combination h/2
  have hn₃ : 1+3*s≠1 := by intro h; apply hs; linear_combination h/3
  unfold zeroFreqZetaSeries4 zeroFreqRegZero4
  rw [add_comm s 1,add_comm (2*s) 1,add_comm (3*s) 1,
    riemannZeta_eq_zetaMulSubOne_div hn₁,riemannZeta_eq_zetaMulSubOne_div hn₂,
    riemannZeta_eq_zetaMulSubOne_div hn₃]
  simp only [add_sub_cancel_left]
  field_simp [hs,h₁,h₂,_h₃]
  ring

theorem zeroFreqRegZero4_atZero (p k : ℕ) :
    zeroFreqRegZero4 p k 0= -(3/4:ℂ)*(Nat.choose (k+3) 3:ℂ) := by
  simp [zeroFreqRegZero4,zetaMulSubOne_one,riemannZeta_zero,qBinom_one_choose4]
  ring

theorem zeroFreqRegZero4_differentiableAt (p k : ℕ) (hp : p.Prime) :
    DifferentiableAt ℂ (zeroFreqRegZero4 p k) 0 := by
  have h₁ : DifferentiableAt ℂ (fun s : ℂ=>riemannZeta (2*s)) 0 :=
    ((differentiableAt_riemannZeta (by norm_num : (2:ℂ)*0≠1)).comp (0:ℂ) (by fun_prop))
  have h₂ : DifferentiableAt ℂ (fun s : ℂ=>riemannZeta (3*s)) 0 :=
    ((differentiableAt_riemannZeta (by norm_num : (3:ℂ)*0≠1)).comp (0:ℂ) (by fun_prop))
  have h₃ : DifferentiableAt ℂ (fun s : ℂ=>riemannZeta (4*s)) 0 :=
    ((differentiableAt_riemannZeta (by norm_num : (4:ℂ)*0≠1)).comp (0:ℂ) (by fun_prop))
  have hd₁ : DifferentiableAt ℂ (fun s : ℂ=>zetaMulSubOne (1+s)) 0 :=
    differentiable_zetaMulSubOne.differentiableAt.comp (0:ℂ) (by fun_prop)
  have hd₂ : DifferentiableAt ℂ (fun s : ℂ=>zetaMulSubOne (1+2*s)) 0 :=
    differentiable_zetaMulSubOne.differentiableAt.comp (0:ℂ) (by fun_prop)
  have hd₃ : DifferentiableAt ℂ (fun s : ℂ=>zetaMulSubOne (1+3*s)) 0 :=
    differentiable_zetaMulSubOne.differentiableAt.comp (0:ℂ) (by fun_prop)
  have hQ : DifferentiableAt ℂ (fun s : ℂ=>qBinom k 3 ((p:ℂ)^(-s))) 0 := by
    simp_rw [←eval_qBinomPoly]
    apply (qBinomPoly ℂ k 3).differentiable.differentiableAt.comp 0
    exact differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  exact ((((h₁.mul h₂).mul h₃).div ((hd₁.mul hd₂).mul hd₃)
    (by simp [zetaMulSubOne_one])).const_mul 6).mul hQ

def gammaScaledAtZero4 (s : ℂ) : ℂ := 2*(Real.pi:ℂ)*Complex.Gammaℝ (s+2)

theorem gammaScaledAtZero4_eq (s : ℂ) (hs : s≠0) :
    gammaScaledAtZero4 s=s*Complex.Gammaℝ s := by
  rw [gammaScaledAtZero4,Complex.Gammaℝ_add_two hs]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem gammaScaledAtZero4_zero : gammaScaledAtZero4 0=2 := by
  have h : Complex.Gammaℝ (2:ℂ)=(Real.pi:ℂ)⁻¹ := by
    rw [Complex.Gammaℝ_def]
    norm_num [Complex.Gamma_one,Complex.cpow_neg_one]
  rw [gammaScaledAtZero4,zero_add,h]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

def gammaRatioRegZero4 (r : ℕ) (s : ℂ) : ℂ :=
  (gammaScaledAtZero4 s)^(3-r)*s^r*(Complex.Gammaℝ (s+1))^r /
    quarticYunGamma r (1-s)

theorem gammaRatioRegZero4_eq (r : ℕ) (hr : r≤3) (s : ℂ) (hs : s≠0) :
    gammaRatioRegZero4 r s=s^3*(quarticYunGamma r s/quarticYunGamma r (1-s)) := by
  unfold gammaRatioRegZero4
  rw [gammaScaledAtZero4_eq s hs,mul_pow]
  have h : s^(3-r)*s^r=s^3 := by rw [←pow_add,Nat.sub_add_cancel hr]
  rw [show s^(3-r)*(Complex.Gammaℝ s)^(3-r)*s^r=
    s^(3-r)*s^r*(Complex.Gammaℝ s)^(3-r) by ring,h]
  unfold quarticYunGamma
  ring

theorem gammaRatioRegZero4_atZero (r : ℕ) :
    gammaRatioRegZero4 r 0=if r=0 then 8 else 0 := by
  by_cases hr : r=0
  · subst r
    simp [gammaRatioRegZero4,gammaScaledAtZero4_zero,quarticYunGamma,Complex.Gammaℝ_one]
    norm_num
  · simp [gammaRatioRegZero4,hr,zero_pow hr]

theorem gammaRatioRegZero4_differentiableAt (r : ℕ) :
    DifferentiableAt ℂ (gammaRatioRegZero4 r) 0 := by
  have h₁ : DifferentiableAt ℂ (gammaScaledAtZero4) 0 := by
    unfold gammaScaledAtZero4
    apply DifferentiableAt.const_mul
    exact (differentiableAt_Gammaℝ_of_re_pos (s:=(0:ℂ)+2) (by norm_num)).comp (0:ℂ) (differentiableAt_id.add (differentiableAt_const (2:ℂ)))
  have h₂ : DifferentiableAt ℂ (fun s : ℂ=>Complex.Gammaℝ (s+1)) 0 :=
    (differentiableAt_Gammaℝ_of_re_pos (s:=(0:ℂ)+1) (by norm_num)).comp (0:ℂ) (differentiableAt_id.add (differentiableAt_const (1:ℂ)))
  have h₃ : DifferentiableAt ℂ (fun s : ℂ=>(quarticYunGamma r (1-s))⁻¹) 0 :=
    (differentiable_quarticYunGamma_inv r).differentiableAt.comp (0:ℂ) (by fun_prop)
  rw [show gammaRatioRegZero4 r=(fun s : ℂ=>(gammaScaledAtZero4 s)^(3-r)*s^r*
    (Complex.Gammaℝ (s+1))^r*(quarticYunGamma r (1-s))⁻¹) from
      funext fun s=>div_eq_mul_inv _ _]
  exact (((h₁.pow (3-r)).mul (differentiableAt_id.pow r)).mul (h₂.pow r)).mul h₃

theorem zeroFrequencyDual_regularZero4 (p k r : ℕ) (hr : r≤3) (s : ℂ) (hs : s≠0)
    (h₁ : zetaMulSubOne (1+s)≠0) (h₂ : zetaMulSubOne (1+2*s)≠0)
    (h₃ : zetaMulSubOne (1+3*s)≠0) :
    zeroFreqZetaSeries4 p k s*(quarticYunGamma r s/quarticYunGamma r (1-s))=
      zeroFreqRegZero4 p k s*gammaRatioRegZero4 r s := by
  rw [zeroFreqZeta_regularZero4 p k s hs h₁ h₂ h₃,gammaRatioRegZero4_eq r hr s hs]
  ring

theorem zeroFrequencyDual_regValue4 (p k r : ℕ) :
    zeroFreqRegZero4 p k 0*gammaRatioRegZero4 r 0=
      if r=0 then -(6:ℂ)*(Nat.choose (k+3) 3:ℂ) else 0 := by
  rw [zeroFreqRegZero4_atZero,gammaRatioRegZero4_atZero]
  split_ifs <;> ring

end TruthMines.Results.GL4BeyondEndoscopy

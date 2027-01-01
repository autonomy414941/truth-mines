/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoTrajectoryContraction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # The true repeated boxcar time average

The average is the push-forward of the uniform probability on a
finite product of one long and r short intervals. Its Fourier
coefficient is the actual product of the corresponding geometric
averages; there is no spectral frequency truncation in its definition.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset Filter
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency

def boxcarCoefficient (m:ℕ)(z:ℂ):ℂ:=(∑t∈range m,z^t)/(m:ℂ)

theorem boxcarCoefficient_norm_le_one {m:ℕ}(hm:0<m){z:ℂ}(hz:‖z‖=1):
    ‖boxcarCoefficient m z‖≤1:=by
  have H:‖∑t∈range m,z^t‖≤m:=by
    calc
      _≤∑t∈range m,‖z^t‖:=norm_sum_le _ _
      _=_:=by simp [norm_pow,hz]
  unfold boxcarCoefficient
  rw [norm_div,Complex.norm_natCast]
  exact (div_le_one (by exact_mod_cast hm)).mpr H

theorem boxcarCoefficient_decay {m:ℕ}(hm:0<m){z:ℂ}(hz:‖z‖=1)(h1:z≠1):
    ‖boxcarCoefficient m z‖≤2/((m:ℝ)*‖z-1‖):=by
  have hpos:0<‖z-1‖:=norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have he:=congrArg norm (geom_sum_mul z m)
  rw [norm_mul] at he
  have H:‖z^m-1‖≤2:=(norm_sub_le _ _).trans (by norm_num [norm_pow,hz])
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  unfold boxcarCoefficient
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_div_iff₀ hmR (mul_pos hmR hpos)).mpr
  nlinarith [mul_nonneg hmR.le (sub_nonneg.mpr (he.trans_le H))]

def windowSampleSum {m k r:ℕ}(u:Fin m×(Fin r→Fin k)):ℕ:=
  u.1.val+∑i:Fin r,(u.2 i).val

theorem windowSampleSum_le {m k r:ℕ}(u:Fin m×(Fin r→Fin k)):
    windowSampleSum u≤m-1+r*(k-1):=by
  have h₁:u.1.val≤m-1:=by omega
  have h₂:∑i:Fin r,(u.2 i).val≤r*(k-1):=by
    calc
      _≤∑_i:Fin r,(k-1):=Finset.sum_le_sum (fun i _=>by have H:(u.2 i).val<k:=(u.2 i).isLt;omega)
      _=_:=by simp
  unfold windowSampleSum
  exact add_le_add h₁ h₂

def boxcarWindow (L m k r:ℕ)(t:Fin L):ℝ :=
  (∑u:Fin m×(Fin r→Fin k),if windowSampleSum u=t.val then (1:ℝ) else 0)/
    ((m:ℝ)*(k:ℝ)^r)

theorem boxcarWindow_nonneg (L m k r:ℕ)(t:Fin L):0≤boxcarWindow L m k r t:=by
  unfold boxcarWindow
  exact div_nonneg (sum_nonneg (fun _ _=>by split <;> positivity)) (by positivity)

theorem boxcarWindow_support {L m k r:ℕ}{t:Fin L}
    (ht:m-1+r*(k-1)<t.val):boxcarWindow L m k r t=0:=by
  unfold boxcarWindow
  have h:∀u:Fin m×(Fin r→Fin k),windowSampleSum u≠t.val:=fun u=>
    (ne_of_lt ((windowSampleSum_le u).trans_lt ht))
  simp [h]

theorem boxcarWindow_mass {L m k r:ℕ}(hm:0<m)(hk:0<k)(hL:m-1+r*(k-1)<L):
    ∑t:Fin L,boxcarWindow L m k r t=1:=by
  unfold boxcarWindow
  rw [←Finset.sum_div,Finset.sum_comm]
  have H(u:Fin m×(Fin r→Fin k)):
      (∑t:Fin L,if windowSampleSum u=t.val then (1:ℝ) else 0)=1:=by
    let a:Fin L:=⟨windowSampleSum u,(windowSampleSum_le u).trans_lt hL⟩
    have he:∀t:Fin L,windowSampleSum u=t.val ↔ t=a:=by
      intro t
      change a.val=t.val ↔ t=a
      exact eq_comm.trans ⟨Fin.ext,fun h=>congrArg Fin.val h⟩
    simp [he]
  simp_rw [H,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_pow]
  exact div_self (by positivity)

def windowFourier (L m k r:ℕ)(z:ℂ):ℂ:=
  ∑t:Fin L,(boxcarWindow L m k r t:ℂ)*z^t.val

theorem boxcarWindow_fourier {L m k r:ℕ}(hL:m-1+r*(k-1)<L)(z:ℂ):
    windowFourier L m k r z=boxcarCoefficient m z*(boxcarCoefficient k z)^r:=by
  unfold windowFourier boxcarWindow
  push_cast
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul,←Finset.sum_div]
  rw [Finset.sum_comm]
  have H(u:Fin m×(Fin r→Fin k)):
      (∑t:Fin L,(if windowSampleSum u=t.val then (1:ℂ) else 0)*z^t.val)=z^windowSampleSum u:=by
    let a:Fin L:=⟨windowSampleSum u,(windowSampleSum_le u).trans_lt hL⟩
    have he:∀t:Fin L,windowSampleSum u=t.val ↔ t=a:=by
      intro t;change a.val=t.val ↔ t=a
      exact eq_comm.trans ⟨Fin.ext,fun h=>congrArg Fin.val h⟩
    simp [he,a]
  simp only [ite_mul,one_mul,zero_mul] at H
  -- The finite product expands into independent samples.
  have H'(u:Fin m×(Fin r→Fin k)):
      (∑t:Fin L,(if windowSampleSum u=t.val then (1:ℂ) else 0)*z^t.val)=z^windowSampleSum u:=by
    simpa only [ite_mul,one_mul,zero_mul] using H u
  trans ((∑u:Fin m×(Fin r→Fin k),z^windowSampleSum u)/((m:ℂ)*(k:ℂ)^r))
  · congr 1
    apply Finset.sum_congr rfl
    intro u _
    calc
      _=(∑t:Fin L,(if windowSampleSum u=t.val then (1:ℂ) else 0)*z^t.val):=by
        apply Finset.sum_congr rfl
        intro t _
        by_cases he:windowSampleSum u=t.val <;> simp [he]
      _=_:=H' u
  rw [Fintype.sum_prod_type]
  simp only [windowSampleSum,pow_add,←Finset.prod_pow_eq_pow_sum,←Finset.mul_sum,←Finset.sum_mul]
  have Hprod:(∑u:Fin r→Fin k,∏i:Fin r,z^(u i).val)=(∑t:Fin k,z^t.val)^r:=by
    have H:=Finset.prod_univ_sum (fun _i:Fin r=>(univ:Finset (Fin k))) (fun _i t=>z^t.val)
    simpa using H.symm
  rw [Hprod]
  simp only [boxcarCoefficient,Fin.sum_univ_eq_sum_range]
  rw [div_pow]
  ring

theorem windowFourier_norm_le_one {L m k r:ℕ}(hm:0<m)(hk:0<k)(hL:m-1+r*(k-1)<L)
    {z:ℂ}(hz:‖z‖=1):‖windowFourier L m k r z‖≤1:=by
  rw [boxcarWindow_fourier hL,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (boxcarCoefficient_norm_le_one hk hz))).trans
    (boxcarCoefficient_norm_le_one hm hz)

def foldedFrequency (L n:ℕ):ℕ:=min n (L-n)
def frequencyRoot (L n:ℕ):ℂ:=Complex.exp (Complex.I*((2*Real.pi*(n:ℝ)/(L:ℝ):ℝ):ℂ))

theorem frequencyRoot_norm (L n:ℕ):‖frequencyRoot L n‖=1:=by
  unfold frequencyRoot
  rw [Complex.norm_exp]
  simp

theorem frequencyRoot_chord {L n:ℕ}(hn:n<L):
    4*(foldedFrequency L n:ℝ)/(L:ℝ)≤‖frequencyRoot L n-1‖:=by
  have hL:0<(L:ℝ):=by exact_mod_cast (show 0<L by omega)
  have hnR:(n:ℝ)<L:=by exact_mod_cast hn
  unfold frequencyRoot foldedFrequency
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have he:2*Real.pi*(n:ℝ)/(L:ℝ)/2=Real.pi*(n:ℝ)/(L:ℝ):=by ring
  rw [he]
  by_cases h:n≤L-n
  · rw [min_eq_left h]
    have hn2:(n:ℝ)≤L/2:=by
      have H:(2:ℝ)*(n:ℝ)≤L:=by exact_mod_cast (show 2*n≤L by omega)
      linarith
    have hp:0≤Real.pi*(n:ℝ)/(L:ℝ):=by positivity
    have hp2:Real.pi*(n:ℝ)/(L:ℝ)≤Real.pi/2:=by
      apply (div_le_iff₀ hL).mpr
      nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hn2)]
    have H:=Real.mul_le_sin hp hp2
    rw [abs_of_nonneg (by positivity [Real.sin_nonneg_of_nonneg_of_le_pi hp (hp2.trans (by linarith [Real.pi_pos]))])]
    have H':2/Real.pi*(Real.pi*(n:ℝ)/(L:ℝ))=2*(n:ℝ)/(L:ℝ):=by field_simp [Real.pi_ne_zero]
    rw [H'] at H
    calc
      _=2*(2*(n:ℝ)/L):=by ring
      _≤_:=mul_le_mul_of_nonneg_left H (by norm_num)
  · rw [min_eq_right (by omega)]
    have hn2:(L:ℝ)-(n:ℝ)≤L/2:=by
      have H:(L-n:ℕ)≤n:=by omega
      have HH:(↑(L-n):ℝ)≤n:=by exact_mod_cast H
      rw [Nat.cast_sub (by omega)] at HH
      linarith
    have hp:0≤Real.pi*((L:ℝ)-(n:ℝ))/(L:ℝ):=by positivity [sub_nonneg.mpr hnR.le]
    have hp2:Real.pi*((L:ℝ)-(n:ℝ))/(L:ℝ)≤Real.pi/2:=by
      apply (div_le_iff₀ hL).mpr
      nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hn2)]
    have he':Real.pi*(n:ℝ)/(L:ℝ)=Real.pi-Real.pi*((L:ℝ)-(n:ℝ))/(L:ℝ):=by field_simp [hL.ne'];ring
    rw [he',Real.sin_pi_sub,Nat.cast_sub (by omega)]
    have H:=Real.mul_le_sin hp hp2
    rw [abs_of_nonneg (by positivity [Real.sin_nonneg_of_nonneg_of_le_pi hp (hp2.trans (by linarith [Real.pi_pos]))])]
    have H':2/Real.pi*(Real.pi*((L:ℝ)-(n:ℝ))/(L:ℝ))=2*((L:ℝ)-(n:ℝ))/(L:ℝ):=by field_simp [Real.pi_ne_zero]
    rw [H'] at H
    calc
      _=2*(2*((L:ℝ)-(n:ℝ))/L):=by ring
      _≤_:=mul_le_mul_of_nonneg_left H (by norm_num)

theorem boxcarCoefficient_frequency_bound {L n m:ℕ}(hm:0<m)(hn:0<n)(hnL:n<L):
    ‖boxcarCoefficient m (frequencyRoot L n)‖≤(L:ℝ)/(2*(m:ℝ)*(foldedFrequency L n:ℝ)):=by
  have hfold:0<foldedFrequency L n:=by unfold foldedFrequency;omega
  have hfr:0<(foldedFrequency L n:ℝ):=by exact_mod_cast hfold
  have hL:0<(L:ℝ):=by exact_mod_cast (show 0<L by omega)
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hch:=frequencyRoot_chord hnL
  have hz:frequencyRoot L n≠1:=by
    intro he
    rw [he,sub_self,norm_zero] at hch
    linarith [div_pos (mul_pos (by norm_num:0<(4:ℝ)) hfr) hL]
  have H:=boxcarCoefficient_decay hm (frequencyRoot_norm L n) hz
  calc
    _≤2/((m:ℝ)*‖frequencyRoot L n-1‖):=H
    _≤2/((m:ℝ)*(4*(foldedFrequency L n:ℝ)/(L:ℝ))):=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hch hmR.le)
    _=_:=by field_simp [hmR.ne',hfr.ne',hL.ne'];ring

end TruthMines.Results.YangMills4DMassGap.LogFrequency
end

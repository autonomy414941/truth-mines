/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! # Periodic paired-geometric Fourier chord inequality

For a unit complex root of unity on an even period, the paired
geometric covariance has a convex Fourier profile in the real part
of the root. The three contact positions cancel exactly. Endpoint
geometric ratios zero and one are retained by polynomial continuity.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset Set
namespace TruthMines.Results.YangMills4DMassGap

def temporalFourierSum (N:ℕ)(C:ℕ→ℝ)(z:ℂ):ℝ:=
  ∑t∈range N,C t*(z^t).re

def temporalChordWeight (z:ℂ)(t:ℕ):ℝ:=
  (1+z.re)/2+(1-z.re)/2*((-1:ℂ)^t).re-(z^t).re

private theorem root_mul_conj {z:ℂ}(hz:‖z‖=1):z*star z=1:=by
  change z*(starRingEnd ℂ) z=1
  rw [Complex.mul_conj',hz]
  norm_num

private theorem root_last {z:ℂ}{N:ℕ}(hN:0<N)(hz:‖z‖=1)(hp:z^N=1):
    z^(N-1)=star z:=by
  have hn:z≠0:=by intro H;rw [H,norm_zero] at hz;norm_num at hz
  apply mul_right_cancel₀ hn
  rw [←pow_succ,show N-1+1=N by omega,hp,mul_comm,root_mul_conj hz]

private theorem paired_geom_fourier {q:ℝ}(hq:0≤q)(hq1:q<1){N:ℕ}(_hN:0<N)
    {z:ℂ}(hz:‖z‖=1)(hp:z^N=1):
    temporalFourierSum N (fun t=>q^t+q^(N-t)) z=
      (1-q^N)*(1-q^2)/(1-2*q*z.re+q^2):=by
  let u:ℂ:=q
  let A:=∑t∈range N,(u*z)^t
  let B:=∑t∈range N,z^t*u^(N-1-t)
  let d:ℝ:=1-2*q*z.re+q^2
  have hA:A*(1-u*z)=1-u^N:=by
    simpa only [A,mul_pow,hp,mul_one] using geom_sum_mul_neg (u*z) N
  have hB:B*(z-u)=1-u^N:=by simpa only [B,hp] using geom_sum₂_mul z u N
  have hprod:(A+u*B)*((1-u*z)*(z-u))=(1-u^N)*z*(1-u^2):=by
    linear_combination (z-u)*hA+u*(1-u*z)*hB
  have hz0:z≠0:=by intro H;rw [H,norm_zero] at hz;norm_num at hz
  have hc:=root_mul_conj hz
  have hfactor:(1-u*z)*(z-u)=z*(d:ℂ):=by
    calc
      _=z*(1-u*z)*(1-u*star z):=by linear_combination (u*(1-u*z))*hc
      _=z*(1-u*(z+star z)+u^2*(z*star z)):=by ring
      _=_:=by
        have hAdd:z+star z=((2*z.re:ℝ):ℂ):=Complex.add_conj z
        rw [hc,hAdd]
        dsimp [u,d];push_cast;ring
  rw [hfactor] at hprod
  have hReal:(A+u*B)*(d:ℂ)=((1-q^N)*(1-q^2):ℝ):=by
    apply mul_right_cancel₀ hz0
    calc
      _=(A+u*B)*(z*(d:ℂ)):=by ring
      _=(1-u^N)*z*(1-u^2):=hprod
      _=_:=by dsimp [u];push_cast;ring
  have hsum:A+u*B=∑t∈range N,((q^t+q^(N-t):ℝ):ℂ)*z^t:=by
    unfold A B
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun t ht=>?_
    rw [show N-t=N-1-t+1 by have:=Finset.mem_range.mp ht;omega,pow_succ]
    dsimp [u]
    push_cast
    rw [mul_pow]
    ring
  rw [hsum] at hReal
  have hre:=congrArg Complex.re hReal
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.re_sum] at hre
  have hx:|z.re|≤1:=(Complex.abs_re_le_norm z).trans_eq hz
  have hd:0<d:=by
    dsimp [d]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hq1),mul_nonneg hq (sub_nonneg.mpr (abs_le.mp hx).2)]
  exact (eq_div_iff hd.ne').mpr (by simpa only [zero_mul,sub_zero,temporalFourierSum] using hre)

private theorem paired_geom_chord {q:ℝ}(hq:0≤q)(hq1:q<1){N:ℕ}(hN:0<N)
    (he:Even N){z:ℂ}(hz:‖z‖=1)(hp:z^N=1):
    0≤∑t∈range N,(q^t+q^(N-t))*temporalChordWeight z t:=by
  have hneg:(-1:ℂ)^N=1:=he.neg_one_pow
  have hx:=abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  let a:ℝ:=(1+z.re)/2
  let b:ℝ:=(1-z.re)/2
  let U:ℝ:=1-2*q+q^2
  let V:ℝ:=1+2*q+q^2
  let d:ℝ:=1-2*q*z.re+q^2
  let C:ℝ:=(1-q^N)*(1-q^2)
  have ha:0≤a:=by dsimp [a];linarith
  have hb:0≤b:=by dsimp [b];linarith
  have hab:a+b=1:=by dsimp [a,b];ring
  have hU:0<U:=by dsimp [U];nlinarith [sq_pos_of_pos (sub_pos.mpr hq1)]
  have hV:0<V:=by dsimp [V];positivity
  have hd:d=a*U+b*V:=by dsimp [d,a,b,U,V];ring
  have hdpos:0<d:=by dsimp [d];nlinarith [hU,mul_nonneg hq (sub_nonneg.mpr hx.2)]
  have hC:0≤C:=mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hq hq1.le)) (by nlinarith)
  have hint:1/d≤a/U+b/V:=by
    rw [show a/U+b/V=(a*V+b*U)/(U*V) by field_simp]
    apply (div_le_div_iff₀ hdpos (mul_pos hU hV)).mpr
    rw [one_mul]
    have H:(a*V+b*U)*d-U*V=a*b*(U-V)^2:=by
      rw [hd]
      calc
        _=(a+b)^2*U*V-U*V+a*b*(U-V)^2:=by ring
        _=_:=by rw [hab];ring
    nlinarith only [H,mul_nonneg (mul_nonneg ha hb) (sq_nonneg (U-V))]
  have H1:=paired_geom_fourier hq hq1 hN (z:=(1:ℂ)) (by norm_num) (by simp)
  have H2:=paired_geom_fourier hq hq1 hN (z:=(-1:ℂ)) (by norm_num) hneg
  have H3:=paired_geom_fourier hq hq1 hN hz hp
  have Hsum:(∑t∈range N,(q^t+q^(N-t))*temporalChordWeight z t)=
      a*temporalFourierSum N (fun t=>q^t+q^(N-t)) 1+
      b*temporalFourierSum N (fun t=>q^t+q^(N-t)) (-1)-
      temporalFourierSum N (fun t=>q^t+q^(N-t)) z:=by
    unfold temporalFourierSum
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun t _=>?_
    simp only [temporalChordWeight,one_pow,Complex.one_re]
    dsimp [a,b];ring
  rw [Hsum,H1,H2,H3]
  simp only [Complex.one_re,Complex.neg_re,mul_one,mul_neg,sub_neg_eq_add]
  change 0≤a*(C/U)+b*(C/V)-C/d
  have H:=mul_le_mul_of_nonneg_left hint hC
  linarith only [H,show C*(1/d)=C/d by ring,show C*(a/U+b/V)=a*(C/U)+b*(C/V) by ring]

private theorem temporalChordWeight_contact {N:ℕ}(hN:4≤N)(he:Even N)
    {z:ℂ}(hz:‖z‖=1)(hp:z^N=1):
    temporalChordWeight z 0=0 ∧ temporalChordWeight z 1=0 ∧ temporalChordWeight z (N-1)=0:=by
  have H:=root_last (show 0<N by omega) hz hp
  have hm:=root_last (z:=(-1:ℂ)) (show 0<N by omega) (by norm_num) he.neg_one_pow
  constructor
  · simp [temporalChordWeight];ring
  constructor
  · simp [temporalChordWeight];ring
  · unfold temporalChordWeight
    rw [H,hm]
    simp only [Complex.star_def,Complex.conj_re,Complex.neg_re,Complex.one_re]
    ring

/-- The nonoverlapping paired-geometric kernel has a nonnegative chord
deficit. The powers are the actual finite powers, including 0^0. -/
theorem temporal_paired_geometric_chord {N:ℕ}(hN:4≤N)(he:Even N)
    {z:ℂ}(hz:‖z‖=1)(hp:z^N=1){q:ℝ}(hq:0≤q)(hq1:q≤1):
    0≤∑t∈Icc 2 (N-2),(q^(t-2)+q^(N-t-2))*temporalChordWeight z t:=by
  let F:ℝ→ℝ:=fun r=>∑t∈Icc 2 (N-2),(r^(t-2)+r^(N-t-2))*temporalChordWeight z t
  have hF:Continuous F:=by unfold F;fun_prop
  have hIn:Ioo (0:ℝ) 1⊆F ⁻¹' Ici 0:=by
    intro r hr
    have hr0:0<r:=hr.1
    have H:=paired_geom_chord hr0.le hr.2 (show 0<N by omega) he hz hp
    have hc:=temporalChordWeight_contact hN he hz hp
    have hfilter:(range N).filter (fun t=>2≤t∧t≤N-2)=Finset.Icc 2 (N-2):=by
      ext t;simp only [mem_filter,Finset.mem_range,Finset.mem_Icc];omega
    have hEq:r^2*F r=∑t∈range N,(r^t+r^(N-t))*temporalChordWeight z t:=by
      unfold F
      rw [←hfilter,mul_sum,sum_filter]
      refine sum_congr rfl fun t ht=>?_
      by_cases Ht:2≤t∧t≤N-2
      · rw [ite_eq_left Ht]
        have ht':t<N:=Finset.mem_range.mp ht
        calc
          _=(r^2*r^(t-2)+r^2*r^(N-t-2))*temporalChordWeight z t:=by ring
          _=_:=by rw [←pow_add,←pow_add,show 2+(t-2)=t by omega,
            show 2+(N-t-2)=N-t by omega]
      · rw [ite_eq_right Ht]
        have ht':t<N:=Finset.mem_range.mp ht
        have hzero:temporalChordWeight z t=0:=by
          rcases (show t=0∨t=1∨t=N-1 by omega) with h|h|h
          · rw [h];exact hc.1
          · rw [h];exact hc.2.1
          · rw [h];exact hc.2.2
        rw [hzero,mul_zero]
    change 0≤F r
    rw [←hEq] at H
    exact nonneg_of_mul_nonneg_right H (sq_pos_of_pos hr0)
  have H:=closure_minimal hIn (isClosed_Ici.preimage hF)
  rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at H
  exact H ⟨hq,hq1⟩

end TruthMines.Results.YangMills4DMassGap

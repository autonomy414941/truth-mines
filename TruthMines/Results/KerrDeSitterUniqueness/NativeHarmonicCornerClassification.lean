/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHarmonicCornerModes
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LowerLapseSine
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Pointwise classification of positive harmonic corner strips

A continuous odd circle extension suffices for Fourier uniqueness.
No smooth reflection across the Dirichlet endpoints is presumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Function MeasureTheory Complex AddCircle
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness

private instance : Fact (0<Real.pi):=⟨Real.pi_pos⟩

/-- The ordinary continuous sine system is complete on the closed
angular interval for continuous functions vanishing at its ends.
The proof uses an actual continuous odd extension on AddCircle. -/
theorem corner_dirichlet_sine_complete {f:ℝ→ℝ}(hf:Continuous f)
    (h0:f 0=0)(hL:f (Real.pi/2)=0)
    (hzero:∀k:ℕ,0<k→(∫x in (0:ℝ)..Real.pi/2,f x*Real.sin (2*(k:ℝ)*x))=0):
    ∀x∈Icc 0 (Real.pi/2),f x=0:=by
  classical
  let ℓ:=Real.pi/2
  have hℓ:0<ℓ:=by positivity
  let g:ℝ→ℂ:=(Iic (0:ℝ)).piecewise (fun x=>-(f (-x):ℂ)) (fun x=>(f x:ℂ))
  have hg:Continuous g:=Continuous.piecewise (s:=Iic (0:ℝ))
    (fun x hx=>by
      have H:x=0:=frontier_Iic_subset 0 hx
      simp [H,h0])
    (Complex.continuous_ofReal.comp (hf.comp continuous_neg)).neg
    (Complex.continuous_ofReal.comp hf)
  have hgpos(x:ℝ)(hx:0≤x):g x=(f x:ℂ):=by
    by_cases hz:x=0
    · subst x;simp [g,h0]
    · have hnp:¬x≤0:=not_le.mpr (lt_of_le_of_ne hx (Ne.symm hz))
      simp [g,hnp]
  have hgneg(x:ℝ)(hx:0≤x):g (-x)=-(f x:ℂ):=by simp [g,hx]
  have he:g (-ℓ)=g (-ℓ+Real.pi):=by
    rw [show -ℓ+Real.pi=ℓ by unfold ℓ;ring,hgneg ℓ (by positivity),hgpos ℓ (by positivity)]
    simp [ℓ,hL]
  let G:C(AddCircle Real.pi,ℂ):=⟨liftIco Real.pi (-ℓ) g,
    liftIco_continuous he hg.continuousOn⟩
  have hG(x:ℝ)(hx:x∈Icc (-ℓ) ℓ):G (x:AddCircle Real.pi)=g x:=by
    by_cases h:x=ℓ
    · subst x
      change liftIco Real.pi (-ℓ) g (ℓ:AddCircle Real.pi)=g ℓ
      have E:((ℓ:ℝ):AddCircle Real.pi)=((-ℓ:ℝ):AddCircle Real.pi):=by
        rw [←coe_add_period Real.pi (-ℓ)]
        congr 1
        unfold ℓ
        ring
      rw [E,liftIco_coe_apply (by constructor <;> linarith [Real.pi_pos] : -ℓ∈Ico (-ℓ) (-ℓ+Real.pi)),he]
      congr 1
      unfold ℓ
      ring
    · have hx':x∈Ico (-ℓ) (-ℓ+Real.pi):=⟨hx.1,by have H:=lt_of_le_of_ne hx.2 h;dsimp [ℓ] at *;linarith⟩
      change liftIco Real.pi (-ℓ) g (x:AddCircle Real.pi)=g x
      exact liftIco_coe_apply hx'
  have hSint(n:ℤ):(∫x in (0:ℝ)..ℓ,f x*Real.sin (2*(n:ℝ)*x))=0:=by
    by_cases hn:n=0
    · simp [hn]
    by_cases hp:0<n
    · have hN:0<n.natAbs:=Int.natAbs_pos.mpr hn
      have H:(n.natAbs:ℝ)=(n:ℝ):=by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (by exact_mod_cast hp)]
      simpa only [ℓ,H] using hzero n.natAbs hN
    · have hN:0<n.natAbs:=Int.natAbs_pos.mpr hn
      have hneg:n<0:=lt_of_le_of_ne (not_lt.mp hp) hn
      have H:(n:ℝ)=-(n.natAbs:ℝ):=by
        rw [Nat.cast_natAbs,Int.cast_abs,abs_of_neg (by exact_mod_cast hneg),neg_neg]
      rw [H]
      have E:(fun x=>f x*Real.sin (2*(-(n.natAbs:ℝ))*x))=fun x=> -(f x*Real.sin (2*(n.natAbs:ℝ)*x)):=by
        funext x
        rw [show 2*(-(n.natAbs:ℝ))*x= -(2*(n.natAbs:ℝ)*x) by ring,Real.sin_neg,mul_neg]
      rw [E,intervalIntegral.integral_neg,hzero n.natAbs hN,neg_zero]
  have hCoeff(n:ℤ):fourierCoeff G n=0:=by
    let F:ℝ→ℂ:=fun x=>Complex.exp ((((-2*(n:ℝ)*x):ℝ):ℂ)*Complex.I)*g x
    have hFc:Continuous F:=(Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).mul hg
    rw [fourierCoeff_eq_intervalIntegral _ _ (-ℓ)]
    have H:(∫x in -ℓ.. -ℓ+Real.pi,fourier (-n) (x:AddCircle Real.pi) • G (x:AddCircle Real.pi))=
        ∫x in -ℓ..ℓ,F x:=by
      rw [show -ℓ+Real.pi=ℓ by unfold ℓ;ring]
      apply intervalIntegral.integral_congr
      intro x hx
      have hx':x∈Icc (-ℓ) ℓ:=by simpa only [uIcc_of_le (show -ℓ≤ℓ by linarith)] using hx
      change fourier (-n) (x:AddCircle Real.pi) • G (x:AddCircle Real.pi)=F x
      rw [hG x hx',fourier_coe_apply,smul_eq_mul]
      unfold F
      congr 2
      push_cast
      field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]
    rw [H,←intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable (-ℓ) 0)
      (hFc.intervalIntegrable 0 ℓ)]
    have HE:(∫x in -ℓ..0,F x)=∫x in (0:ℝ)..ℓ,F (-x):=by
      rw [intervalIntegral.integral_comp_neg,neg_zero]
    have hFn:Continuous (fun x:ℝ=>F (-x)):=hFc.comp continuous_neg
    rw [HE,←intervalIntegral.integral_add (hFn.intervalIntegrable 0 ℓ) (hFc.intervalIntegrable 0 ℓ)]
    have EF:(∫x in (0:ℝ)..ℓ,F (-x)+F x)=
        ∫x in (0:ℝ)..ℓ,(-2:ℂ)*Complex.I*((f x*Real.sin (2*(n:ℝ)*x):ℝ):ℂ):=by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx':0≤x:=(by simpa [uIcc_of_le (by positivity:0≤ℓ)] using hx : x∈Icc 0 ℓ).1
      change F (-x)+F x=_
      dsimp only [F]
      rw [hgneg x hx',hgpos x hx',show -2*(n:ℝ)*(-x)=2*(n:ℝ)*x by ring,
        show -2*(n:ℝ)*x= -(2*(n:ℝ)*x) by ring,
        Complex.exp_mul_I,Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg,Complex.sin_neg]
      ring
    rw [EF,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,hSint,Complex.ofReal_zero,mul_zero,smul_zero]
  have hs:Summable (fourierCoeff G):=by rw [funext hCoeff];exact summable_zero
  intro x hx
  have H:=has_pointwise_sum_fourier_series_of_summable (f:=G) hs (x:AddCircle Real.pi)
  simp only [hCoeff,zero_smul] at H
  have HG:G (x:AddCircle Real.pi)=0:=H.unique hasSum_zero
  rw [hG x ⟨by linarith [hx.1,hℓ],hx.2⟩,hgpos x hx.1] at HG
  exact_mod_cast HG

private theorem corner_sine_pair_integral (k:ℕ)(hk:0<k):
    (∫θ in (0:ℝ)..Real.pi/2,Real.sin (2*θ)*Real.sin (2*(k:ℝ)*θ))=
      if k=1 then Real.pi/4 else 0:=by
  by_cases h:k=1
  · subst k
    simp only [Nat.cast_one,mul_one,ite_true,←pow_two]
    have H:=(sine_index_integrals (r:=Real.pi/2) (by positivity)).1
    have htwo:Real.pi/(Real.pi/2)=2:=by field_simp [Real.pi_ne_zero]
    rw [htwo] at H
    convert H using 1
    ring
  · rw [ite_eq_right h]
    have hk':1<k:=by omega
    have hcast:(1:ℝ)<k:=by exact_mod_cast hk'
    have Hcos (j:ℤ)(hj:j≠0):
        (∫θ in (0:ℝ)..Real.pi/2,Real.cos (2*(j:ℝ)*θ))=0:=by
      rw [intervalIntegral.integral_comp_mul_left (f:=Real.cos) (mul_ne_zero (by norm_num) (by exact_mod_cast hj)),
        mul_zero,integral_cos,show 2*(j:ℝ)*(Real.pi/2)=(j:ℝ)*Real.pi by ring,Real.sin_int_mul_pi,Real.sin_zero,sub_self,smul_zero]
    have E:(fun θ:ℝ=>Real.sin (2*θ)*Real.sin (2*(k:ℝ)*θ))=fun θ=>
        (1/2:ℝ)*(Real.cos (2*((k:ℝ)-1)*θ)-Real.cos (2*((k:ℝ)+1)*θ)):=by
      funext θ
      rw [show 2*((k:ℝ)-1)*θ=2*(k:ℝ)*θ-2*θ by ring,
        show 2*((k:ℝ)+1)*θ=2*(k:ℝ)*θ+2*θ by ring,Real.cos_sub,Real.cos_add]
      ring
    have H1:=Hcos ((k:ℤ)-1) (by omega)
    have H2:=Hcos ((k:ℤ)+1) (by omega)
    push_cast at H1 H2
    have hc1:Continuous (fun θ:ℝ=>Real.cos (2*((k:ℝ)-1)*θ)):=Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hc2:Continuous (fun θ:ℝ=>Real.cos (2*((k:ℝ)+1)*θ)):=Real.continuous_cos.comp (continuous_const.mul continuous_id)
    rw [E,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),H1,H2,sub_self,mul_zero]

/-- Every positive smooth harmonic Dirichlet density on the full
corner strip has exactly the two nonnegative first-mode terms. -/
theorem positive_harmonic_corner_classification {R:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ R)
    (h0:∀t,R (t,0)=0)(hL:∀t,R (t,Real.pi/2)=0)
    (hpos:∀t θ,θ∈Ioo 0 (Real.pi/2)→0<R (t,θ))
    (hLap:∀t θ,θ∈Ioo 0 (Real.pi/2)→lap 1 R (t,θ)=0):
    ∃A≥0,∃B≥0,0<A+B∧∀t θ,θ∈Icc 0 (Real.pi/2)→
      R (t,θ)=(A*Real.exp (2*t)+B*Real.exp (-2*t))*Real.sin (2*θ):=by
  obtain ⟨A,hA,B,hB,hP,H,hzero⟩:=positive_harmonic_corner_modes hs h0 hL hpos hLap
  refine ⟨A,hA,B,hB,hP,?_⟩
  intro t θ hθ
  let d:=harmonicCornerSineMode R 1 t
  let f:=fun x:ℝ=>R (t,x)-d*Real.sin (2*x)
  have hf:Continuous f:=(hs.continuous.comp (continuous_const.prodMk continuous_id)).sub
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hF0:f 0=0:=by simp [f,h0]
  have hFL:f (Real.pi/2)=0:=by
    unfold f
    rw [hL,show 2*(Real.pi/2)=Real.pi by ring,Real.sin_pi,mul_zero,sub_zero]
  have hc(k:ℕ)(hk:0<k):(∫x in (0:ℝ)..Real.pi/2,f x*Real.sin (2*(k:ℝ)*x))=0:=by
    let F:=fun x:ℝ=>R (t,x)*Real.sin (2*(k:ℝ)*x)
    let G:=fun x:ℝ=>Real.sin (2*x)*Real.sin (2*(k:ℝ)*x)
    have hF:Continuous F:=(hs.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hG:Continuous G:=(Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have E:(fun x=>f x*Real.sin (2*(k:ℝ)*x))=fun x=>F x-d*G x:=by
      funext x
      unfold f F G
      ring
    have hGd:Continuous (fun x=>d*G x):=continuous_const.mul hG
    rw [E,intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hGd.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
    have hG':(∫x in (0:ℝ)..Real.pi/2,G x)=if k=1 then Real.pi/4 else 0:=corner_sine_pair_integral k hk
    rw [hG']
    by_cases he:k=1
    · subst k
      simp only [ite_true]
      unfold d harmonicCornerSineMode
      change (∫x in (0:ℝ)..Real.pi/2,F x)-(4/Real.pi*(∫x in (0:ℝ)..Real.pi/2,F x))*(Real.pi/4)=0
      field_simp [Real.pi_ne_zero]
      ring
    · rw [ite_eq_right he,mul_zero,sub_zero]
      have Z:=hzero k (by omega) t
      change (4/Real.pi)*(∫x in (0:ℝ)..Real.pi/2,F x)=0 at Z
      exact (mul_eq_zero.mp Z).resolve_left (by positivity : 4/Real.pi≠0)
  have H0:=corner_dirichlet_sine_complete hf hF0 hFL hc θ hθ
  change R (t,θ)-d*Real.sin (2*θ)=0 at H0
  rw [←H t]
  exact sub_eq_zero.mp H0

end TruthMines.Results.KerrDeSitterUniqueness
end

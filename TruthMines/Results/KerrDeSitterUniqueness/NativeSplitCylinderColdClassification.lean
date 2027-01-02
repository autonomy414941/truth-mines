/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSplitCylinderODE
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # Cold branch selected by the literal split-cylinder ODE

All geometric hypotheses remain explicit: the positive transverse
profile, the polar endpoint values and slopes, the equations (9.4),
(9.6), (9.7), the signed twist jump, strict stability range and an
entire positive separated lapse. The integrated identities are
proved in the original normalization. No existence of a split
cylinder or geometric lower bound for its area is asserted.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.ColdArea

private theorem splitFTC {f g:ℝ→ℝ}
    (h:∀z∈splitPolarInterval,HasDerivAt f (g z) z)
    (hc:ContinuousOn g splitPolarInterval):
    (∫z in (-1:ℝ)..1,g z)=f 1-f (-1):=by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · simpa only [splitPolarInterval,uIcc_of_le (by norm_num:(-1:ℝ)≤1)] using h
  · exact hc.intervalIntegrable_of_Icc (by norm_num)

private theorem splitIntegral_congr {f g:ℝ→ℝ}
    (h:∀z∈splitPolarInterval,f z=g z):
    (∫z in (-1:ℝ)..1,f z)=∫z in (-1:ℝ)..1,g z:=by
  apply intervalIntegral.integral_congr
  intro z hz
  exact h z (by simpa only [splitPolarInterval,uIcc_of_le (by norm_num:(-1:ℝ)≤1)] using hz)

/-- The exact dimensionless area of any positive complete separated
cylinder satisfying the stated ODE and polar conditions lies on the
cold or ultracold branch, and satisfies the squared extremal-spin
identity. The radius parameter is the actual squared area radius. -/
theorem splitCylinder_spinPolynomial_and_branch
    {Λ R2 J C μ:ℝ}(hΛ:0<Λ)(hR:0<R2)(hL:Λ*R2<1)(hC:C≠0)
    (α f Y u:ℝ→ℝ)
    (hα:∀z∈splitPolarInterval,ContDiffAt ℝ ∞ α z)
    (hf:∀z∈splitPolarInterval,ContDiffAt ℝ ∞ f z)
    (hY:∀z∈splitPolarInterval,ContDiffAt ℝ ∞ Y z)
    (hpos:∀z∈splitPolarInterval,0<α z)
    (haEq:∀z∈splitPolarInterval,deriv (deriv α) z=C^2/(α z)^3)
    (hu:ContDiff ℝ 2 u)(hupos:∀t,0<u t)(huEq:∀t,deriv (deriv u) t=μ*u t)
    (hf0:f (-1)=0)(hf1:f 1=0)(hdf0:deriv f (-1)=2)(hdf1:deriv f 1= -2)
    (hfEq:∀z∈splitPolarInterval,deriv (deriv f) z+
      deriv (fun x=>α x^2) z/(α z^2)*deriv f z+
      (4*C^2/(α z^2)^2)*f z+2*(Λ*R2)=0)
    (hsep:∀z∈splitPolarInterval,μ*R2=
      2*C^2*f z/(α z^2)-(Λ*R2)*(α z^2)-
      deriv (fun x=>f x*deriv (fun y=>α y^2) x) z/2)
    (htwist:∀z∈splitPolarInterval,deriv Y z=2*R2*C*f z/(α z^2))
    (hjump:Y 1-Y (-1)= -8*J):
    Λ*R2∈Icc 0 criticalArea ∧ spinPolynomial (Λ*R2)=4*(Λ*J)^2:=by
  let L:=Λ*R2
  have hL0:0<L:=mul_pos hΛ hR
  have hL1:L<1:=hL
  have hμ:0≤μ:=positive_entire_second_constant_nonneg hu hupos huEq
  obtain ⟨A,B,k,hA,hk,hdet,hpoly,hder⟩:=splitCylinder_alpha_quadratic hC hα hpos haEq
  let a:ℝ→ℝ:=fun z=>α z^2
  have ha(z:ℝ)(hz:z∈splitPolarInterval):0<a z:=sq_pos_of_pos (hpos z hz)
  have hpolyA(z:ℝ)(hz:z∈splitPolarInterval):a z=A+B*z+k*z^2:=hpoly z hz
  have hderA(z:ℝ)(hz:z∈splitPolarInterval):deriv a z=B+2*k*z:=hder z hz
  have asmooth(z:ℝ)(hz:z∈splitPolarInterval):ContDiffAt ℝ ∞ a z:=(hα z hz).pow 2
  have da(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt a (deriv a z) z:=
    ((asmooth z hz).differentiableAt (by simp)).hasDerivAt
  have df(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt f (deriv f z) z:=
    ((hf z hz).differentiableAt (by simp)).hasDerivAt
  have dda(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt (deriv a) (deriv (deriv a) z) z:=
    (((asmooth z hz).derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have ddf(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt (deriv f) (deriv (deriv f) z) z:=
    (((hf z hz).derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hm:(-1:ℝ)∈splitPolarInterval:=by norm_num [splitPolarInterval]
  have h1:(1:ℝ)∈splitPolarInterval:=by norm_num [splitPolarInterval]
  let sa:ℝ→ℝ:=fun z=>f z*deriv a z
  let sf:ℝ→ℝ:=fun z=>a z*deriv f z
  have hsa(z:ℝ)(hz:z∈splitPolarInterval):
      HasDerivAt sa (deriv f z*deriv a z+f z*deriv (deriv a) z) z:=
    (df z hz).mul (dda z hz)
  have hsf(z:ℝ)(hz:z∈splitPolarInterval):
      HasDerivAt sf (deriv a z*deriv f z+a z*deriv (deriv f) z) z:=
    (da z hz).mul (ddf z hz)
  have end1:μ*R2= -L*(A+B+k)+(B+2*k):=by
    have H:=hsep 1 h1
    change μ*R2=2*C^2*f 1/a 1-L*a 1-deriv sa 1/2 at H
    rw [(hsa 1 h1).deriv,hf1,hdf1,hpolyA 1 h1,hderA 1 h1] at H
    norm_num at H ⊢
    nlinarith only [H]
  have end0:μ*R2= -L*(A-B+k)-(B-2*k):=by
    have H:=hsep (-1) hm
    change μ*R2=2*C^2*f (-1)/a (-1)-L*a (-1)-deriv sa (-1)/2 at H
    rw [(hsa (-1) hm).deriv,hf0,hdf0,hpolyA (-1) hm,hderA (-1) hm] at H
    simp [a] at H ⊢
    linarith
  have hB:B=0:=by
    have E:B*(1-L)=0:=by nlinarith only [end0,end1]
    exact (mul_eq_zero.mp E).resolve_right (sub_ne_zero.mpr hL1.ne')
  have hAk:A*k=C^2:=by rw [hB,zero_pow (by norm_num:2≠0),zero_div,sub_zero] at hdet;exact hdet
  have hpa(z:ℝ)(hz:z∈splitPolarInterval):a z=A+k*z^2:=by
    change α z^2=_
    rw [hpoly z hz,hB,zero_mul,add_zero]
  have hda(z:ℝ)(hz:z∈splitPolarInterval):deriv a z=2*k*z:=by
    change deriv (fun x=>α x^2) z=_
    rw [hder z hz,hB,zero_add]
  have hsepEnd:μ*R2=2*k-L*(A+k):=by rw [hB] at end1;linarith
  let I:=∫z in (-1:ℝ)..1,f z/a z
  have aC:ContinuousOn a splitPolarInterval:=fun z hz=>(asmooth z hz).continuousAt.continuousWithinAt
  have fC:ContinuousOn f splitPolarInterval:=fun z hz=>(hf z hz).continuousAt.continuousWithinAt
  have dsaC:ContinuousOn (deriv sa) splitPolarInterval:=by
    intro z hz
    have H:ContDiffAt ℝ ∞ sa z:=(hf z hz).mul ((asmooth z hz).derivWithin (m:=∞) (by simp))
    exact (H.derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have dsfC:ContinuousOn (deriv sf) splitPolarInterval:=by
    intro z hz
    have H:ContDiffAt ℝ ∞ sf z:=(asmooth z hz).mul ((hf z hz).derivWithin (m:=∞) (by simp))
    exact (H.derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have iI:IntervalIntegrable (fun z=>f z/a z) volume (-1) 1:=
    (fC.div aC (fun z hz=>(ha z hz).ne')).intervalIntegrable_of_Icc (by norm_num)
  have ia:IntervalIntegrable a volume (-1) 1:=aC.intervalIntegrable_of_Icc (by norm_num)
  have isa:IntervalIntegrable (deriv sa) volume (-1) 1:=dsaC.intervalIntegrable_of_Icc (by norm_num)
  have hfaInt:(∫z in (-1:ℝ)..1,a z)=2*(A+k/3):=by
    let P:ℝ→ℝ:=fun z=>A*z+k*z^3/3
    have hP(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt P (a z) z:=by
      have H:=((hasDerivAt_id z).const_mul A).add (((hasDerivAt_id z).pow 3).const_mul k |>.div_const 3)
      convert H using 1
      · funext x
        rfl
      · rw [hpa z hz]
        norm_num
        ring
    rw [splitFTC hP aC]
    unfold P
    ring
  have hsaInt:(∫z in (-1:ℝ)..1,deriv sa z)=0:=by
    rw [splitFTC (fun z hz=>(hsa z hz).differentiableAt.hasDerivAt) dsaC]
    simp [sa,hf0,hf1]
  have hsfInt:(∫z in (-1:ℝ)..1,deriv sf z)= -4*(A+k):=by
    rw [splitFTC (fun z hz=>(hsf z hz).differentiableAt.hasDerivAt) dsfC]
    unfold sf
    rw [hdf0,hdf1,hpa _ hm,hpa _ h1]
    ring
  have fEq(z:ℝ)(hz:z∈splitPolarInterval):
      deriv sf z= -(4*C^2)*(f z/a z)-2*L*a z:=by
    have E:=hfEq z hz
    change deriv (deriv f) z+deriv a z/a z*deriv f z+(4*C^2/(a z)^2)*f z+2*L=0 at E
    rw [(hsf z hz).deriv]
    have H:=congrArg (fun x:ℝ=>a z*x) E
    field_simp [(ha z hz).ne'] at H ⊢
    nlinarith only [H]
  have intfEq: C^2*I=A+k-L*(A+k/3):=by
    have H:=splitIntegral_congr fEq
    rw [hsfInt,intervalIntegral.integral_sub (iI.const_mul _) (ia.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hfaInt] at H
    change -4*(A+k)=-(4*C^2)*I-2*L*(2*(A+k/3)) at H
    linarith only [H]
  have intsep:μ*R2=C^2*I-L*(A+k/3):=by
    have H:=splitIntegral_congr (f:=fun _=>μ*R2)
      (g:=fun z=>2*C^2*(f z/a z)-L*a z-deriv sa z/2) (fun z hz=>by
        have H:=hsep z hz
        change μ*R2=2*C^2*f z/a z-L*a z-deriv sa z/2 at H
        rw [H]
        ring)
    rw [intervalIntegral.integral_const,intervalIntegral.integral_sub
      ((iI.const_mul _).sub (ia.const_mul _)) (isa.div_const _),
      intervalIntegral.integral_sub (iI.const_mul _) (ia.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div,hfaInt,hsaInt] at H
    change (1-(-1:ℝ))*(μ*R2)=2*C^2*I-L*(2*(A+k/3))-0/2 at H
    linarith only [H]
  have hrel:k*(1-L/3)=A*(1-L):=by nlinarith only [intfEq,intsep,hsepEnd]
  have hYeq(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt Y (2*R2*C*(f z/a z)) z:=by
    have H:=((hY z hz).differentiableAt (by simp)).hasDerivAt
    rw [htwist z hz] at H
    convert H using 1
    ring
  have hjumpInt:2*R2*C*I= -8*J:=by
    have H:=splitFTC hYeq (continuousOn_const.mul (fC.div aC (fun z hz=>(ha z hz).ne')))
    rw [intervalIntegral.integral_const_mul,hjump] at H
    exact H
  have hI1:C^2*I=2*A*(1-L):=by nlinarith only [intfEq,hrel]
  have hI2:C^2*I=2*k*(1-L/3):=by nlinarith only [intfEq,hrel]
  have hsq:(C^2*I)^2=4*C^2*((1-L)*(1-L/3)):=by
    calc
      _=(2*A*(1-L))*(2*k*(1-L/3)):=by rw [pow_two,←hI1,←hI2]
      _=4*(A*k)*((1-L)*(1-L/3)):=by ring
      _=_:=by rw [hAk]
  have hs:C^2*I^2=4*((1-L)*(1-L/3)):=by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hC))
    nlinarith only [hsq]
  have hsJ:4*J^2=R2^2*((1-L)*(1-L/3)):=by
    have H:=congrArg (fun x:ℝ=>x^2) hjumpInt
    have K:=congrArg (fun x:ℝ=>R2^2*x) hs
    nlinarith only [H,K]
  have hspin:spinPolynomial L=4*(Λ*J)^2:=by
    have H:=congrArg (fun x:ℝ=>Λ^2*x) hsJ
    unfold spinPolynomial L
    nlinarith only [H]
  have hnumEq:(2*k-L*(A+k))*(1-L/3)=(2*A/3)*(3-6*L+2*L^2):=by
    linear_combination (2-L)*hrel
  have hnum:0≤3-6*L+2*L^2:=by
    have H:=mul_nonneg (show 0≤2*k-L*(A+k) by rw [←hsepEnd];positivity)
      (show 0≤1-L/3 by linarith)
    rw [hnumEq] at H
    exact nonneg_of_mul_nonneg_right H (by positivity)
  have hcrit:L≤criticalArea:=by
    by_contra! hh
    rw [critical_factor] at hnum
    have H:=mul_neg_of_pos_of_neg (show 0<2*(L-criticalArea) by linarith)
      (show L-(3+Real.sqrt 3)/2<0 by linarith [Real.sqrt_nonneg 3])
    linarith
  exact ⟨⟨hL0.le,hcrit⟩,hspin⟩

/-- Strict subpeak nonzero spin removes the ultracold endpoint. The
actual dimensionless area equals the unique cold root, so its
physical area equals 4*pi times that root divided by Lambda. -/
theorem splitCylinder_exact_cold_area {Λ R2 J:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hmax:4*(Λ*J)^2<peakSpinSquared)
    (hbranch:Λ*R2∈Icc 0 criticalArea)(hspin:spinPolynomial (Λ*R2)=4*(Λ*J)^2):
    ∃l, l∈Ioo 0 criticalArea∧spinPolynomial l=4*(Λ*J)^2∧
      Λ*R2=l∧4*Real.pi*R2=4*Real.pi*l/Λ∧
      (∀x∈Icc 0 criticalArea,spinPolynomial x=4*(Λ*J)^2→x=l):=by
  have hj:0<4*(Λ*J)^2:=mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hΛ.ne' hJ))
  obtain ⟨l,v,hl,_,el,_,_,huniq,_⟩:=cold_nariai_roots hj hmax
  have e:=huniq _ hbranch hspin
  refine ⟨l,hl,el,e,?_,huniq⟩
  rw [←e]
  field_simp [hΛ.ne']

end TruthMines.Results.KerrDeSitterUniqueness.ColdArea
end

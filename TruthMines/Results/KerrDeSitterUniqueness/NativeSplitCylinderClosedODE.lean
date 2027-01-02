/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSplitCylinderODE
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # The literal interior split-cylinder equations on the closed poles

The signed twist flux is constant only where the axial coefficient
is positive. Its nonsingular differentiated-twist identity extends
to the genuine smooth polar profiles. The transverse equations then
extend in the same manner. The actual positive Jacobi lapse permits
the constant test by a direct ordinary integral; nonzero spin gives
a strict positive term. No strict-stability or global geometry
assumption is used, and the geometric derivation of the interior
equations is not asserted here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set MeasureTheory
open scoped ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.ColdArea

local notation "K" => splitPolarInterval
local notation "I" => Ioo (-1:ℝ) 1

private theorem interior_eq_closed {f g:ℝ→ℝ}(hf:ContinuousOn f K)(hg:ContinuousOn g K)
    (he:∀z∈I,f z=g z):∀z∈K,f z=g z:=by
  have H:EqOn f g I:=he
  exact H.of_subset_closure hf hg Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)];rfl)

private theorem closedFTC {f g:ℝ→ℝ}(h:∀z∈K,HasDerivAt f (g z) z)
    (hc:ContinuousOn g K):(∫z in (-1:ℝ)..1,g z)=f 1-f (-1):=by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · simpa only [splitPolarInterval,uIcc_of_le (by norm_num:(-1:ℝ)≤1)] using h
  · exact hc.intervalIntegrable_of_Icc (by norm_num)

/-- The true signed flux (9.4) is obtained on the positive interior.
Only its nonsingular twist identity is continued to the two poles.
The actual twist jump forces the signed flux constant to be nonzero. -/
theorem splitCylinder_flux_closed {R2 J:ℝ}(hR:0<R2)(hJ:J≠0)
    (α f Y:ℝ→ℝ)
    (hα:∀z∈K,ContDiffAt ℝ ∞ α z)(hf:∀z∈K,ContDiffAt ℝ ∞ f z)
    (hY:∀z∈K,ContDiffAt ℝ ∞ Y z)
    (hp:∀z∈K,0<α z)(hfp:∀z∈I,0<f z)
    (hflux:∀z∈I,deriv (fun x=>α x^2*deriv Y x/f x) z=0)
    (hjump:Y 1-Y (-1)= -8*J):
    ∃C:ℝ,C≠0∧(∀z∈K,deriv Y z=2*R2*C*f z/(α z^2))∧
      2*R2*C*(∫z in (-1:ℝ)..1,f z/(α z^2))= -8*J:=by
  let g:=fun x=>α x^2*deriv Y x/f x
  let C:=g 0/(2*R2)
  have gs(z:ℝ)(hz:z∈I):ContDiffAt ℝ ∞ g z:=
    (((hα z (Ioo_subset_Icc_self hz)).pow 2).mul
      ((hY z (Ioo_subset_Icc_self hz)).derivWithin (m:=∞) (by simp))).div
        (hf z (Ioo_subset_Icc_self hz)) (hfp z hz).ne'
  have g0:(0:ℝ)∈I:=by norm_num
  have eq(z:ℝ)(hz:z∈I):g z=g 0:=by
    have H:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=I) (C:=0) (f:=g)
      (fun x hx=>(gs x hx).differentiableAt (by simp))
      (fun x hx=>by rw [hflux x hx,norm_zero]) (convex_Ioo _ _) g0 hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using H) (norm_nonneg _)))
  have tw(z:ℝ)(hz:z∈I):deriv Y z=2*R2*C*f z/(α z^2):=by
    have pp:=hp z (Ioo_subset_Icc_self hz)
    calc
      deriv Y z=g z*f z/(α z^2):=by
        unfold g
        field_simp [(hfp z hz).ne',pp.ne']
      _=2*R2*C*f z/(α z^2):=by
        rw [eq z hz]
        unfold C
        field_simp [hR.ne']
  have ac:ContinuousOn α K:=fun z hz=>(hα z hz).continuousAt.continuousWithinAt
  have fc:ContinuousOn f K:=fun z hz=>(hf z hz).continuousAt.continuousWithinAt
  have yc:ContinuousOn (deriv Y) K:=fun z hz=>
    ((hY z hz).derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have ac2:ContinuousOn (fun z=>α z^2) K:=ac.pow 2
  have ia:ContinuousOn (fun z=>f z/(α z^2)) K:=fc.div ac2 (fun z hz=>pow_ne_zero 2 (hp z hz).ne')
  have twc:ContinuousOn (fun z=>2*R2*C*f z/(α z^2)) K:=
    (continuousOn_const.mul fc).div ac2 (fun z hz=>pow_ne_zero 2 (hp z hz).ne')
  have twcl:=interior_eq_closed yc twc tw
  have Yd(z:ℝ)(hz:z∈K):HasDerivAt Y (2*R2*C*(f z/(α z^2))) z:=by
    have H:=((hY z hz).differentiableAt (by simp)).hasDerivAt
    rw [twcl z hz] at H
    convert H using 1
    ring
  have E:=closedFTC Yd (continuousOn_const.mul ia)
  rw [intervalIntegral.integral_const_mul,hjump] at E
  refine ⟨C,?_,twcl,E⟩
  intro hC
  rw [hC,mul_zero,zero_mul] at E
  exact hJ (by linarith)

section Transverse
variable {Λ R2 J μ:ℝ}{α f Y:ℝ→ℝ}
local notation "L" => (Λ*R2)
local notation "a" => (fun z=>α z^2)

/-- The exact nonsingular closed equations used by the split-cylinder
classifier, together with the strict dimensionless area restriction.
Strictness follows from the positive Jacobi lapse by actual FTC
and the positive ordinary twist integral, not strict stability. -/
theorem splitCylinder_close_transverse_equations
    (hR:0<R2)(hJ:J≠0)
    (hα:∀z∈K,ContDiffAt ℝ ∞ α z)(hf:∀z∈K,ContDiffAt ℝ ∞ f z)
    (hY:∀z∈K,ContDiffAt ℝ ∞ Y z)
    (hp:∀z∈K,0<α z)(hfp:∀z∈I,0<f z)
    (hf0:f (-1)=0)(hf1:f 1=0)(hdf0:deriv f (-1)=2)(hdf1:deriv f 1= -2)
    (hjump:Y 1-Y (-1)= -8*J)
    (hflux:∀z∈I,deriv (fun x=>α x^2*deriv Y x/f x) z=0)
    (hrawα:∀z∈I,deriv (deriv α) z/α z=(deriv Y z)^2/(4*R2^2*(f z)^2))
    (hrawmer:∀z∈I,(f z*deriv (deriv α) z+deriv f z*deriv α z/2)/α z=
      -deriv (deriv f) z/4-L/2)
    (hrawsep:∀z∈I,μ*R2=(deriv Y z)^2*α z^2/(2*R2^2*f z)-L*(α z^2)-
      deriv (fun x=>f x*deriv a x) z/2):
    ∃C:ℝ,C≠0∧L<1∧
      (∀z∈K,deriv (deriv α) z=C^2/(α z)^3)∧
      (∀z∈K,deriv (deriv f) z+deriv a z/(α z^2)*deriv f z+
        (4*C^2/(α z^2)^2)*f z+2*L=0)∧
      (∀z∈K,μ*R2=2*C^2*f z/(α z^2)-L*(α z^2)-
        deriv (fun x=>f x*deriv a x) z/2)∧
      (∀z∈K,deriv Y z=2*R2*C*f z/(α z^2)):=by
  obtain ⟨C,hC,tw,_⟩:=splitCylinder_flux_closed hR hJ α f Y hα hf hY hp hfp hflux hjump
  have ac:ContinuousOn α K:=fun z hz=>(hα z hz).continuousAt.continuousWithinAt
  have fc:ContinuousOn f K:=fun z hz=>(hf z hz).continuousAt.continuousWithinAt
  have as'(z:ℝ)(hz:z∈K):ContDiffAt ℝ ∞ (deriv α) z:=(hα z hz).derivWithin (m:=∞) (by simp)
  have fs'(z:ℝ)(hz:z∈K):ContDiffAt ℝ ∞ (deriv f) z:=(hf z hz).derivWithin (m:=∞) (by simp)
  have ac':ContinuousOn (deriv α) K:=fun z hz=>(as' z hz).continuousAt.continuousWithinAt
  have fc':ContinuousOn (deriv f) K:=fun z hz=>(fs' z hz).continuousAt.continuousWithinAt
  have ac'':ContinuousOn (deriv (deriv α)) K:=fun z hz=>
    ((as' z hz).derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have fc'':ContinuousOn (deriv (deriv f)) K:=fun z hz=>
    ((fs' z hz).derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have ap(z:ℝ)(hz:z∈K):0<a z:=sq_pos_of_pos (hp z hz)
  have ac2:ContinuousOn a K:=ac.pow 2
  have asmooth(z:ℝ)(hz:z∈K):ContDiffAt ℝ ∞ a z:=(hα z hz).pow 2
  have ac2':ContinuousOn (deriv a) K:=fun z hz=>
    ((asmooth z hz).derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have adev(z:ℝ)(hz:z∈K):deriv a z=2*α z*deriv α z:=by
    have H:=(((hα z hz).differentiableAt (by simp)).hasDerivAt).pow 2
    convert H.deriv using 1
    simp
  have Aeq(z:ℝ)(hz:z∈K):deriv (deriv α) z=C^2/(α z)^3:=by
    apply interior_eq_closed ac''
      (continuousOn_const.div (ac.pow 3) (fun z hz=>pow_ne_zero 3 (hp z hz).ne')) _ z hz
    intro x hx
    have hk:=Ioo_subset_Icc_self hx
    calc
      deriv (deriv α) x=α x*(deriv (deriv α) x/α x):=by field_simp [(hp x hk).ne']
      _=α x*((deriv Y x)^2/(4*R2^2*(f x)^2)):=by rw [hrawα x hx]
      _=C^2/(α x)^3:=by
        rw [tw x hk]
        field_simp [hR.ne',(hfp x hx).ne',(hp x hk).ne']
        ring
  have ftermC:ContinuousOn (fun z=>deriv (deriv f) z+deriv a z/(α z^2)*deriv f z+
      (4*C^2/(α z^2)^2)*f z+2*L) K:=
    ((fc''.add ((ac2'.div ac2 (fun z hz=>(ap z hz).ne')).mul fc')).add
      ((continuousOn_const.div (ac2.pow 2) (fun z hz=>pow_ne_zero 2 (ap z hz).ne')).mul fc)).add continuousOn_const
  have Feq(z:ℝ)(hz:z∈K):deriv (deriv f) z+deriv a z/(α z^2)*deriv f z+
      (4*C^2/(α z^2)^2)*f z+2*L=0:=by
    apply interior_eq_closed ftermC continuousOn_const _ z hz
    intro x hx
    have hk:=Ioo_subset_Icc_self hx
    have E:(f x*deriv (deriv α) x+deriv f x*deriv α x/2)/α x=
        (C^2/(α x^2)^2)*f x+(deriv a x/(α x^2)*deriv f x)/4:=by
      rw [Aeq x hk,adev x hk]
      field_simp [(hp x hk).ne']
      ring
    rw [hrawmer x hx] at E
    linear_combination -4*E
  let sa:=fun x=>f x*deriv a x
  have saC:ContinuousOn (deriv sa) K:=by
    intro z hz
    have A:ContDiffAt ℝ ∞ sa z:=(hf z hz).mul ((asmooth z hz).derivWithin (m:=∞) (by simp))
    exact (A.derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have pc:ContinuousOn (fun z=>2*C^2*f z/(α z^2)-L*(α z^2)-deriv sa z/2) K:=
    (((continuousOn_const.mul fc).div ac2 (fun z hz=>(ap z hz).ne')).sub
      (continuousOn_const.mul ac2)).sub (saC.div_const 2)
  have Seq(z:ℝ)(hz:z∈K):μ*R2=2*C^2*f z/(α z^2)-L*(α z^2)-deriv sa z/2:=by
    apply interior_eq_closed continuousOn_const pc _ z hz
    intro x hx
    have hk:=Ioo_subset_Icc_self hx
    have E:(deriv Y x)^2*α x^2/(2*R2^2*f x)=2*C^2*f x/(α x^2):=by
      rw [tw x hk]
      field_simp [hR.ne',(hfp x hx).ne',(hp x hk).ne']
    rw [hrawsep x hx,E]
  -- The constant Jacobi test in ordinary area coordinates, after
  -- the nonzero flux has removed every singular polar quotient.
  let q:=fun x=>f x*deriv α x/α x
  let B:=fun x=>C^2*f x/(α x)^4
  let E:=fun x=>f x*(deriv α x/α x)^2
  let P:=fun x=>q x+deriv f x/2+L*x
  have Bc:ContinuousOn B K:=(continuousOn_const.mul fc).div (ac.pow 4)
    (fun z hz=>pow_ne_zero 4 (hp z hz).ne')
  have Ec:ContinuousOn E K:=fc.mul ((ac'.div ac (fun z hz=>(hp z hz).ne')).pow 2)
  have Pd(z:ℝ)(hz:z∈K):HasDerivAt P (-(B z+E z)) z:=by
    have ad:=((hα z hz).differentiableAt (by simp)).hasDerivAt
    have fd:=((hf z hz).differentiableAt (by simp)).hasDerivAt
    have add:=((as' z hz).differentiableAt (by simp)).hasDerivAt
    have fdd:=((fs' z hz).differentiableAt (by simp)).hasDerivAt
    have qd:HasDerivAt q ((deriv f z*deriv α z+f z*deriv (deriv α) z)/α z-
        f z*(deriv α z/α z)^2) z:=by
      have H:=(fd.mul add).div ad (hp z hz).ne'
      convert H using 1
      simp only [Pi.mul_apply]
      field_simp [(hp z hz).ne']
    have H:=(qd.add (fdd.div_const 2)).add ((hasDerivAt_id z).const_mul L)
    have S:(deriv f z*deriv α z+f z*deriv (deriv α) z)/α z=
        (deriv a z/(α z^2)*deriv f z)/2+B z:=by
      rw [Aeq z hz,adev z hz]
      unfold B
      field_simp [(hp z hz).ne']
    have T:(4*C^2/(α z^2)^2)*f z=4*B z:=by
      unfold B
      field_simp [(hp z hz).ne']
    have Hf:=Feq z hz
    rw [T] at Hf
    convert H using 1
    · funext x
      rfl
    · rw [S]
      dsimp [E]
      linarith only [Hf]
  have iB:IntervalIntegrable B volume (-1) 1:=Bc.intervalIntegrable_of_Icc (by norm_num)
  have iE:IntervalIntegrable E volume (-1) 1:=Ec.intervalIntegrable_of_Icc (by norm_num)
  have eq:=closedFTC Pd (Bc.add Ec).neg
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add iB iE] at eq
  have P0:P (-1)=1-L:=by simp [P,q,hf0,hdf0];ring
  have P1:P 1= -1+L:=by simp [P,q,hf1,hdf1]
  rw [P0,P1] at eq
  have Bpos:0<∫z in (-1:ℝ)..1,B z:=by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on iB _ (by norm_num)
    intro z hz
    exact div_pos (mul_pos (sq_pos_of_ne_zero hC) (hfp z hz))
      (pow_pos (hp z (Ioo_subset_Icc_self hz)) 4)
  have fn(z:ℝ)(hz:z∈K):0≤f z:=by
    rcases eq_or_lt_of_le hz.1 with h|h
    · rw [←h,hf0]
    rcases eq_or_lt_of_le hz.2 with h'|h'
    · rw [h',hf1]
    exact (hfp z ⟨h,h'⟩).le
  have Enn:0≤∫z in (-1:ℝ)..1,E z:=
    intervalIntegral.integral_nonneg (by norm_num) (fun z hz=>mul_nonneg (fn z hz) (sq_nonneg _))
  have hL:L<1:=by linarith only [eq,Bpos,Enn]
  exact ⟨C,hC,hL,Aeq,Feq,Seq,tw⟩

end Transverse
end TruthMines.Results.KerrDeSitterUniqueness.ColdArea
end

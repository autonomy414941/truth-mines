/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldRectangleIntegration
import Mathlib.Tactic

/-! Strictness at the ultracold endpoint uses the true positive
interior area density, not a classification hypothesis. Its weighted
Dirichlet equation with the comparison conformal factor cannot have
two nondegenerate horizons. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison

variable (S:Space)
def areaρ (p:OrbitPlane):ℝ:=S.U p*S.V p
theorem areaρ_smooth:ContDiff ℝ ∞ (areaρ S):=(U_smooth S).mul (V_smooth S)
theorem areaρ_x_ends (y:ℝ):areaρ S (0,y)=0 ∧ areaρ S (π,y)=0:=by
  simp [areaρ,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U]
theorem areaρ_y_ends (x:ℝ):areaρ S (x,0)=0 ∧ areaρ S (x,π)=0:=by
  simp [areaρ,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
theorem areaρ_nn (p:OrbitPlane)(hp:p∈closedOrbitRect2):0≤areaρ S p:=by
  have u:0≤S.U p:=mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hp.1.1 hp.1.2) (uProfile_pos S p).le
  have v:0≤S.V p:=mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2) (vProfile_pos S p).le
  exact mul_nonneg u v
theorem areaρ_pos (p:OrbitPlane)(hp:p∈Exterior):0<areaρ S p:=mul_pos (U_pos S hp) (V_pos S hp)

variable (C:RefClock)(T0:GlobalTwist S)
theorem y_integral_IBP (x:ℝ):
    (∫ y in (0:ℝ)..π,W C y*orbD 1 (orbD 1 (areaρ S)) (x,y))=
      ∫ y in (0:ℝ)..π,deriv (deriv (W C)) y*areaρ S (x,y):=by
  let F:=fun y=>W C y*orbD 1 (areaρ S) (x,y)-deriv (W C) y*areaρ S (x,y)
  let h:=areaρ_smooth S
  have dr(y:ℝ):HasDerivAt F (W C y*orbD 1 (orbD 1 (areaρ S)) (x,y)-
      deriv (deriv (W C)) y*areaρ S (x,y)) y:=by
    have dw:=((W_smooth C).differentiable (by simp) y).hasDerivAt
    have dW:=((contDiff_infty_iff_deriv.mp (W_smooth C)).2.differentiable (by simp) y).hasDerivAt
    convert (dw.mul (sliceY_hasDeriv (orbD_smooth h 1) x y)).sub (dW.mul (sliceY_hasDeriv h x y)) using 1
    ring
  have fc:Continuous F:=by
    have w:Continuous (W C):=(W_smooth C).continuous
    have dw:Continuous (deriv (W C)):=(contDiff_infty_iff_deriv.mp (W_smooth C)).2.continuous
    have r:Continuous (fun y=>areaρ S (x,y)):=h.continuous.comp (continuous_const.prodMk continuous_id)
    have rd:Continuous (fun y=>orbD 1 (areaρ S) (x,y)):=(orbD_smooth h 1).continuous.comp (continuous_const.prodMk continuous_id)
    exact (w.mul rd).sub (dw.mul r)
  have a:Continuous (fun y=>W C y*orbD 1 (orbD 1 (areaρ S)) (x,y)):=
    (W_smooth C).continuous.mul ((orbD_smooth (orbD_smooth h 1) 1).continuous.comp (continuous_const.prodMk continuous_id))
  have b:Continuous (fun y=>deriv (deriv (W C)) y*areaρ S (x,y)):=
    (((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (W_smooth C)).2).2).continuous).mul
      (h.continuous.comp (continuous_const.prodMk continuous_id))
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le fc.continuousOn
    (fun y _=>dr y) ((a.sub b).intervalIntegrable 0 π)
  unfold F at e
  rw [(W_ends C).1,(W_ends C).2,(areaρ_y_ends S x).1,(areaρ_y_ends S x).2] at e
  simp only [zero_mul,mul_zero,sub_zero] at e
  rw [intervalIntegral.integral_sub (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)] at e
  linarith

theorem x_integral_IBP (y:ℝ):
    (∫ x in (0:ℝ)..π,sin x*orbD 0 (orbD 0 (areaρ S)) (x,y))=
      -∫ x in (0:ℝ)..π,sin x*areaρ S (x,y):=by
  let F:=fun x=>sin x*orbD 0 (areaρ S) (x,y)-cos x*areaρ S (x,y)
  let h:=areaρ_smooth S
  have dr(x:ℝ):HasDerivAt F (sin x*orbD 0 (orbD 0 (areaρ S)) (x,y)+sin x*areaρ S (x,y)) x:=by
    convert ((hasDerivAt_sin x).mul (sliceX_hasDeriv (orbD_smooth h 0) x y)).sub
      ((hasDerivAt_cos x).mul (sliceX_hasDeriv h x y)) using 1
    ring
  have rc:Continuous (fun x=>areaρ S (x,y)):=h.continuous.comp (continuous_id.prodMk continuous_const)
  have rd:Continuous (fun x=>orbD 0 (areaρ S) (x,y)):=(orbD_smooth h 0).continuous.comp (continuous_id.prodMk continuous_const)
  have fc:Continuous F:=(continuous_sin.mul rd).sub (continuous_cos.mul rc)
  have a:Continuous (fun x=>sin x*orbD 0 (orbD 0 (areaρ S)) (x,y)):=
    continuous_sin.mul ((orbD_smooth (orbD_smooth h 0) 0).continuous.comp (continuous_id.prodMk continuous_const))
  have b:Continuous (fun x=>sin x*areaρ S (x,y)):=continuous_sin.mul rc
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le fc.continuousOn
    (fun x _=>dr x) ((a.add b).intervalIntegrable 0 π)
  unfold F at e
  rw [sin_zero,sin_pi,(areaρ_x_ends S y).1,(areaρ_x_ends S y).2] at e
  simp only [zero_mul,mul_zero,sub_zero] at e
  rw [intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)] at e
  linarith

include T0 in
theorem equality_slice_integral (hA:∀p∈Exterior,deltaA S C p=0)(x:ℝ)(hx:x∈Ioo 0 π):
    (∫ y in (0:ℝ)..π,W C y*orbD 0 (orbD 0 (areaρ S)) (x,y))=0:=by
  let F:=fun y=>S.μ⁻¹^2*W C y*orbD 0 (orbD 0 (areaρ S)) (x,y)+
    W C y*orbD 1 (orbD 1 (areaρ S)) (x,y)-deriv (deriv (W C)) y*areaρ S (x,y)
  have H:EqOn F (fun _=>0) (Ioo 0 π):=by
    intro y hy
    have p:(x,y)∈Exterior:=⟨hx,hy⟩
    have e:conformalLaplacian S.μ (areaρ S) (x,y)= -2*S.Λ*Real.exp (2*S.a (x,y))*areaρ S (x,y):=by
      unfold areaρ
      linear_combination (actual_routhian S T0 (x,y) p).2
    have h:=hA (x,y) p
    unfold deltaA at h
    have aeq:S.a (x,y)=refa C S.Λ y:=sub_eq_zero.mp h
    rw [aeq,show 2*refa C S.Λ y=refa C S.Λ y+refa C S.Λ y by ring,
      exp_add,exp_refa C S.Λ S.Λ_pos] at e
    change S.μ⁻¹^2*orbD 0 (orbD 0 (areaρ S)) (x,y)+orbD 1 (orbD 1 (areaρ S)) (x,y)=_ at e
    unfold F
    rw [W_equation C S.Λ S.Λ_pos hy]
    linear_combination W C y*e
  have r0:Continuous (fun y=>areaρ S (x,y)):=(areaρ_smooth S).continuous.comp (continuous_const.prodMk continuous_id)
  have rx:Continuous (fun y=>orbD 0 (orbD 0 (areaρ S)) (x,y)):=
    (orbD_smooth (orbD_smooth (areaρ_smooth S) 0) 0).continuous.comp (continuous_const.prodMk continuous_id)
  have ry:Continuous (fun y=>orbD 1 (orbD 1 (areaρ S)) (x,y)):=
    (orbD_smooth (orbD_smooth (areaρ_smooth S) 1) 1).continuous.comp (continuous_const.prodMk continuous_id)
  have w:Continuous (W C):=(W_smooth C).continuous
  have wd:Continuous (deriv (deriv (W C))):=(contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp (W_smooth C)).2).2.continuous
  have h1:Continuous (fun y=>S.μ⁻¹^2*W C y*orbD 0 (orbD 0 (areaρ S)) (x,y)):=
    (continuous_const.mul w).mul rx
  have h2:Continuous (fun y=>W C y*orbD 1 (orbD 1 (areaρ S)) (x,y)):=w.mul ry
  have h3:Continuous (fun y=>deriv (deriv (W C)) y*areaρ S (x,y)):=wd.mul r0
  have cF:Continuous F:=(h1.add h2).sub h3
  have E:EqOn F (fun _=>0) (Icc 0 π):=H.of_subset_closure cF.continuousOn continuousOn_const
    Ioo_subset_Icc_self (by rw [closure_Ioo pi_pos.ne])
  have e:(∫ y in (0:ℝ)..π,F y)=0:=by
    rw [intervalIntegral.integral_congr (by rw [uIcc_of_le pi_pos.le];exact E)]
    simp
  let q1:=fun y=>S.μ⁻¹^2*W C y*orbD 0 (orbD 0 (areaρ S)) (x,y)
  let q2:=fun y=>W C y*orbD 1 (orbD 1 (areaρ S)) (x,y)
  let q3:=fun y=>deriv (deriv (W C)) y*areaρ S (x,y)
  change (∫ y in (0:ℝ)..π,q1 y+q2 y-q3 y)=0 at e
  have hq1:IntervalIntegrable q1 volume 0 π:=h1.intervalIntegrable _ _
  have hq2:IntervalIntegrable q2 volume 0 π:=h2.intervalIntegrable _ _
  have hq3:IntervalIntegrable q3 volume 0 π:=h3.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hq1.add hq2) hq3,intervalIntegral.integral_add hq1 hq2] at e
  change (∫ y in (0:ℝ)..π,q1 y)+(∫ y in (0:ℝ)..π,W C y*orbD 1 (orbD 1 (areaρ S)) (x,y))-
    (∫ y in (0:ℝ)..π,deriv (deriv (W C)) y*areaρ S (x,y))=0 at e
  rw [y_integral_IBP S C x] at e
  have q1e:q1=fun y=>S.μ⁻¹^2*(W C y*orbD 0 (orbD 0 (areaρ S)) (x,y)):=by funext y;unfold q1;ring
  rw [q1e,intervalIntegral.integral_const_mul] at e
  have z:S.μ⁻¹^2≠0:=pow_ne_zero 2 (inv_ne_zero S.μ_pos.ne')
  exact (mul_eq_zero.mp (by linarith only [e])).resolve_left z

include T0 in
theorem no_ultracold_equality (hA:∀p∈Exterior,deltaA S C p=0):False:=by
  let F:OrbitPlane→ℝ:=fun p=>sin p.1*W C p.2*orbD 0 (orbD 0 (areaρ S)) p
  have r:Continuous (orbD 0 (orbD 0 (areaρ S))):=(orbD_smooth (orbD_smooth (areaρ_smooth S) 0) 0).continuous
  have w:Continuous (W C):=(W_smooth C).continuous
  have f:Continuous F:=((continuous_sin.comp continuous_fst).mul (w.comp continuous_snd)).mul r
  have c1:(∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,F (x,y))=0:=by
    have e(x:ℝ)(hx:x∈Ioo 0 π):(∫ y in (0:ℝ)..π,F (x,y))=0:=by
      have h:=equality_slice_integral S C T0 hA x hx
      have E:(fun y=>F (x,y))=fun y=>sin x*(W C y*orbD 0 (orbD 0 (areaρ S)) (x,y)):=by
        funext y;unfold F;ring
      rw [E,intervalIntegral.integral_const_mul,h,mul_zero]
    have eq:EqOn (fun x=>∫ y in (0:ℝ)..π,F (x,y)) (fun _=>0) (Icc 0 π):=
      (show EqOn (fun x=>∫ y in (0:ℝ)..π,F (x,y)) (fun _=>0) (Ioo 0 π) from e).of_subset_closure
        (slice_integral_cont f).continuousOn continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo pi_pos.ne])
    rw [intervalIntegral.integral_congr (by rw [uIcc_of_le pi_pos.le];exact eq)]
    simp
  let G:OrbitPlane→ℝ:=fun p=>W C p.2*sin p.1*areaρ S p
  have g:Continuous G:=((w.comp continuous_snd).mul (continuous_sin.comp continuous_fst)).mul (areaρ_smooth S).continuous
  have c2:(∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,F (x,y))=
    -(∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,G (x,y)):=by
    rw [rectangle_swap f,rectangle_swap g]
    have E(y:ℝ):(∫ x in (0:ℝ)..π,F (x,y))= -(∫ x in (0:ℝ)..π,G (x,y)):=by
      have a:(fun x=>F (x,y))=fun x=>W C y*(sin x*orbD 0 (orbD 0 (areaρ S)) (x,y)):=by
        funext x;unfold F;ring
      have b:(fun x=>G (x,y))=fun x=>W C y*(sin x*areaρ S (x,y)):=by
        funext x;unfold G;ring
      rw [a,b,intervalIntegral.integral_const_mul,x_integral_IBP S y,intervalIntegral.integral_const_mul,mul_neg]
    simp_rw [E]
    rw [intervalIntegral.integral_neg]
  let p:OrbitPlane:=(π/2,π/2)
  have hp:p∈Exterior:=⟨⟨half_pos pi_pos,half_lt_self pi_pos⟩,⟨half_pos pi_pos,half_lt_self pi_pos⟩⟩
  have Gp:0<G p:=mul_pos (mul_pos (W_pos C hp.2) (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2)) (areaρ_pos S p hp)
  have Gn:∀p∈closedOrbitRect2,0≤G p:=fun p h=>mul_nonneg
    (mul_nonneg (W_nn C h.2) (sin_nonneg_of_nonneg_of_le_pi h.1.1 h.1.2)) (areaρ_nn S p h)
  have h:=rectangle_positive g Gn p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩ Gp
  linarith

/-- The strict universal spin ceiling for the actual smooth
two-horizon exterior, with no Petrov-D or modulus hypothesis. -/
theorem strict_universal_spin_ceiling (S:Space)(Q:ReducedConformalRouthianPackage S):
    S.Λ*|Q.J|<(1/4:ℝ)*sqrt (2*sqrt 3-3):=by
  by_contra hn
  have hm0:(sqrt t)/4≤S.Λ*|Q.J|:=by unfold t;linarith
  obtain ⟨C⟩:=refClock_exists
  obtain ⟨T0⟩:=globalTwist_exists S
  have hJ:T0.J=Q.J:=(T0.komar (π/2) ⟨half_pos pi_pos,half_lt_self pi_pos⟩).symm.trans
    (Q.komar_const (π/2) ⟨half_pos pi_pos,half_lt_self pi_pos⟩)
  let ε:ℝ:=if 0≤T0.J then 1 else -1
  have hε:ε^2=1:=by unfold ε;split <;> norm_num
  have hsJ:ε*T0.J=|Q.J|:=by
    unfold ε
    split
    · rw [one_mul,←hJ,abs_of_nonneg ‹0≤T0.J›]
    · rw [neg_one_mul,←hJ,abs_of_neg (lt_of_not_ge ‹¬0≤T0.J›)]
  let scale:ℝ:=4*S.Λ*|Q.J|/sqrt t
  have hs:1≤scale:=by
    unfold scale
    apply (le_div_iff₀ (sqrt_pos.mpr t_pos)).2
    linarith
  have hmatch:4*(ε*T0.J)=scale*sqrt t/S.Λ:=by
    unfold scale
    rw [hsJ]
    field_simp [(sqrt_pos.mpr t_pos).ne',S.Λ_pos.ne']
  exact no_ultracold_equality S C T0 (zero_defect S C T0 scale ε hs hε hmatch)

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison

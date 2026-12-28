/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldActualEquation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The weighted pointwise support inequality, with the exact
reflected-axis boundary flux. All energies come from the actual
native reduced Einstein solution. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
open Hyperbolic
variable (S:Space)(C:RefClock)(T0:GlobalTwist S)(scale ε:ℝ)
def D (p:OrbitPlane):ℝ:=S.Λ*W C p.2*(refExp C S.Λ p.2)^2*
  (exp (2*deltaA S C p)-1-2*deltaA S C p)

def ξU (x y:ℝ):ℝ:=ξa (Z S C scale x y) (Vnorm S C T0 scale ε x y)
def ξJ (x y:ℝ):ℝ:=ξb (Z S C scale x y) (Vnorm S C T0 scale ε x y)
def cmpFlux (x y:ℝ):ℝ:=deriv (W C) y*Kdiff S C scale (x,y)-W C y*Kdy S C (x,y)-
  (fluxU C y*ξU S C T0 scale ε x y+fluxJ C y*ξJ S C T0 scale ε x y)/2

theorem W_nn {y:ℝ}(hy:y∈Icc 0 π):0≤W C y:=by
  rcases eq_or_lt_of_le hy.1 with e|e
  · rw [←e,(W_ends C).1]
  rcases eq_or_lt_of_le hy.2 with e'|e'
  · rw [e',(W_ends C).2]
  exact (W_pos C ⟨e,e'⟩).le
theorem D_cont:Continuous (D S C):=by
  have w:Continuous (W C):=(W_smooth C).continuous
  have ep:Continuous (refExp C S.Λ):=by
    have h:ContDiff ℝ ∞ (fun y=>r2 S.Λ*P (q C y)):=by
      have d:=q_smooth C
      unfold P
      fun_prop
    exact (continuous_const.mul (h.continuous.sqrt))
  have a:Continuous (refa C S.Λ):=(refa_smooth C S.Λ S.Λ_pos).continuous
  have sa:=S.a_smooth.continuous
  unfold D deltaA
  fun_prop
theorem D_nn (p:OrbitPlane)(hp:p∈closedOrbitRect2):0≤D S C p:=by
  have e:=add_one_le_exp (2*deltaA S C p)
  unfold D
  exact mul_nonneg (mul_nonneg (mul_nonneg S.Λ_pos.le (W_nn C hp.2)) (sq_nonneg _)) (by linarith)
theorem D_pos (p:OrbitPlane)(hp:p∈Exterior)(hn:deltaA S C p≠0):0<D S C p:=by
  have e:=add_one_lt_exp (mul_ne_zero (by norm_num : (2:ℝ)≠0) hn)
  unfold D
  exact mul_pos (mul_pos (mul_pos S.Λ_pos (W_pos C hp.2)) (sq_pos_of_pos (refExp_pos C S.Λ S.Λ_pos _))) (by linarith)

theorem ξU_continuousAt (hs:0<scale)(x:ℝ)(hm:4*(ε*T0.J)=scale*sqrt t/S.Λ)
    {y:ℝ}(hy:y∈Icc 0 π):ContinuousAt (ξU S C T0 scale ε x) y:=
  ξa_cont (Z_continuousAt S C scale hs x hy) (Vnorm_continuousAt S C T0 scale ε hs x hm hy)
    (Z_pos S C scale hs x hy).ne'
theorem ξJ_continuousAt (hs:0<scale)(x:ℝ)(hm:4*(ε*T0.J)=scale*sqrt t/S.Λ)
    {y:ℝ}(hy:y∈Icc 0 π):ContinuousAt (ξJ S C T0 scale ε x) y:=
  ξb_cont (Z_continuousAt S C scale hs x hy) (Vnorm_continuousAt S C T0 scale ε hs x hm hy)
    (Z_pos S C scale hs x hy).ne'

theorem cmpFlux_cont (hs:0<scale)(x:ℝ)(hm:4*(ε*T0.J)=scale*sqrt t/S.Λ):
    ContinuousOn (cmpFlux S C T0 scale ε x) (Icc 0 π):=by
  intro y hy
  have dw:Continuous (deriv (W C)):=(contDiff_infty_iff_deriv.mp (W_smooth C)).2.continuous
  have dk:ContinuousAt (fun y=>Kdy S C (x,y)) y:=
    ((orbD_smooth (srcReg_smooth S) 1).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.sub
      (((refReg_smoothAt C S.Λ S.Λ_pos hy).derivWithin (m:=∞) (by simp)).continuousAt)
  have h1:ContinuousAt (fun y=>deriv (W C) y*Kdiff S C scale (x,y)) y:=
    dw.continuousAt.mul (Kdiff_rate S C scale x hy).continuousAt
  have h2:ContinuousAt (fun y=>W C y*Kdy S C (x,y)) y:=
    (W_smooth C).continuous.continuousAt.mul dk
  have h3:ContinuousAt (fun y=>(fluxU C y*ξU S C T0 scale ε x y+fluxJ C y*ξJ S C T0 scale ε x y)/2) y:=
    (((fluxU_smooth C).continuous.continuousAt.mul (ξU_continuousAt S C T0 scale ε hs x hm hy)).add
      ((fluxJ_smooth C).continuous.continuousAt.mul (ξJ_continuousAt S C T0 scale ε hs x hm hy))).div_const 2
  exact ((h1.sub h2).sub h3).continuousWithinAt

theorem axis_logZ (hs:0<scale){x:ℝ}(hx:x∈Icc 0 π):
    log (Z S C scale x 0)=2*deltaA S C (x,0)-log scale ∧
    log (Z S C scale x π)=2*deltaA S C (x,π)-log scale:=by
  obtain ⟨v0,vπ⟩:=refv_axes C S.Λ S.Λ_pos
  obtain ⟨s0,sπ⟩:=S.strut_free_axes x hx
  unfold Z deltaA
  constructor
  · rw [v0,s0,log_div (pow_ne_zero 2 (exp_pos _).ne')
      (mul_ne_zero hs.ne' (pow_ne_zero 2 (refExp_pos C S.Λ S.Λ_pos _).ne')),
      log_mul hs.ne' (pow_ne_zero 2 (refExp_pos C S.Λ S.Λ_pos _).ne'),log_pow,log_pow,log_exp]
    unfold refa
    ring
  · rw [vπ,sπ,log_div (pow_ne_zero 2 (exp_pos _).ne')
      (mul_ne_zero hs.ne' (pow_ne_zero 2 (refExp_pos C S.Λ S.Λ_pos _).ne')),
      log_mul hs.ne' (pow_ne_zero 2 (refExp_pos C S.Λ S.Λ_pos _).ne'),log_pow,log_pow,log_exp]
    unfold refa
    ring

theorem cmpFlux_axes (hs:0<scale){x:ℝ}(hx:x∈Icc 0 π):
    cmpFlux S C T0 scale ε x 0=deriv (W C) 0*log scale/2 ∧
    cmpFlux S C T0 scale ε x π=deriv (W C) π*log scale/2:=by
  obtain ⟨L,R⟩:=axis_logZ S C scale hs hx
  have y0:(0:ℝ)∈Icc 0 π:=⟨le_rfl,pi_pos.le⟩
  have yπ:π∈Icc 0 π:=⟨pi_pos.le,le_rfl⟩
  have z0:Vnorm S C T0 scale ε x 0=0:=by simp [Vnorm]
  have zπ:Vnorm S C T0 scale ε x π=0:=by simp [Vnorm]
  have k0:=deltaK_identity S C scale hs x y0
  have kπ:=deltaK_identity S C scale hs x yπ
  unfold cmpFlux ξU ξJ
  constructor
  · rw [(W_ends C).1,(fluxU_axes C).1,(fluxJ_axes C).1,z0,ξa_vertical (Z_pos S C scale hs x y0)]
    linear_combination (deriv (W C) 0/2)*(k0-L)
  · rw [(W_ends C).2,(fluxU_axes C).2,(fluxJ_axes C).2,zπ,ξa_vertical (Z_pos S C scale hs x yπ)]
    linear_combination (deriv (W C) π/2)*(kπ-R)

theorem cmpFlux_support (hs:0<scale)(hε:ε^2=1)(x y:ℝ)(hp:(x,y)∈Exterior):
    ∃ m:ℝ,HasDerivAt (cmpFlux S C T0 scale ε x) m y ∧
      S.μ⁻¹^2*W C y*Kxx S (x,y)+D S C (x,y)≤m:=by
  obtain ⟨e,f,he,hf,hS⟩:=actual_support S C T0 scale ε hs x hp.2
  let p:OrbitPlane:=(x,y)
  let w:=W C y
  let L:=S.Λ*(refExp C S.Λ y)^2
  let u:=refUrate C y
  let j:=refj C y
  let a:=ξU S C T0 scale ε x y
  let b:=ξJ S C T0 scale ε x y
  have hW:0<w:=W_pos C hp.2
  have hL:0<L:=mul_pos S.Λ_pos (sq_pos_of_pos (refExp_pos C S.Λ S.Λ_pos _))
  have dw:HasDerivAt (W C) (deriv (W C) y) y:=((W_smooth C).differentiable (by simp) y).hasDerivAt
  have dW:HasDerivAt (deriv (W C)) (-2*L*w) y:=by
    rw [←show deriv (deriv (W C)) y= -2*L*w from by rw [W_equation C S.Λ S.Λ_pos hp.2];unfold L w;ring]
    exact ((contDiff_infty_iff_deriv.mp (W_smooth C)).2.differentiable (by simp) y).hasDerivAt
  have dK:=Kdiff_rate S C scale x (Ioo_subset_Icc_self hp.2)
  have dKy:=Kdy_rate S C x hp.2
  have du:=fluxU_rate C S.Λ S.Λ_pos y
  have dj:=fluxJ_rate C S.Λ S.Λ_pos hp.2
  have d:HasDerivAt (cmpFlux S C T0 scale ε x) _ y:=
    ((dW.mul dK).sub (dw.mul dKy)).sub (((du.mul he).add (dj.mul hf)).div_const 2)
  refine ⟨_,d,?_⟩
  change S.μ⁻¹^2*w*Kxx S p+D S C p≤
    -2*L*w*Kdiff S C scale p+deriv (W C) y*Kdy S C p-
      (deriv (W C) y*Kdy S C p+w*Kyy S C p)-
      ((-w*j^2-2*S.Λ*w*(refExp C S.Λ y)^2)*a+fluxU C y*e+
        (fluxJ C y*u*b+fluxJ C y*f))/2
  rw [fluxU_eq C hp.2]
  change _≤-2*L*w*Kdiff S C scale p+deriv (W C) y*Kdy S C p-
    (deriv (W C) y*Kdy S C p+w*Kyy S C p)-
    ((-w*j^2-2*S.Λ*w*(refExp C S.Λ y)^2)*a+w*u*e+(w*j*u*b+w*j*f))/2
  have hk:=deltaK_identity S C scale hs x (Ioo_subset_Icc_self hp.2)
  have hlog:=ξa_ge_log (v:=Vnorm S C T0 scale ε x y) (Z_pos S C scale hs x (Ioo_subset_Icc_self hp.2))
  have hgap:2*Kdiff S C scale p≤2*deltaA S C p+a:=by
    change log (Z S C scale x y)≤a at hlog
    linarith [hk,hlog]
  have hmul:=mul_le_mul_of_nonneg_left hgap (mul_nonneg hL.le hW.le)
  have expEq:exp (2*S.a p)=(refExp C S.Λ y)^2*exp (2*deltaA S C p):=by
    rw [←exp_refa C S.Λ S.Λ_pos y,pow_two,←exp_add,←exp_add]
    unfold deltaA p
    congr 1;ring
  have hcomp:=comparison_equation S T0 C ε hε x y hp
  change S.μ⁻¹^2*Kxx S p+Kyy S C p≤ -(1/4)*((Uvel S x y)^2+(Jvel S T0 ε x y)^2-u^2-j^2)-S.Λ*(exp (2*S.a p)-(refExp C S.Λ y)^2) at hcomp
  have hc:=mul_le_mul_of_nonneg_left hcomp hW.le
  change u^2+j^2+2*(u*(e+j*b)+j*(f-j*a))≤(Uvel S x y)^2+(Jvel S T0 ε x y)^2 at hS
  have hE:=mul_le_mul_of_nonneg_left hS (by positivity : 0≤w/4)
  have hD:D S C p=L*w*(exp (2*deltaA S C p)-1-2*deltaA S C p):=by unfold D L w p;ring
  rw [hD]
  rw [expEq] at hc
  unfold L at *
  nlinarith only [hc,hE,hmul]

theorem slice_comparison (hs:0<scale)(hε:ε^2=1)(hm:4*(ε*T0.J)=scale*sqrt t/S.Λ)
    (x:ℝ)(hx:x∈Ioo 0 π):
    (∫ y in (0:ℝ)..π,S.μ⁻¹^2*W C y*Kxx S (x,y)+D S C (x,y))≤
      (deriv (W C) π-deriv (W C) 0)*log scale/2:=by
  let F:=fun y=>S.μ⁻¹^2*W C y*Kxx S (x,y)+D S C (x,y)
  have k:Continuous (Kxx S):=(orbD_smooth (orbD_smooth (srcReg_smooth S) 0) 0).continuous
  have f:Continuous F:=((continuous_const.mul (W_smooth C).continuous).mul
    (k.comp (continuous_const.prodMk continuous_id))).add ((D_cont S C).comp (continuous_const.prodMk continuous_id))
  have d(y:ℝ)(hy:y∈Ioo 0 π):
      HasDerivAt (cmpFlux S C T0 scale ε x) (deriv (cmpFlux S C T0 scale ε x) y) y ∧
      F y≤deriv (cmpFlux S C T0 scale ε x) y:=by
    obtain ⟨m,d,e⟩:=cmpFlux_support S C T0 scale ε hs hε x y ⟨hx,hy⟩
    rw [d.deriv]
    exact ⟨d,e⟩
  have e:=intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le pi_pos.le
    (cmpFlux_cont S C T0 scale ε hs x hm) (fun y hy=>(d y hy).1.hasDerivWithinAt)
    (f.continuousOn.integrableOn_compact isCompact_Icc) (fun y hy=>(d y hy).2)
  obtain ⟨a,b⟩:=cmpFlux_axes S C T0 scale ε hs (Ioo_subset_Icc_self hx)
  rw [a,b] at e
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison

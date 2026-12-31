/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! # Smooth axial lifting across a horizon

For a smooth function even in its normal variable, the lift
`f (‖x‖, y)` is genuinely smooth across the radial axis. The normal
derivative has a smooth even quotient by the signed normal coordinate.
The Fréchet derivative at the origin is proved directly from the
linear approximation and a norm-preserving radial increment; the
higher derivatives follow inductively from the actual derivative formula.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Asymptotics
open scoped Topology ContDiff RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem even_normal_derivative_quotient {f:ℝ×ℝ→ℝ}(fs:ContDiff ℝ ∞ f)
    (he:∀x y,f (-x,y)=f (x,y)):
    ∃g:ℝ×ℝ→ℝ,ContDiff ℝ ∞ g ∧ (∀x y,g (-x,y)=g (x,y)) ∧
      ∀p,orbD 0 f p=p.1*g p:=by
  have ho:∀x y,orbD 0 f (-x,y)= -orbD 0 f (x,y):=by
    intro x y
    simpa using orbD_signX fs 1 (fun x y=>by rw [one_mul];exact he x y) 0 x y
  have h0:∀y,orbD 0 f (0,y)=0:=by
    intro y
    have H:=ho 0 y
    rw [neg_zero] at H
    linarith
  let h:ℝ×ℝ→ℝ:=fun p=>orbD 0 f (p.2,p.1)
  have hs:ContDiff ℝ ∞ h:=(orbD_smooth fs 0).comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨v,vs,vfac,_⟩:=SmoothAxisDivision.smooth_transverse_division hs h0
  let g:ℝ×ℝ→ℝ:=fun p=>v (p.2,p.1)
  have gs:ContDiff ℝ ∞ g:=vs.comp (contDiff_snd.prodMk contDiff_fst)
  have fac:∀p:ℝ×ℝ,orbD 0 f p=p.1*g p:=by
    intro p
    exact vfac (p.2,p.1)
  refine ⟨g,gs,?_,fac⟩
  intro x y
  by_cases hx:x=0
  · simp [hx]
  · have H:=ho x y
    rw [fac (-x,y),fac (x,y)] at H
    have E:x*(g (-x,y)-g (x,y))=0:=by linear_combination -H
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hx)

theorem even_angular_derivative {f:ℝ×ℝ→ℝ}(fs:ContDiff ℝ ∞ f)
    (he:∀x y,f (-x,y)=f (x,y)):∀x y,orbD 1 f (-x,y)=orbD 1 f (x,y):=by
  intro x y
  simpa using orbD_signX fs 1 (fun x y=>by rw [one_mul];exact he x y) 1 x y

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lift (f:ℝ×ℝ→ℝ)(p:E×ℝ):ℝ:=f (‖p.1‖,p.2)

def liftDerivative (g h:ℝ×ℝ→ℝ)(p:E×ℝ):(E×ℝ)→L[ℝ]ℝ:=
  lift g p • ((innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ E ℝ))+
    lift h p • ContinuousLinearMap.snd ℝ E ℝ

theorem fderiv_plane_decomp {f:ℝ×ℝ→ℝ}(p w:ℝ×ℝ):
    fderiv ℝ f p w=w.1*orbD 0 f p+w.2*orbD 1 f p:=by
  have eq:w=w.1•(1,0)+w.2•(0,1):=by ext <;> simp
  conv_lhs => rw [eq,map_add,map_smul,map_smul]
  rfl

theorem hasFDerivAt_norm_away (x:E)(hx:x≠0):
    HasFDerivAt (fun z:E=>‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x:=by
  have ns:0<‖x‖:=norm_pos_iff.mpr hx
  have H:HasDerivAt Real.sqrt (1/(2*Real.sqrt (‖x‖^2))) (‖x‖^2):=
    Real.hasDerivAt_sqrt (pow_ne_zero _ ns.ne')
  have D:=H.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have EqNorm:(Real.sqrt∘fun z:E=>‖z‖^2)=fun z=>‖z‖:=by
    funext z
    simp
  rw [EqNorm] at D
  have EL:((1/(2*Real.sqrt (‖x‖^2))) • 2 • innerSL ℝ x:E→L[ℝ]ℝ)=‖x‖⁻¹ • innerSL ℝ x:=by
    apply ContinuousLinearMap.ext
    intro v
    simp only [two_smul,add_apply,smul_apply,smul_eq_mul]
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg ns.le]
    field_simp
    ring
  rwa [EL] at D

theorem lift_hasFDerivAt {f g:ℝ×ℝ→ℝ}(fs:ContDiff ℝ ∞ f)
    (hf:∀p:ℝ×ℝ,orbD 0 f p=p.1*g p)(p:E×ℝ):
    HasFDerivAt (lift f) (liftDerivative g (orbD 1 f) p) p:=by
  by_cases hx:p.1=0
  · rcases p with ⟨x,y⟩
    change x=0 at hx
    subst x
    let R:E×ℝ→ℝ×ℝ:=fun w=>(‖w.1‖,w.2)
    have Rc:Continuous R:=continuous_fst.norm.prodMk continuous_snd
    have R0:R 0=0:=by ext <;> simp [R]
    have Rt:Tendsto R (𝓝 0) (𝓝 0):=by
      rw [←R0]
      exact Rc.continuousAt.tendsto
    have RO:R=O[𝓝 (0:E×ℝ)](fun w=>w):=isBigO_of_le _ fun w=>by
      change max ‖‖w.1‖‖ ‖w.2‖≤max ‖w.1‖ ‖w.2‖
      simp [Real.norm_eq_abs]
    have d0:orbD 0 f (0,y)=0:=by rw [hf];simp
    have H:=hasFDerivAt_iff_isLittleO_nhds_zero.mp ((fs.differentiable (by simp) (0,y)).hasFDerivAt)
    have J:=(H.comp_tendsto Rt).trans_isBigO RO
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine J.congr' (Eventually.of_forall fun w=>?_) (Eventually.of_forall fun _=>rfl)
    change f ((0,y)+R w)-f (0,y)-fderiv ℝ f (0,y) (R w)=_
    rw [fderiv_plane_decomp (0,y) (R w),d0]
    simp [R,lift,liftDerivative]
    ring
  · let L: (E×ℝ)→L[ℝ](ℝ×ℝ):=
      ((‖p.1‖⁻¹ • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
        (ContinuousLinearMap.snd ℝ E ℝ)
    have H:HasFDerivAt (fun q:E×ℝ=>(‖q.1‖,q.2)) L p:=
      ((hasFDerivAt_norm_away p.1 hx).comp p (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
    have D:=((fs.differentiable (by simp) (‖p.1‖,p.2)).hasFDerivAt.comp p H)
    have EL:(fderiv ℝ f (‖p.1‖,p.2)).comp L=liftDerivative g (orbD 1 f) p:=by
      apply ContinuousLinearMap.ext
      intro w
      change fderiv ℝ f (‖p.1‖,p.2) (L w)=
        g (‖p.1‖,p.2)*((innerSL ℝ p.1) w.1)+orbD 1 f (‖p.1‖,p.2)*w.2
      rw [fderiv_plane_decomp (‖p.1‖,p.2) (L w),hf (‖p.1‖,p.2)]
      change (‖p.1‖⁻¹*((innerSL ℝ p.1) w.1))*(‖p.1‖*g (‖p.1‖,p.2))+
        w.2*orbD 1 f (‖p.1‖,p.2)=_
      field_simp [(norm_pos_iff.mpr hx).ne']
    rw [EL] at D
    exact D

theorem even_lift_contDiff {f:ℝ×ℝ→ℝ}(fs:ContDiff ℝ ∞ f)
    (he:∀x y,f (-x,y)=f (x,y)):
    ContDiff ℝ ∞ (lift (E:=E) f):=by
  have H:∀n:ℕ,∀{f:ℝ×ℝ→ℝ},ContDiff ℝ ∞ f→(∀x y,f (-x,y)=f (x,y))→
      ContDiff ℝ n (lift (E:=E) f):=by
    intro n
    induction n with
    | zero =>
      intro f F _
      exact contDiff_zero.mpr (F.continuous.comp (continuous_fst.norm.prodMk continuous_snd))
    | succ n ih =>
      intro f F H
      obtain ⟨g,gs,ge,gfac⟩:=even_normal_derivative_quotient F H
      have DS:∀p:E×ℝ,HasFDerivAt (lift f) (liftDerivative g (orbD 1 f) p) p:=
        lift_hasFDerivAt F gfac
      have E':fderiv ℝ (lift (E:=E) f)=liftDerivative g (orbD 1 f):=
        funext fun p=>(DS p).fderiv
      have A:ContDiff ℝ n (lift (E:=E) g):=ih gs ge
      have B:ContDiff ℝ n (lift (E:=E) (orbD 1 f)):=
        ih (orbD_smooth F 1) (even_angular_derivative F H)
      have C:ContDiff ℝ n (fun p:E×ℝ=>innerSL ℝ p.1):=
        (innerSL ℝ (E:=E)).contDiff.comp contDiff_fst
      have D:ContDiff ℝ n (liftDerivative (E:=E) g (orbD 1 f)):=
        (A.smul (C.clm_comp contDiff_const)).add (B.smul contDiff_const)
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      exact ⟨fun p=>(DS p).differentiableAt,by simp,E'.symm ▸ D⟩
  exact contDiff_infty.2 fun n=>H n fs he

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift

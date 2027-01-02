/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonCurvatureLimit
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonActionAngleIdentity
public import TruthMines.Results.KerrDeSitterUniqueness.RegularTwistProfile
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Native horizon action-angle density

The scalar divergence identity is applied to the genuine horizon
curvature and the original meridian of the circular Einstein metric.
The axial potential and twist-density expressions are smooth through
the poles; no inverse area coordinate is assumed there. The twist
orientation is the one of the normalized actual primitive. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

open Routhian

private theorem logArea_first_pos (S:Space) {p:OrbitPlane} (hp:0<S.V p) (i:OrbitSlot):
    orbD i (logArea S.V S.a) p=orbD i S.a p+orbD i S.V p/S.V p:=by
  have D:=((S.a_smooth.differentiable (by simp) p).hasFDerivAt).add
    (((V_smooth S).differentiable (by simp) p).hasFDerivAt.log hp.ne')
  change HasFDerivAt (logArea S.V S.a) _ p at D
  unfold orbD
  rw [D.fderiv]
  simp [div_eq_mul_inv,mul_comm]

private theorem logArea_second_pos (S:Space) {p:OrbitPlane} (hp:0<S.V p) (i:OrbitSlot):
    orbD i (orbD i (logArea S.V S.a)) p=
      orbD i (orbD i S.a) p+orbD i (orbD i S.V) p/S.V p-(orbD i S.V p/S.V p)^2:=by
  have H:∀ᶠ q in 𝓝 p,0<S.V q:=
    (V_smooth S).continuous.continuousAt.tendsto.eventually (eventually_gt_nhds hp)
  have E:orbD i (logArea S.V S.a)=ᶠ[𝓝 p] fun q=>orbD i S.a q+orbD i S.V q/S.V q:=by
    filter_upwards [H] with q hq using logArea_first_pos S hq i
  have dA:=((orbD_smooth S.a_smooth i).differentiable (by simp) p).hasFDerivAt
  have dV:=((orbD_smooth (V_smooth S) i).differentiable (by simp) p).hasFDerivAt
  have V:=((V_smooth S).differentiable (by simp) p).hasFDerivAt
  have VI:=((hasDerivAt_id (S.V p)).inv hp.ne').comp_hasFDerivAt p V
  have D:=dA.add (dV.mul VI)
  have ee:orbD i (logArea S.V S.a)=ᶠ[𝓝 p] fun q=>orbD i S.a q+orbD i S.V q*(S.V q)⁻¹:=by
    simpa only [div_eq_mul_inv] using E
  have D':=D.congr_of_eventuallyEq ee
  unfold orbD
  rw [D'.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply,Pi.inv_apply,id_eq,orbD]
  field_simp [hp.ne']
  ring

theorem horizonDensity_second_eq (S:Space) {x y:ℝ} (hx:x=0∨x=Real.pi) (hy:y∈Ioo 0 Real.pi):
    orbD 0 (orbD 0 (meridianDensity S)) (x,y)=
      meridianDensity S (x,y)*orbD 0 (orbD 0 (logArea S.V S.a)) (x,y):=by
  let p:OrbitPlane:=(x,y)
  have hp:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S p)
  have sx:Real.sin x=0:=by rcases hx with e|e <;> simp [e]
  obtain ⟨B⟩:=TypeD.axial_sine_derivative S
  have vx:orbD 0 S.V p=0:=by rw [B.factor];change Real.sin x*_=0;rw [sx,zero_mul]
  have ax:orbD 0 S.a p=0:=reflected_derivativeX_zero S.a_smooth S.a_reflected sx
  have V:=V_smooth S
  have A:=S.a_smooth
  have Ex:ContDiff ℝ ∞ (fun q=>Real.exp (S.a q)):=Real.contDiff_exp.comp A
  have E:orbD 0 (meridianDensity S)=fun q=>orbD 0 S.V q*Real.exp (S.a q)+
      S.V q*(Real.exp (S.a q)*orbD 0 S.a q):=by
    funext q
    unfold meridianDensity
    rw [orbD_mul V Ex,orbD_exp A]
  change orbD 0 (orbD 0 (meridianDensity S)) p=_
  rw [E,orbD_add
    (F:=fun q=>orbD 0 S.V q*Real.exp (S.a q))
    (H:=fun q=>S.V q*(Real.exp (S.a q)*orbD 0 S.a q))
    ((orbD_smooth V 0).mul Ex) (V.mul (Ex.mul (orbD_smooth A 0))),
    orbD_mul (F:=orbD 0 S.V) (H:=fun q=>Real.exp (S.a q)) (orbD_smooth V 0) Ex,
    orbD_mul (F:=S.V) (H:=fun q=>Real.exp (S.a q)*orbD 0 S.a q)
      V (Ex.mul (orbD_smooth A 0)),
    orbD_mul (F:=fun q=>Real.exp (S.a q)) (H:=orbD 0 S.a) Ex (orbD_smooth A 0),
    orbD_exp A,logArea_second_pos S hp 0,vx,ax]
  unfold meridianDensity
  field_simp [hp.ne']
  ring

def horizonNormalDisplacement (S:Space) (x:ℝ) (d:ℝ→ℝ) (y:ℝ):ℝ :=
  Real.exp (S.a (x,y))*d y

def horizonAxialSlope (S:Space) (x:ℝ) (y:ℝ):ℝ :=
  2*Real.exp (-S.a (x,y))*orbD 1 S.V (x,y)

/-- The exact regular extension of the twist term in the physical
horizon index integral. -/
def horizonTwistDensity (S:Space) (x:ℝ) (y:ℝ):ℝ :=
  (Real.sin y)^3*(S.v₀ (x,y)^2*jY S (x,y))^2/
    (4*(S.v₀ (x,y))^3*Real.exp (S.a (x,y)))

def nativeHorizonJacobiDensity (S:Space) (x:ℝ) (d:ℝ→ℝ) (y:ℝ):ℝ :=
  S.V (x,y)*Real.exp (-S.a (x,y))*(deriv (horizonNormalDisplacement S x d) y)^2-
    (1/2:ℝ)*deriv (horizonAxialSlope S x) y*(horizonNormalDisplacement S x d y)^2-
    S.Λ*meridianDensity S (x,y)*(horizonNormalDisplacement S x d y)^2-
    horizonTwistDensity S x y*(horizonNormalDisplacement S x d y)^2

theorem horizonTwistDensity_actual (S:Space) (T:GlobalTwist S) (x y:ℝ) (hy:Real.sin y≠0):
    horizonTwistDensity S x y =
      meridianDensity S (x,y)*(orbD 1 T.Y (x,y)/(S.V (x,y))^2)^2/
        (4*Real.exp (2*S.a (x,y))):=by
  rw [T.dy]
  unfold horizonTwistDensity meridianDensity twistY TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [two_mul,Real.exp_add]
  field_simp [hy,(vProfile_pos S (x,y)).ne',Real.exp_ne_zero _]

theorem horizonAxialSlope_smooth (S:Space) (x:ℝ):ContDiff ℝ ∞ (horizonAxialSlope S x):=by
  unfold horizonAxialSlope
  exact (contDiff_const.mul (Real.contDiff_exp.comp
    ((S.a_smooth.comp (contDiff_const.prodMk contDiff_id)).neg))).mul
      ((orbD_smooth (V_smooth S) 1).comp (contDiff_const.prodMk contDiff_id))

theorem horizonTwistDensity_smooth (S:Space) (x:ℝ):ContDiff ℝ ∞ (horizonTwistDensity S x):=by
  unfold horizonTwistDensity
  have v:ContDiff ℝ ∞ (fun y=>S.v₀ (x,y)):=S.v₀_smooth.comp (contDiff_const.prodMk contDiff_id)
  have j:ContDiff ℝ ∞ (fun y=>jY S (x,y)):=(jY_signed S).smooth.comp (contDiff_const.prodMk contDiff_id)
  have a:ContDiff ℝ ∞ (fun y=>S.a (x,y)):=S.a_smooth.comp (contDiff_const.prodMk contDiff_id)
  exact (((Real.contDiff_sin : ContDiff ℝ ∞ Real.sin).pow 3).mul (((v.pow 2).mul j).pow 2)).div
    ((contDiff_const.mul (v.pow 3)).mul (Real.contDiff_exp.comp a))
    (fun y=>by positivity [(vProfile_pos S (x,y))])

/-- The actual axisymmetric horizon form. The exact boundary derivative
will be integrated only after the regular polar expressions are shown
continuous. -/
theorem native_horizon_action_angle (S:Space) (T:GlobalTwist S)
    {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)
    {d:ℝ→ℝ}(ds:ContDiff ℝ ∞ d):
    meridianDensity S (x,y)*(deriv d y)^2+
      S.μ⁻¹^2*orbD 0 (orbD 0 (meridianDensity S)) (x,y)*(d y)^2=
    nativeHorizonJacobiDensity S x d y-
      deriv (fun t=>meridianDensity S (x,t)*orbD 1 S.a (x,t)*(d t)^2) y:=by
  let a:=fun t=>S.a (x,t)
  let v:=fun t=>S.V (x,t)
  let w:=fun t=>Real.log (v t)
  let k:=fun t=>a t+w t
  have aS:ContDiff ℝ ∞ a:=S.a_smooth.comp (contDiff_const.prodMk contDiff_id)
  have vS:ContDiff ℝ ∞ v:=(V_smooth S).comp (contDiff_const.prodMk contDiff_id)
  have vp(t:ℝ)(ht:t∈Ioo 0 Real.pi):0<v t:=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2) (vProfile_pos S (x,t))
  have hp:=vp y hy
  have w2:ContDiffAt ℝ 2 w y:=((vS.contDiffAt).of_le (by simp)).log hp.ne'
  have a2:ContDiffAt ℝ 2 a y:=aS.contDiffAt.of_le (by simp)
  have ad(t:ℝ):deriv a t=orbD 1 S.a (x,t):=(sliceY_hasDeriv S.a_smooth x t).deriv
  have vd(t:ℝ):deriv v t=orbD 1 S.V (x,t):=(sliceY_hasDeriv (V_smooth S) x t).deriv
  have aDD:deriv (deriv a) y=orbD 1 (orbD 1 S.a) (x,y):=by
    rw [funext ad]
    exact (sliceY_hasDeriv (orbD_smooth S.a_smooth 1) x y).deriv
  have vDD:deriv (deriv v) y=orbD 1 (orbD 1 S.V) (x,y):=by
    rw [funext vd]
    exact (sliceY_hasDeriv (orbD_smooth (V_smooth S) 1) x y).deriv
  have wd(t:ℝ)(ht:t∈Ioo 0 Real.pi):HasDerivAt w (deriv v t/v t) t:=
    ((vS.differentiable (by simp) t).hasDerivAt).log (vp t ht).ne'
  have kd:deriv k=ᶠ[𝓝 y] fun t=>deriv a t+deriv v t/v t:=by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact (((aS.differentiable (by simp) t).hasDerivAt).add (wd t ht)).deriv
  have kDD:deriv (deriv k) y=orbD 1 (orbD 1 (logArea S.V S.a)) (x,y):=by
    rw [kd.deriv_eq]
    have a' := (((contDiff_infty_iff_deriv.mp aS).2).differentiable (by simp) y).hasDerivAt
    have v' := (((contDiff_infty_iff_deriv.mp vS).2).differentiable (by simp) y).hasDerivAt
    change deriv (deriv a + deriv v / v) y = _
    rw [(a'.add (v'.div ((vS.differentiable (by simp) y).hasDerivAt) hp.ne')).deriv,
      aDD,vDD,vd,logArea_second_pos S hp 1]
    dsimp [v]
    have hV:S.V (x,y)≠0:=hp.ne'
    field_simp [hV]
    ring
  have ew(t:ℝ)(ht:t∈Ioo 0 Real.pi):Real.exp (w t)=v t:=Real.exp_log (vp t ht)
  have ek(t:ℝ)(ht:t∈Ioo 0 Real.pi):Real.exp (k t)=meridianDensity S (x,t):=by
    unfold k
    rw [Real.exp_add,ew t ht]
    unfold a v meridianDensity
    ring
  have eW:(fun t=>Real.exp (w t)^2)=ᶠ[𝓝 y] fun t=>v t^2:=by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    rw [ew t ht]
  have eG:(fun t=>Real.exp (-k t)*deriv (fun z=>Real.exp (w z)^2) t)=ᶠ[𝓝 y]
      horizonAxialSlope S x:=by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    have E:(fun z=>Real.exp (w z)^2)=ᶠ[𝓝 t] fun z=>v z^2:=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
      rw [ew z hz]
    rw [E.deriv_eq]
    change Real.exp (-k t)*deriv (v ^ 2) t=_
    rw [((vS.differentiable (by simp) t).hasDerivAt.pow 2).deriv,
      Real.exp_neg,ek t ht,vd t]
    unfold horizonAxialSlope meridianDensity v
    rw [Real.exp_neg]
    norm_num
    have hV:S.V (x,t)≠0:=(vp t ht).ne'
    field_simp [hV,Real.exp_ne_zero _]
  have eBoundary:(fun t=>Real.exp (k t)*deriv a t*(d t)^2)=ᶠ[𝓝 y]
      fun t=>meridianDensity S (x,t)*orbD 1 S.a (x,t)*(d t)^2:=by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    rw [ek t ht,ad]
  let jy:=orbD 1 T.Y (x,y)/(S.V (x,y))^2
  have H:=horizon_second_variation_action_angle_identity S.Λ jy a2 w2
    (ds.differentiable (by simp) y)
  change Real.exp (k y)*((deriv d y)^2+
      (-deriv (deriv k) y-S.Λ*Real.exp (2*a y)-(deriv w y)^2-jy^2/4)*(d y)^2)=_ at H
  rw [horizonDensity_second_eq S hx hy]
  have E:=horizon_meridianLog_potential S T hx hy
  dsimp only at E
  rw [←kDD] at E
  have Wd:deriv w y=orbD 1 S.V (x,y)/S.V (x,y):=by rw [(wd y hy).deriv,vd]
  rw [←Wd] at E
  change S.μ⁻¹^2*orbD 0 (orbD 0 (logArea S.V S.a)) (x,y)=
      -deriv (deriv k) y-S.Λ*Real.exp (2*a y)-(deriv w y)^2-jy^2/4 at E
  have left :
      meridianDensity S (x,y)*(deriv d y)^2+
        S.μ⁻¹^2*(meridianDensity S (x,y)*orbD 0 (orbD 0 (logArea S.V S.a)) (x,y))*(d y)^2 =
      Real.exp (k y)*((deriv d y)^2+
        (-deriv (deriv k) y-S.Λ*Real.exp (2*a y)-(deriv w y)^2-jy^2/4)*(d y)^2):=by
    rw [ek y hy,←E]
    ring
  rw [left,H]
  change Real.exp (k y)*
      ((Real.exp (w y))^2*(Real.exp (-k y)*deriv (fun t=>Real.exp (a t)*d t) y)^2+
        (-(1/2:ℝ)*Real.exp (-k y)*deriv (fun t=>Real.exp (-k t)*deriv (fun z=>Real.exp (w z)^2) t) y-
          S.Λ-jy^2/(4*Real.exp (2*a y)))*(Real.exp (a y)*d y)^2)-
      deriv (fun t=>Real.exp (k t)*deriv a t*(d t)^2) y=_
  rw [eG.deriv_eq,eBoundary.deriv_eq,Real.exp_neg,ek y hy,ew y hy]
  unfold nativeHorizonJacobiDensity horizonNormalDisplacement
  rw [horizonTwistDensity_actual S T x y (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne']
  dsimp [a,v,jy]
  unfold meridianDensity
  rw [Real.exp_neg]
  have hV:S.V (x,y)≠0:=hp.ne'
  rw [two_mul,Real.exp_add]
  field_simp [hV,Real.exp_ne_zero _]
  ring

end TruthMines.Results.KerrDeSitterUniqueness

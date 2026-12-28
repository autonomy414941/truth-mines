module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonWeylTangential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Smooth flux profiles for the horizon Weyl moments -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

def horizonDensity (x y:ℝ):ℝ:=Real.exp (S.a (x,y))*S.V (x,y)
def curvatureFlux (x y:ℝ):ℝ:=Real.exp (-S.a (x,y))*orbD 1 S.V (x,y)
def twistFlux (x y:ℝ):ℝ:=Real.exp (-S.a (x,y))*S.V (x,y)*Real.sin y*jY S (x,y)

theorem density_cont (x:ℝ):Continuous (horizonDensity S x):=
  (Real.continuous_exp.comp (S.a_smooth.continuous.comp (continuous_const.prodMk continuous_id))).mul
    ((V_smooth S).continuous.comp (continuous_const.prodMk continuous_id))

theorem areaCoord_derivative (x y:ℝ):HasDerivAt (areaCoord S x) (horizonDensity S x y) y:=
  intervalIntegral.integral_hasDerivAt_right
    ((density_cont S x).intervalIntegrable 0 y)
    (density_cont S x).aestronglyMeasurable.stronglyMeasurableAtFilter (density_cont S x).continuousAt

theorem areaCoord_cont (x:ℝ):Continuous (areaCoord S x):=
  continuous_iff_continuousAt.mpr fun y=>(areaCoord_derivative S x y).continuousAt

theorem curvatureFlux_cont (x:ℝ):Continuous (curvatureFlux S x):=
  (Real.continuous_exp.comp (S.a_smooth.continuous.comp (continuous_const.prodMk continuous_id)).neg).mul
    ((orbD_smooth (V_smooth S) 1).continuous.comp (continuous_const.prodMk continuous_id))

theorem twistFlux_cont (x:ℝ):Continuous (twistFlux S x):=
  (((Real.continuous_exp.comp (S.a_smooth.continuous.comp (continuous_const.prodMk continuous_id)).neg).mul
    ((V_smooth S).continuous.comp (continuous_const.prodMk continuous_id))).mul Real.continuous_sin).mul
    ((jY_signed S).smooth.continuous.comp (continuous_const.prodMk continuous_id))

theorem curvatureFlux_endpoints {x:ℝ}(hx:x∈Icc 0 Real.pi):
    curvatureFlux S x 0=1∧curvatureFlux S x Real.pi= -1:=by
  unfold curvatureFlux
  rw [V_dy,V_dy]
  simp only [Real.sin_zero,Real.sin_pi,Real.cos_zero,Real.cos_pi,zero_mul,one_mul,add_zero,
    neg_one_mul,(S.strut_free_axes x hx).1,(S.strut_free_axes x hx).2,Real.exp_neg]
  constructor
  · exact inv_mul_cancel₀ (Real.exp_pos _).ne'
  · calc _= -( (Real.exp (S.a (x,Real.pi)))⁻¹*Real.exp (S.a (x,Real.pi))):=by ring
      _= -1:=by rw [inv_mul_cancel₀ (Real.exp_pos _).ne']

theorem twistFlux_endpoints (x:ℝ):twistFlux S x 0=0∧twistFlux S x Real.pi=0:=by
  unfold twistFlux
  simp only [Real.sin_zero,Real.sin_pi,mul_zero,zero_mul,and_self]

theorem twistFlux_eq (T:GlobalTwist S){x y:ℝ}(hy:y∈Ioo 0 Real.pi):
    twistFlux S x y=Real.exp (-S.a (x,y))*orbD 1 T.Y (x,y)/S.V (x,y):=by
  have v0:0<S.V (x,y):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  unfold twistFlux
  rw [T.dy]
  unfold twistY
  dsimp only
  field_simp [v0.ne']

theorem curvatureFlux_derivative (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (T:GlobalTwist S){x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi):
    HasDerivAt (curvatureFlux S x)
      (-2*horizonDensity S x y*((Q.boundaryWeyl S P (x,y)).re+S.Λ/6)) y:=by
  have da:=sliceY_hasDeriv S.a_smooth x y
  have dv:=sliceY_hasDeriv (orbD_smooth (V_smooth S) 1) x y
  have H:HasDerivAt (curvatureFlux S x)
      (Real.exp (-S.a (x,y))*(-orbD 1 S.a (x,y))*orbD 1 S.V (x,y)+
        Real.exp (-S.a (x,y))*orbDD 1 1 S.V (x,y)) y:=
    da.neg.exp.mul dv
  have h:=(Q.horizon_weyl_tangential S P T hD hx hy).1
  convert H using 1
  unfold horizonDensity
  calc _= -Real.exp (-S.a (x,y))*
      (2*Real.exp (2*S.a (x,y))*S.V (x,y)*((Q.boundaryWeyl S P (x,y)).re+S.Λ/6)):=by
        have e:Real.exp (-S.a (x,y))*Real.exp (2*S.a (x,y))=Real.exp (S.a (x,y)):=by
          rw [←Real.exp_add]
          congr 1
          ring
        linear_combination 2*S.V (x,y)*((Q.boundaryWeyl S P (x,y)).re+S.Λ/6)*e
    _=_:=by rw [h];ring

theorem twistFlux_derivative (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (T:GlobalTwist S){x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi):
    HasDerivAt (twistFlux S x) (-4*horizonDensity S x y*(Q.boundaryWeyl S P (x,y)).im) y:=by
  have v0:0<S.V (x,y):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  have da:=sliceY_hasDeriv S.a_smooth x y
  have dy:=sliceY_hasDeriv (orbD_smooth T.smooth 1) x y
  have dv:=sliceY_hasDeriv (V_smooth S) x y
  have D:HasDerivAt (fun t=>Real.exp (-S.a (x,t))*orbD 1 T.Y (x,t)/S.V (x,t))
      (((Real.exp (-S.a (x,y))*(-orbD 1 S.a (x,y))*orbD 1 T.Y (x,y)+
        Real.exp (-S.a (x,y))*orbDD 1 1 T.Y (x,y))*S.V (x,y)-
        Real.exp (-S.a (x,y))*orbD 1 T.Y (x,y)*orbD 1 S.V (x,y))/(S.V (x,y))^2) y:=
    (da.neg.exp.mul dy).div dv v0.ne'
  have loc:twistFlux S x=ᶠ[𝓝 y] fun t=>Real.exp (-S.a (x,t))*orbD 1 T.Y (x,t)/S.V (x,t):=by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using twistFlux_eq S T hz
  have h:=(Q.horizon_weyl_tangential S P T hD hx hy).2
  convert D.congr_of_eventuallyEq loc using 1
  unfold horizonDensity
  calc _= -Real.exp (-S.a (x,y))*
      (4*Real.exp (2*S.a (x,y))*S.V (x,y)^3*(Q.boundaryWeyl S P (x,y)).im)/(S.V (x,y))^2:=by
        have e:Real.exp (-S.a (x,y))*Real.exp (2*S.a (x,y))=Real.exp (S.a (x,y)):=by
          rw [←Real.exp_add]
          congr 1
          ring
        calc _= -4*(Real.exp (-S.a (x,y))*Real.exp (2*S.a (x,y)))*S.V (x,y)*(Q.boundaryWeyl S P (x,y)).im:=by rw [e];ring
          _=_:=by field_simp [v0.ne']
    _=_:=by rw [h];ring

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD

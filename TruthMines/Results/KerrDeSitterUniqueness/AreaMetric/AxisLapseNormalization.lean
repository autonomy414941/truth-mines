module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeAxisProfiles
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # The strut-free axis fixes the Hardy asymptotic coefficient.

The affine area distance is quadratic in the signed smooth axis
coordinate. The normalization of that square-root chart derives
from the genuine minimizing geodesic equation. The ordinary axis
condition v₀ = exp(a) therefore yields V²/(2s) → 1, not an assumed
normalization of a singular coordinate. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem strut_free_axis_asymptotic {F:Fields}{v a:Plane→ℝ}
    (vs:ContDiff ℝ ∞ v)(V:∀p:Plane,F.axial p=Real.sin p.2*v p)
    {γ B:ℝ→Plane}{x u:ℝ}(u0:0<u)(B0:B 0=(x,0))
    (Bd:HasDerivAt B (0,u) 0)(norm:u^2=2/(v (x,0)*Real.exp (a (x,0))))
    (strut:v (x,0)=Real.exp (a (x,0)))
    (eq:∀ᶠ t in 𝓝[>] (0:ℝ),γ (t^2)=B t):
    Tendsto (fun s:ℝ=>(F.axial (γ s))^2/(2*s)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let f:=fun t=>F.axial (B t)
  have f0:f 0=0:=by rw [show f 0=F.axial (B 0) from rfl,B0,V,Real.sin_zero,zero_mul]
  have y:HasDerivAt (fun t=>(B t).2) u 0:=Bd.snd
  have dV:DifferentiableAt ℝ (fun t=>v (B t)) 0:=
    (vs.differentiable (by simp) (B 0)).comp 0 Bd.differentiableAt
  have fD:HasDerivAt f (u*v (x,0)) 0:=by
    have d:=y.sin.mul dV.hasDerivAt
    change HasDerivAt (fun t=>Real.sin (B t).2*v (B t)) _ 0 at d
    rw [B0,Real.sin_zero,Real.cos_zero,one_mul,zero_mul,add_zero] at d
    exact d.congr_of_eventuallyEq (Eventually.of_forall fun t=>V _)
  have slope:Tendsto (fun t:ℝ=>f t/t) (𝓝[>] (0:ℝ)) (𝓝 (u*v (x,0))) := by
    have H:=fD.tendsto_slope_zero_right
    simp only [zero_add,smul_eq_mul,f0,sub_zero] at H
    simpa only [div_eq_mul_inv,mul_comm] using H
  have R:(u*v (x,0))^2/2=1:=by
    rw [mul_pow,norm,strut]
    field_simp [Real.exp_ne_zero]
  have Q:Tendsto (fun t:ℝ=>(f t/t)^2/2) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    rw [←R];exact ((slope.pow 2).div_const 2)
  have root:Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    have H:ContinuousAt Real.sqrt (0:ℝ):=Real.continuous_sqrt.continuousAt
    refine ⟨by simpa only [Real.sqrt_zero] using (H.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)),?_⟩
    have E:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
    exact E.mono fun s hs=>Real.sqrt_pos.2 hs
  have T:=Q.comp root
  refine T.congr' ?_
  filter_upwards [root.eventually eq,self_mem_nhdsWithin] with s e hs
  have sn:(0:ℝ)<s:=hs
  have sr:Real.sqrt s≠0:=(Real.sqrt_pos.2 sn).ne'
  rw [Real.sq_sqrt sn.le] at e
  change (f (Real.sqrt s)/Real.sqrt s)^2/2=(F.axial (γ s))^2/(2*s)
  rw [e]
  change (f (Real.sqrt s)/Real.sqrt s)^2/2=f (Real.sqrt s)^2/(2*s)
  rw [div_pow,Real.sq_sqrt sn.le]
  ring

theorem strut_free_logarithmic_limit {V:ℝ→ℝ}{d:ℝ}(d0:0<d)
    (lim:Tendsto (fun s:ℝ=>(V s)^2/(2*s)) (𝓝[>] (0:ℝ)) (𝓝 1))
    (pos:∀ᶠ s in 𝓝[>] (0:ℝ),0<V s):
    Tendsto (fun x:ℝ=>Real.log (V (d*Real.exp x))-
      (1/2)*Real.log (2*(d*Real.exp x))) atBot (𝓝 0):=by
  let g:=fun x:ℝ=>d*Real.exp x
  have G:Tendsto g atBot (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [mul_zero] using tendsto_const_nhds.mul Real.tendsto_exp_atBot,?_⟩
    exact Eventually.of_forall fun x=>mul_pos d0 (Real.exp_pos _)
  have H:=lim.comp G
  have E:Tendsto (fun x:ℝ=>(1/2)*Real.log ((V (g x))^2/(2*g x))) atBot (𝓝 0):=by
    have h:=((Real.continuousAt_log (show (1:ℝ)≠0 by norm_num)).tendsto.comp H).const_mul ((1:ℝ)/2)
    simpa only [Real.log_one,mul_zero,Function.comp_apply] using h
  refine E.congr' ?_
  filter_upwards [G.eventually pos] with x hx
  have g0:0<g x:=mul_pos d0 (Real.exp_pos _)
  change (1/2)*Real.log ((V (g x))^2/(2*g x))=Real.log (V (g x))-(1/2)*Real.log (2*g x)
  rw [Real.log_div (pow_ne_zero _ hx.ne') (mul_ne_zero (by norm_num) g0.ne'),Real.log_pow]
  norm_num;ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
